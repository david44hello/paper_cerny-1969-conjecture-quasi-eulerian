-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
set_option backward.proofsInPublic true

/-!
# The Černý (1969) conjecture for quasi-Eulerian automata of degree one

Standalone Mathlib-only definitions and statements of the nine headline results:
Theorem 3.1, Theorem 4.1 (upper bound and sharpness for `C_n`), Theorem 5.1,
Proposition 5.6 (general and strongly connected bounds), Theorem 5.9, and the
binary degree-two configuration and class counts (`46` of `49`, `12` of `14`).
-/

namespace CernyQE

open Finset

instance (priority := high) instNeZero2 : NeZero 2 := ⟨by decide⟩

/-- The least length of a word with property `P`, in `ℕ∞`; it is `⊤` (infinite) if no word has `P`. -/
noncomputable def minLen {S : Type*} (P : List S → Prop) : ℕ∞ :=
  ⨅ (w : List S) (_ : P w), (w.length : ℕ∞)

/-- A (complete deterministic) automaton `(Q, Σ)`: every letter `b` maps every state `q` to the state
`q.b = step q b`. -/
structure Automaton (Q : Type*) (S : Type*) where
  step : Q → S → Q

variable {Q S : Type*}

/-- Letter weights: numbers `p_b > 0` with `∑_b p_b = 1`; they need not be rational. -/
def IsLetterWeights [Fintype S] (p : S → ℝ) : Prop := (∀ b, 0 < p b) ∧ ∑ b, p b = 1

namespace Automaton

variable (A : Automaton Q S)

/-- Words act on the right: `q.(uv) = (q.u).v`. -/
def act (q : Q) (w : List S) : Q := w.foldl A.step q

/-- The preimage `K w⁻¹ = {q ∈ Q : q.w ∈ K}`. -/
def pre [Fintype Q] [DecidableEq Q] (K : Finset Q) (w : List S) : Finset Q :=
  Finset.univ.filter (fun q => A.act q w ∈ K)

/-- `w` is a reset word: it maps all states to one state. -/
def IsReset (w : List S) : Prop := ∃ r : Q, ∀ q : Q, A.act q w = r

/-- `A` is synchronizing: some word is a reset word. -/
def Synchronizing : Prop := ∃ w : List S, A.IsReset w

/-- The reset threshold `rt(A)`, the least length of a reset word; `⊤` if `A` is not synchronizing. -/
noncomputable def rt : ℕ∞ := minLen A.IsReset

/-- A set `K` is closed if `K.b ⊆ K` for every letter `b`. -/
def IsClosed (K : Finset Q) : Prop := ∀ q ∈ K, ∀ b : S, A.step q b ∈ K

/-- `A` is strongly connected: `∅` and `Q` are its only closed sets. -/
def StronglyConnected [Fintype Q] : Prop :=
  ∀ K : Finset Q, A.IsClosed K → K = ∅ ∨ K = Finset.univ

/-- The two states `x₁, x₂` form a block of a congruence: every letter maps them to one state or to the pair itself. -/
def IsBlockPair [DecidableEq Q] (x₁ x₂ : Q) : Prop :=
  ∀ b : S, A.step x₁ b = A.step x₂ b ∨ ({A.step x₁ b, A.step x₂ b} : Finset Q) = {x₁, x₂}

section Weights

variable [Fintype Q] [DecidableEq Q] [Fintype S]

/-- The `Q × Q` matrix `M_w` of a word: `(M_w)_{q,q'} = 1` if `q.w = q'` and `0` otherwise. -/
noncomputable def Mw (w : List S) : Matrix Q Q ℝ := fun q q' => if A.act q w = q' then 1 else 0

/-- The weighted matrix `M = ∑_b p_b M_b`. -/
noncomputable def M (p : S → ℝ) : Matrix Q Q ℝ := ∑ b, p b • A.Mw [b]

/-- A stationary vector for the weights `p`: a nonzero `α ∈ ℝ^Q` with `αᵀ M = αᵀ`. -/
def IsStationary (p : S → ℝ) (α : Q → ℝ) : Prop := α ≠ 0 ∧ Matrix.vecMul α (A.M p) = α

/-- The in-weight `in_p(q) = ∑_b p_b |{q} b⁻¹|`, the total weight of the edges that end at `q`. -/
noncomputable def inW (p : S → ℝ) (r : Q) : ℝ := ∑ b, p b * ((A.pre {r} [b]).card : ℝ)

end Weights

end Automaton

/-- A witness `(E, s, p)` that the automaton `A` is quasi-Eulerian of degree `d`:
`|E| = n - d`, `s ∈ E`, and letter weights `p` (`p_b > 0`, `∑ p_b = 1`) such that
(a) every edge starting in `X = Q \ E` ends in `X ∪ {s}`, and (b) every state `r ∈ E \ {s}` has in-weight one. -/
structure QEWitness [Fintype Q] [DecidableEq Q] [Fintype S] (A : Automaton Q S) (d : ℕ) where
  E : Finset Q
  s : Q
  p : S → ℝ
  card_E : E.card = Fintype.card Q - d
  s_mem : s ∈ E
  weights : IsLetterWeights p
  edge_X : ∀ q, q ∉ E → ∀ b, A.step q b ∉ E ∨ A.step q b = s
  inW_one : ∀ r ∈ E, r ≠ s → A.inW p r = 1

/-- The exceptional states `X = Q \ E` of a witness. -/
def QEWitness.X [Fintype Q] [DecidableEq Q] [Fintype S] {A : Automaton Q S} {d : ℕ} (W : QEWitness A d) :
    Finset Q :=
  Finset.univ \ W.E

/-- `A` is quasi-Eulerian of degree `d`: it has a witness of degree `d`. -/
def QuasiEulerian [Fintype Q] [DecidableEq Q] [Fintype S] (A : Automaton Q S) (d : ℕ) : Prop :=
  Nonempty (QEWitness A d)

/-- The Černý automaton `C_n`: states `{0, …, n-1}`, letters `a = 0` and `b = 1`; `a` maps `0` to `1`
and fixes every other state, and `b` maps `q` to `q + 1 mod n`. -/
def cerny (n : ℕ) [NeZero n] : Automaton (Fin n) (Fin 2) where
  step q c := if c = 0 then (if q = 0 then 1 else q) else q + 1

/-- A binary degree-two configuration `(x₁.a, x₁.b, x₂.a, x₂.b; ν₁, ν₂)` with target codes
`0 = x₁`, `1 = x₂`, `2 = s`. -/
structure Config where
  x1a : Fin 3
  x1b : Fin 3
  x2a : Fin 3
  x2b : Fin 3
  nu1 : ℕ
  nu2 : ℕ
  deriving Repr

@[ext]
theorem Config.ext {c₁ c₂ : Config}
    (h1 : c₁.x1a = c₂.x1a) (h2 : c₁.x1b = c₂.x1b) (h3 : c₁.x2a = c₂.x2a)
    (h4 : c₁.x2b = c₂.x2b) (h5 : c₁.nu1 = c₂.nu1) (h6 : c₁.nu2 = c₂.nu2) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at h1 h2 h3 h4 h5 h6
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

instance : DecidableEq Config := fun c₁ c₂ =>
  decidable_of_iff
    (c₁.x1a = c₂.x1a ∧ c₁.x1b = c₂.x1b ∧ c₁.x2a = c₂.x2a ∧
     c₁.x2b = c₂.x2b ∧ c₁.nu1 = c₂.nu1 ∧ c₁.nu2 = c₂.nu2)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => Config.ext h1 h2 h3 h4 h5 h6,
     fun h => h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

namespace Config

/-- The target code of `x_i.c` (exceptional state `i`, letter `c`). -/
def tgt (cf : Config) : Fin 2 → Fin 2 → Fin 3 :=
  ![![cf.x1a, cf.x1b], ![cf.x2a, cf.x2b]]

/-- `ν_i`, the number of boundary edges that end at `x_i`. -/
def nu (cf : Config) : Fin 2 → ℕ := ![cf.nu1, cf.nu2]

/-- `Z_{ij} = ½ |{c : x_i.c = x_j}|`. -/
def Z (cf : Config) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => (1 / 2 : ℚ) * ((Finset.univ.filter (fun c : Fin 2 => cf.tgt i c = Fin.castSucc j)).card : ℚ)

/-- `y_i = ν_i / 2`. -/
def y (cf : Config) : Fin 2 → ℚ := fun i => (cf.nu i : ℚ) / 2

/-- `det (I - Z)`. -/
def det (cf : Config) : ℚ := (1 - cf.Z 0 0) * (1 - cf.Z 1 1) - cf.Z 0 1 * cf.Z 1 0

/-- The row vector `t = y (I - Z)⁻¹` by Cramer's rule (meaningful when `det ≠ 0`). -/
def t (cf : Config) : Fin 2 → ℚ :=
  ![(cf.y 0 * (1 - cf.Z 1 1) + cf.y 1 * cf.Z 1 0) / cf.det,
    (cf.y 1 * (1 - cf.Z 0 0) + cf.y 0 * cf.Z 0 1) / cf.det]

/-- A configuration counted in Lemma 5.8: `det (I - Z) ≠ 0` and `t₁, t₂ > 0`. -/
def Valid (cf : Config) : Prop := cf.det ≠ 0 ∧ 0 < cf.t 0 ∧ 0 < cf.t 1

instance instDecidableValid (cf : Config) : Decidable cf.Valid :=
  inferInstanceAs (Decidable (cf.det ≠ 0 ∧ 0 < cf.t 0 ∧ 0 < cf.t 1))

/-- The class `{t₁, t₂}`, written as the sorted pair. -/
def cls (cf : Config) : ℚ × ℚ := (min (cf.t 0) (cf.t 1), max (cf.t 0) (cf.t 1))

/-- Swap the codes of `x₁` and `x₂`. -/
def swapCode (k : Fin 3) : Fin 3 := if k = 0 then 1 else if k = 1 then 0 else k

/-- Renaming `x₁ ↔ x₂`. -/
def swapX (cf : Config) : Config :=
  ⟨swapCode cf.x2a, swapCode cf.x2b, swapCode cf.x1a, swapCode cf.x1b, cf.nu2, cf.nu1⟩

/-- Renaming `a ↔ b`. -/
def swapL (cf : Config) : Config :=
  ⟨cf.x1b, cf.x1a, cf.x2b, cf.x2a, cf.nu1, cf.nu2⟩

/-- The configurations obtained by renaming `x₁ ↔ x₂` and `a ↔ b`. -/
def renamings (cf : Config) : Finset Config :=
  {cf, cf.swapX, cf.swapL, cf.swapX.swapL}

end Config

/-- The `3^4 · 5 = 405` choices: all targets, `ν₁ + ν₂ ≤ 2`, `(ν₁, ν₂) ≠ (0, 0)`. -/
def choices : Finset Config :=
  ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)).filter
      (fun v => v.2.2.2.2.1.val + v.2.2.2.2.2.val ≤ 2 ∧ ¬ (v.2.2.2.2.1 = 0 ∧ v.2.2.2.2.2 = 0))).image
    (fun v => (⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1.val, v.2.2.2.2.2.val⟩ : Config))

/-- The 14 classes of Table 1, as sorted pairs. -/
def tableClasses : Finset (ℚ × ℚ) :=
  {(1, 1), (1/2, 1), (1, 2), (1/4, 1/2), (1/2, 3/4), (1/3, 2/3), (2/3, 4/3), (1/2, 2), (3/2, 2), (2, 2), (2, 3),
    (2, 4), (1/2, 1/2), (1/2, 3/2)}

/-- The three configurations excluded by Theorem 5.9: `(s,x₁,x₁,s;0,1)`, `(s,s,x₁,x₁;0,1)`,
`(s,x₁,x₁,s;1,1)`. -/
def openConfigs : Finset Config :=
  {⟨2, 0, 0, 2, 0, 1⟩, ⟨2, 2, 0, 0, 0, 1⟩, ⟨2, 0, 0, 2, 1, 1⟩}

/-- The code of a state in `{x₁, x₂, s}`: `0 = x₁`, `1 = x₂`, `2` otherwise. -/
def stateCode [DecidableEq Q] (x₁ x₂ : Q) (q : Q) : Fin 3 :=
  if q = x₁ then 0 else if q = x₂ then 1 else 2

namespace Automaton

/-- The number `ν` of edges from `E` (letters `a`, `b`) that end at `x`. -/
def nuOf [DecidableEq Q] (A : Automaton Q S) (a b : S) (E : Finset Q) (x : Q) : ℕ :=
  (E.filter (fun q => A.step q a = x)).card + (E.filter (fun q => A.step q b = x)).card

/-- The configuration `(x₁.a, x₁.b, x₂.a, x₂.b; ν₁, ν₂)` of a binary witness with exceptional states `x₁, x₂`. -/
def configOf [DecidableEq Q] (A : Automaton Q S) (a b : S) (E : Finset Q) (x₁ x₂ : Q) : Config :=
  ⟨stateCode x₁ x₂ (A.step x₁ a), stateCode x₁ x₂ (A.step x₁ b), stateCode x₁ x₂ (A.step x₂ a),
    stateCode x₁ x₂ (A.step x₂ b),
    A.nuOf a b E x₁, A.nuOf a b E x₂⟩

end Automaton

/-! ### Headline Theorems -/

open Classical Automaton Matrix

universe u v

section Statements

variable {Q : Type u} {S : Type v} [Fintype Q] [DecidableEq Q] [Fintype S] (A : Automaton Q S)

/-- **Theorem 3.1**: For some letter weights, the weighted transition matrix has a positive stationary
vector constant on the complement of one state; then `rt(A) ≤ (n - 1)^2`. -/
theorem thm_3_1 (hA : A.Synchronizing) (hn : 2 ≤ Fintype.card Q) (p : S → ℝ) (hp : IsLetterWeights p)
    (α : Q → ℝ) (hα : A.IsStationary p α) (hpos : ∀ q, 0 < α q) (x : Q)
    (hconst : ∀ q q', q ≠ x → q' ≠ x → α q = α q') :
    A.rt ≤ (((Fintype.card Q - 1) ^ 2 : ℕ) : ℕ∞) := by sorry

/-- **Theorem 4.1 (upper bound)**: Every synchronizing quasi-Eulerian automaton of degree one with
`n ≥ 2` states satisfies `rt(A) ≤ (n - 1)^2`. -/
theorem thm_4_1 (hA : A.Synchronizing) (hn : 2 ≤ Fintype.card Q) (hqe : QuasiEulerian A 1) :
    A.rt ≤ (((Fintype.card Q - 1) ^ 2 : ℕ) : ℕ∞) := by sorry

/-- **Theorem 4.1 (sharpness)**: For `n ≥ 2`, the Černý automaton `C_n` is synchronizing,
quasi-Eulerian of degree one, and attains `rt(C_n) = (n - 1)^2`. -/
theorem thm_4_1_attained (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (cerny n).Synchronizing ∧ QuasiEulerian (cerny n) 1 ∧ (cerny n).rt = (((n - 1) ^ 2 : ℕ) : ℕ∞) := by sorry

/-- **Theorem 5.1**: Every synchronizing quasi-Eulerian automaton of degree at most two with `n ≥ 3`
states that is not strongly connected satisfies `rt(A) ≤ (n - 1)^2`. -/
theorem thm_5_1 (hA : A.Synchronizing) (hn : 3 ≤ Fintype.card Q) (d : ℕ) (hd : d ≤ 2) (hqe : QuasiEulerian A d)
    (hsc : ¬ A.StronglyConnected) : A.rt ≤ (((Fintype.card Q - 1) ^ 2 : ℕ) : ℕ∞) := by sorry

/-- **Proposition 5.6 (general)**: If the two exceptional states of a synchronizing degree-two
automaton form a block of a congruence, then `rt(A) ≤ (n - 1)^2`. -/
theorem prop_5_6 (hA : A.Synchronizing) (W : QEWitness A 2) (x₁ x₂ : Q) (hX : W.X = {x₁, x₂}) (h12 : x₁ ≠ x₂)
    (hblock : A.IsBlockPair x₁ x₂) : A.rt ≤ (((Fintype.card Q - 1) ^ 2 : ℕ) : ℕ∞) := by sorry

/-- **Proposition 5.6 (strongly connected)**: When strongly connected, the bound improves to
`rt(A) ≤ (n - 2)^2 + 1`. -/
theorem prop_5_6_sc (hA : A.Synchronizing) (hsc : A.StronglyConnected) (W : QEWitness A 2) (x₁ x₂ : Q)
    (hX : W.X = {x₁, x₂}) (h12 : x₁ ≠ x₂) (hblock : A.IsBlockPair x₁ x₂) :
    A.rt ≤ (((Fintype.card Q - 2) ^ 2 + 1 : ℕ) : ℕ∞) := by sorry

/-- **Theorem 5.9 (configuration count)**: 46 of the 49 valid binary degree-two configurations up to
renaming are covered by Theorem 5.9, and 3 are excluded. -/
theorem count_46_of_49 :
    (((choices.filter Config.Valid).image Config.renamings).filter
        (fun o => ∀ c ∈ openConfigs, c.renamings ≠ o)).card = 46 ∧
      (openConfigs.image Config.renamings).card = 3 := by sorry

/-- **Theorem 5.9 (class count)**: The 3 excluded configurations lie in 2 classes, so every
configuration of 12 of the 14 stationary-vector classes is covered. -/
theorem count_12_classes :
    (tableClasses.filter (fun k => ∀ c ∈ openConfigs, c.cls ≠ k)).card = 12 := by sorry

/-- **Theorem 5.9**: Every binary strongly connected synchronizing automaton with a degree-two
witness outside the three excluded configurations (up to renaming) satisfies `rt(A) ≤ (n - 1)^2`. -/
theorem thm_5_9 (a b : S) (hab : a ≠ b) (hS : ∀ c, c = a ∨ c = b) (hA : A.Synchronizing)
    (hsc : A.StronglyConnected)
    (hW : ∃ (W : QEWitness A 2) (x₁ x₂ : Q), W.X = {x₁, x₂} ∧ x₁ ≠ x₂ ∧
      ∀ o ∈ openConfigs, A.configOf a b W.E x₁ x₂ ∉ o.renamings) :
    A.rt ≤ (((Fintype.card Q - 1) ^ 2 : ℕ) : ℕ∞) := by sorry

end Statements

end CernyQE
