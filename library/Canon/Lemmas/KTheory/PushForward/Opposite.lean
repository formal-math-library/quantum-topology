/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.ThomHomomorphism
import Canon.Lemmas.KTheory.Banach.CollapseCompression

/-!
# Spinors with the opposite grading

With the grading of the spinors reversed a representation has the opposite orientation: its Thom
class and its Thom homomorphism change their signs.

## Main definitions

* `KTheory.SpinorModule.opposite`: the spinors with the opposite grading.

## Main results

* `KTheory.SpinorModule.thomClass_opposite`: their Thom class.
* `KTheory.CompactOperatorBundle.thomHom_opposite`: their Thom homomorphism.
-/

noncomputable section

open Matrix

namespace KTheory

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- The spinors with the opposite grading and the opposite Clifford multiplication. -/
abbrev opposite : SpinorModule G V q :=
  { S with
    even := fun i => !S.even i
    rep_even := fun g i j h => S.rep_even g i j fun e => h (congrArg not e)
    clifford := -S.clifford
    continuous_clifford := S.continuous_clifford.neg
    clifford_odd := fun v i j h => by
      rw [LinearMap.neg_apply, Matrix.neg_apply, S.clifford_odd v i j (Bool.not_inj h), neg_zero]
    clifford_conjTranspose := fun v => by
      rw [LinearMap.neg_apply, conjTranspose_neg, S.clifford_conjTranspose]
    clifford_mul_self := fun v => by
      rw [LinearMap.neg_apply, neg_mul_neg, S.clifford_mul_self]
    rep_clifford := fun g v => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, mul_neg, neg_mul, S.rep_clifford] }

/-- The odd spinors are the even ones. -/
theorem oddProj_opposite :
    (S.opposite.oddProj : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) = S.evenProj :=
  congrArg diagonal (funext fun i => show (if !S.even i then 0 else 1) = _ by
    cases S.even i <;> rfl)

/-- The even spinors are the odd ones. -/
theorem evenProj_opposite :
    (S.opposite.evenProj : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) = S.oddProj :=
  congrArg diagonal (funext fun i => show (if !S.even i then 1 else 0) = _ by
    cases S.even i <;> rfl)

/-- The graphs of the two Clifford multiplications are orthogonal complements. -/
theorem graphProj_opposite (v : V) :
    (S.opposite.graphProj v : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) = 1 - S.graphProj v := by
  have hne : ((1 + q v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [S.form_nonneg v])
  have h : (S.opposite.graphProj v : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) =
      ((1 + q v : ℝ) : ℂ)⁻¹ • (S.oddProj + -S.clifford v + (q v : ℂ) • S.evenProj) := by
    rw [← S.evenProj_opposite, ← S.oddProj_opposite]
    rfl
  rw [h, graphProj, eq_sub_iff_add_eq, ← smul_add, inv_smul_eq_iff₀ hne,
    ← S.oddProj_mul_self.2.2.2.2]
  push_cast
  module

/-- Two matrices are complementary. -/
def IsComplement {R ι : Type*} [Ring R] [DecidableEq ι] (s t : Matrix ι ι R) : Prop :=
  t = 1 - s

variable [ContinuousSMul G V]

/-- The matrices of the graph projections are complementary. -/
theorem graphMatrix_opposite : IsComplement (S.graphMatrix (G := G)) S.opposite.graphMatrix := by
  refine matrix_ext ?_ fun r => ?_
  · have h : (S.opposite.graphMatrix : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m))
        (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra)).map (Unitization.fstHom ℂ _) =
          S.evenProj := S.opposite.graphMatrix_map_fst.trans S.oddProj_opposite
    rw [h, Matrix.map_sub _ (map_sub _), S.graphMatrix_map_fst, Matrix.map_one _ (map_zero _)
      (map_one _), ← S.oddProj_mul_self.2.2.2.2, add_sub_cancel_right]
  · have h : (S.opposite.graphMatrix : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m))
        (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra)).map (evalAt r) =
          (1 - S.graphProj r.1).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) :=
      (S.opposite.graphMatrix_map_evalAt r).trans (congrArg (fun M => Matrix.map M _)
        (S.graphProj_opposite r.1))
    refine h.trans ?_
    rw [Matrix.map_sub _ (map_sub (evalAt r)), S.graphMatrix_map_evalAt,
      Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]

omit [ContinuousSMul G V] in
/-- The matrices of the odd spinors are complementary. -/
theorem oddMatrix_opposite {R : Type*} [Ring R] [Algebra ℂ R] :
    IsComplement (S.oddProj.map (algebraMap ℂ R)) (S.opposite.oddProj.map (algebraMap ℂ R)) := by
  have e : S.opposite.oddProj = 1 - S.oddProj := by
    rw [S.oddProj_opposite, ← S.oddProj_mul_self.2.2.2.2, add_sub_cancel_right]
  rw [e, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

/-- The classes of an idempotent and of its complement add up to a class that depends on the
representation alone. -/
theorem of_add_of_complement {R : Type*} [Ring R] [Algebra ℂ R] {α : G →* (R →ₐ[ℂ] R)} {n : ℕ}
    {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (hρ : Continuous ρ) {s t u v : Matrix (Fin n) (Fin n) R}
    (e : IsComplement s t) (e' : IsComplement u v) {hs : IsIdempotentElem s}
    {hsq : Intertwines α ρ ρ s} {ht : IsIdempotentElem t} {htq : Intertwines α ρ ρ t}
    {hu : IsIdempotentElem u} {huq : Intertwines α ρ ρ u} {hv : IsIdempotentElem v}
    {hvq : Intertwines α ρ ρ v} :
    equivariantK0.of (⟨n, ρ, hρ, s, hs, hsq⟩ : EquivariantIdempotent α) +
        equivariantK0.of ⟨n, ρ, hρ, t, ht, htq⟩ =
      equivariantK0.of ⟨n, ρ, hρ, u, hu, huq⟩ + equivariantK0.of ⟨n, ρ, hρ, v, hv, hvq⟩ := by
  have key {s t : Matrix (Fin n) (Fin n) R} (e : IsComplement s t) (hs : IsIdempotentElem s)
      (hsq : Intertwines α ρ ρ s) (ht : IsIdempotentElem t) (htq : Intertwines α ρ ρ t) :
      idemClass α ρ hρ s hs hsq + idemClass α ρ hρ t ht htq =
        idemClass α ρ hρ 1 .one fun g => by
          rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul] := by
    have h₁ : s + t = 1 := by rw [e, add_sub_cancel]
    refine (idemClass_add_of_mul_eq_zero hρ hs ht hsq htq
      (by rw [e, mul_sub, mul_one, hs.eq, sub_self]) (by rw [e, sub_mul, one_mul, hs.eq, sub_self])
      (h₁ ▸ .one) (hsq.add htq)).symm.trans ?_
    congr 1
  have h₁ := key e hs hsq ht htq
  have h₂ := key e' hu huq hv hvq
  have h₃ := idemClass_matrix (⟨n, ρ, hρ, s, hs, hsq⟩ : EquivariantIdempotent α)
  have h₄ := idemClass_matrix (⟨n, ρ, hρ, t, ht, htq⟩ : EquivariantIdempotent α)
  have h₅ := idemClass_matrix (⟨n, ρ, hρ, u, hu, huq⟩ : EquivariantIdempotent α)
  have h₆ := idemClass_matrix (⟨n, ρ, hρ, v, hv, hvq⟩ : EquivariantIdempotent α)
  rw [← h₃, ← h₄, ← h₅, ← h₆]
  exact h₁.trans h₂.symm

/-- **The Thom class of the opposite spinors** is the opposite one. -/
theorem thomClass_opposite : S.opposite.thomClass = -S.thomClass := by
  have h : equivariantK0.of S.graphIdempotent + equivariantK0.of S.opposite.graphIdempotent =
      equivariantK0.of S.oddIdempotent + equivariantK0.of S.opposite.oddIdempotent :=
    of_add_of_complement S.continuous_rep S.graphMatrix_opposite S.oddMatrix_opposite
  exact (sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans h)).trans (neg_sub _ _).symm

end SpinorModule

/-- **The Thom homomorphism of the opposite spinors** is the opposite one. -/
theorem CompactOperatorBundle.thomHom_opposite {G V X Y H P : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q) [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
    (f : EquivariantMap G Y X) (x : (τ.pullback f).twistedK) :
    τ.thomHom f S.opposite x = -τ.thomHom f S x := by
  have e : S.opposite.compactThomClass = -S.compactThomClass := Subtype.ext S.thomClass_opposite
  have h := ((τ.scalarPairing (V := V) f).exteriorProduct IsHomeomorph.id x).map_neg
    S.compactThomClass
  exact (congrArg ((τ.scalarPairing (V := V) f).exteriorProduct IsHomeomorph.id x) e).trans h

end KTheory
