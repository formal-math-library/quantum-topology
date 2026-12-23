/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.CocycleCharacter

/-!
# Words over the function field

Words whose letters are rational functions with parameters are approximated by words over the
functions on the overlap of two charts.  So a point of the group over the first chart which is a
word over the function field carries each bundle glued by a word to one glued by a word.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Disc.exists_word_mem_range`: approximation of words.
* `ClassicalLanglands.Picard.TwoChartCurve.Disc.exists_carries`: bundles glued by words.
-/

noncomputable section

open HopfAlgebra HopfAlgebra.CellDatum TensorProduct
open AlgebraicGeometry (ArcGroup LoopGroup evalAlgHom exists_pointsMap_eval_mem_range)
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) {R : Type} [CommRing R] [Algebra ℂ R]

/-- A loop with parameters conjugates root elements near zero to arcs. -/
theorem exists_conj_x_mem_range_toLoopGroup (g : LoopGroup ℂ H R) (i : ι) :
    ∃ n : ℤ, ∀ r : LaurentSeries R, (n : WithTop ℤ) ≤ r.orderTop →
      g⁻¹ * D.x i r * g ∈ (ArcGroup.toLoopGroup ℂ H R).range := by
  let c : LaurentSeries R →ₐ[ℂ] MvPolynomial Unit (LaurentSeries R) := IsScalarTower.toAlgHom _ _ _
  have hp (y : Unit → LaurentSeries R) : pointsMap ℂ H (evalAlgHom ℂ y)
      (pointsMap ℂ H c g⁻¹ * D.x i (MvPolynomial.X ()) * pointsMap ℂ H c g) =
        g⁻¹ * D.x i (y ()) * g := by
    have hc : (evalAlgHom ℂ y).comp c = AlgHom.id ℂ _ := AlgHom.ext fun a => MvPolynomial.eval_C a
    rw [map_mul, map_mul, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply, hc, map_x]
    exact congrArg (fun a => g⁻¹ * D.x i a * g) (MvPolynomial.eval_X ())
  obtain ⟨n, hn⟩ := exists_pointsMap_eval_mem_range (p := pointsMap ℂ H c g⁻¹ *
    D.x i (MvPolynomial.X ()) * pointsMap ℂ H c g) (by
      rw [hp, Pi.zero_apply, x_zero, mul_one, inv_mul_cancel]
      exact one_mem _)
  exact ⟨n, fun r hr => hp (fun _ => r) ▸ hn (fun _ => r) fun _ => hr⟩

end HopfAlgebra.CellDatum

namespace ClassicalLanglands.Picard.TwoChartCurve.Disc

variable {C : TwoChartCurve ℂ} (E : C.Disc) {R : Type} [CommRing R] [Algebra ℂ R]

/-- The expansions of the rational functions, as a map of algebras. -/
def expansionAlgHom : FractionRing C.A →ₐ[ℂ] LaurentSeries ℂ :=
  { E.expansion with
    commutes' := fun c => (congrArg E.expansion (IsScalarTower.algebraMap_apply ℂ C.A _ c)).trans
      ((E.expansion_algebraMap _).trans (E.exp.commutes c)) }

/-- Rational functions with parameters are approximated by functions on the overlap. -/
theorem exists_le_orderTop_sub (a : R ⊗[ℂ] FractionRing C.A) (n : ℤ) :
    ∃ b : R ⊗[ℂ] C.A,
      (n : WithTop ℤ) ≤ (expand E.exp R b - expand E.expansionAlgHom R a).orderTop := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add a a' h h' =>
    obtain ⟨b, hb⟩ := h
    obtain ⟨b', hb'⟩ := h'
    refine ⟨b + b', ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact (le_min hb hb').trans HahnSeries.min_orderTop_le_orderTop_add
  | tmul r f =>
    obtain ⟨b, hb⟩ := E.exists_sub_mem (E.expansion f) n
    refine ⟨r ⊗ₜ b, HahnSeries.le_orderTop_iff_forall.2 fun m hm => ?_⟩
    have h := hb m (WithTop.coe_lt_coe.1 hm)
    rw [expand_tmul, expand_tmul, ← mul_sub, ← map_sub, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, coeff_mapCoeffAlgHom]
    refine (congrArg (fun c => r • Algebra.ofId ℂ R c) h).trans ?_
    rw [map_zero, smul_zero]

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}

/-- **Words over the function field** are approximated by words over the functions on the
overlap. -/
theorem exists_word_mem_range (w : List (ι × R ⊗[ℂ] FractionRing C.A)) (g : LoopGroup ℂ H R) :
    ∃ v : List (ι × R ⊗[ℂ] C.A), g⁻¹ * ((pointsMap ℂ H (expand E.expansionAlgHom R) (D.word w))⁻¹ *
      pointsMap ℂ H (expand E.exp R) (D.word v)) * g ∈ (ArcGroup.toLoopGroup ℂ H R).range := by
  induction w with
  | nil =>
    refine ⟨[], ?_⟩
    rw [show D.word ([] : List (ι × R ⊗[ℂ] FractionRing C.A)) = 1 from rfl,
      show D.word ([] : List (ι × R ⊗[ℂ] C.A)) = 1 from rfl, map_one, map_one, inv_one, mul_one,
      mul_one, inv_mul_cancel]
    exact one_mem _
  | cons q w ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨n, hn⟩ := D.exists_conj_x_mem_range_toLoopGroup
      (pointsMap ℂ H (expand E.expansionAlgHom R) (D.word w) * g) q.1
    obtain ⟨b, hb⟩ := E.exists_le_orderTop_sub q.2 n
    refine ⟨(q.1, b) :: v, ?_⟩
    rw [show D.word (q :: w) = D.x q.1 q.2 * D.word w from List.prod_cons,
      show D.word ((q.1, b) :: v) = D.x q.1 b * D.word v from List.prod_cons, map_mul, map_mul,
      map_x, map_x]
    convert mul_mem (hn _ hb) hv using 1
    rw [sub_eq_neg_add, x_add, ← x_inv]
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

include E in
/-- A point over the first chart which is a word over the function field carries each bundle glued
by a word to one glued by a word. -/
theorem exists_carries {w : List (ι × R ⊗[ℂ] FractionRing C.A)} {γ : Points ℂ H (R ⊗[ℂ] C.A₀)}
    (h : pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R)
      ((IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀)) γ = D.word w)
    (w' : List (ι × R ⊗[ℂ] C.A)) :
    ∃ (v : List (ι × R ⊗[ℂ] C.A)) (δ : Points ℂ H (R ⊗[ℂ] C.A₁)),
      C.Carries γ δ (D.word v) (D.word w') := by
  obtain ⟨v, hv⟩ := E.exists_word_mem_range (D := D) w (pointsMap ℂ H (expand E.exp R) (D.word w'))
  have h1 : (expand E.expansionAlgHom R).comp (Algebra.TensorProduct.map (AlgHom.id ℂ R)
      ((IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀)) =
        (expand E.exp R).comp ((C.res₀ R).restrictScalars ℂ) := by
    have : @IsScalarTower ℂ ℂ (LaurentSeries R) _ Algebra.toSMul Algebra.toSMul :=
      .of_algebraMap_eq fun _ => rfl
    refine Algebra.TensorProduct.ext' fun r a => ?_
    have h2 : E.expansionAlgHom (algebraMap C.A _ (C.i₀ a)) = E.exp (C.i₀ a) :=
      E.expansion_algebraMap _
    simp [expand_tmul, h2]
  obtain ⟨δ, hδ⟩ := E.exists_point_eq (g := (pointsMap ℂ H ((C.res₀ R).restrictScalars ℂ) γ *
      D.word w')⁻¹ * D.word (v ++ w')) (by
    rw [← h, pointsMap_pointsMap_apply, h1, ← pointsMap_pointsMap_apply] at hv
    convert hv using 1
    rw [word_append]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc])
  refine ⟨v ++ w', δ⁻¹, ?_⟩
  rw [TwoChartCurve.Carries, map_inv, hδ, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end ClassicalLanglands.Picard.TwoChartCurve.Disc
