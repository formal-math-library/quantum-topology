/-
Sections and self-dual two-forms over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormSpaces

/-!
# Sections and self-dual two-forms over a bifold with ends

The right sides of the linearised equation over a bifold of dimension four are pairs of a section of
the adjoint bundle and a self-dual two-form.  If the bifold has cylindrical ends, then these are the
smooth right sides with imaginary values over the orbifold with its ends.

## Main definition

* `FurtherProofs.Orbifold.Official.SelfDualPair`: the pairs.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isSmooth_readValue`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_readValue_eq`: the right sides.
-/

open scoped Manifold Quaternion
open Set InstantonWeb
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq formMap_formMap re_apply_of_map_mul)
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

/-- The smooth pairs of a section of the adjoint bundle and a self-dual two-form. -/
abbrev SelfDualPair (g : BifoldMetric A) (P : BifoldBundle A) : Type _ := selfDualPairs g P

namespace BifoldEnds.Model

variable {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)

theorem matrix_mem (x : Bifold A) : m.matrix x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)

/-- **Sections and self-dual two-forms** are smooth right sides. -/
theorem isSmooth_readValue (v : SelfDualPair g P) : m.bundle.values.IsSmooth (m.readValue v) :=
  MetricBundle.isSmooth_iff.2 fun x => (m.isBundleMap.isFibreMap_values fun x _ =>
    m.matrix_mem x).isSmoothAt (mem_univ x) (MetricBundle.isSmooth_iff.1
      (isSmooth_toValue g ho hA m.isConnection (v := (-v.1.1, v.1.2)) (isZeroForm_neg v.2.1)
        v.2.2.1) x)

/-- **All smooth right sides** with imaginary values are sections and self-dual two-forms. -/
theorem exists_readValue_eq {y : Bifold A → FormSpace} (hy : m.bundle.values.IsSmooth y)
    (hy' : ∀ x k, (y x k).re = 0) : ∃ v : SelfDualPair g P, m.readValue v = y := by
  have h1 := MetricBundle.isSmooth_iff.2 fun x =>
    ((m.isBundleMap.symm m.isIsometry.isPositive).isFibreMap_values fun x _ =>
      inv_mem_specialOrthogonalGroup (m.matrix_mem x)).isSmoothAt (mem_univ x)
        (MetricBundle.isSmooth_iff.1 hy x)
  obtain ⟨v, ⟨h2, h3, h4⟩, h5⟩ := exists_toValue_eq g ho hA m.isConnection h1 fun x k => by
    refine (congrArg QuaternionAlgebra.re (formMap_apply_eq _ (m.turn x) (y x) k)).trans ?_
    rw [re_apply_of_map_mul (m.isBundleMap.map_mul x)]
    exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by
      rw [Quaternion.re_smul, hy', smul_zero]
  refine ⟨⟨(-v.1, v.2), isZeroForm_neg h2, h3, h4⟩, funext fun x => ?_⟩
  have h6 : m.readValue (-v.1, v.2) x = formMap (valueTurn (m.matrix x)) (m.turn x).symm
      (toValue g hA v x) := by
    simp only [readValue, neg_neg]
  refine h6.trans ?_
  rw [h5, formMap_formMap]
  refine (congrArg (fun Q => formMap Q _ (y x))
    (valueTurn_mul_valueTurn_inv (m.matrix_mem x))).trans ?_
  simp

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official
