/-
Coefficient forms that differ along the dual form of a unit field.
-/
import Canon.Lemmas.Gauge.SeifertFlow.FibreCurvature
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.Direction

/-!
# Vertical segments

If two coefficient forms differ by a multiple of the dual form of the field, their calculi differ
by a vertical shift and have one horizontal part. On Seifert blocks two configurations of the same
lines in one frame differ in this way, whatever their fibre components.

## Main results

* `Gauge.FibreData.horizontalOp_eq_of_vertical`: the horizontal part does not move.
* `Gauge.SeifertFlow.sub_apply_eq_form_smul`: configurations differ along the connection form.
* `Gauge.SeifertFlow.horizontalOp_matrixPair_eq`: the horizontal parts of their pairs agree.
-/

open Module Set
open scoped Manifold ContDiff Bundle Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

namespace FibreData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} (D : FibreData g o)

/-- The value on the field of a smooth one-form is smooth. -/
theorem contMDiff_apply_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun x => η x ![D.field x] := by
  have h := isSmoothForm_contractForm (D := D) finrank_euclideanSpace_fin (hasSmoothStar g o V)
    0 η hη
  refine (Manifold.isSmoothForm_constOfIsEmpty_iff _).1 ?_
  convert h using 1
  funext x
  ext v
  rw [Subsingleton.elim v ![]]
  exact (D.contractForm_apply _ _ _).symm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

/-- **The horizontal part does not move** if the difference of the coefficient forms is a
multiple of the dual form. -/
theorem horizontalOp_eq_of_vertical
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hF' : ∀ x v, twistedCurvature Ψ x (D.field x) v = 0) (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ)
    (hd : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      (Ψ - Φ) x ![v] = D.form x ![v] • (Ψ - Φ) x ![D.field x]) :
    D.horizontalOp hF' hΨ = D.horizontalOp hF hΦ := by
  have hshift := D.isVerticalShift_fieldMap hF hΦ hF' hΨ (fun x => (Ψ - Φ) x ![D.field x])
    (D.contMDiff_apply_field (hΨ.sub hΦ)) fun x v => by
      have hv : v = ![v 0] := by funext j; fin_cases j; rfl
      rw [hv, ← hd, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, add_sub_cancel]
  rw [horizontalOp, horizontalOp, hshift.horizontalPart_eq]

end FibreData

namespace SeifertFlow

open Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) {n : Fin 3 → Fin 2 → ℤ}
  {H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c c' : Fin 2 → ℝ}
  {e e' : skewHermitianForms (𝓡 3) M}
  (he : HasReading B H (lineForm α β n c) e.1) (he' : HasReading B H (lineForm α β n c') e'.1)

include he he' in
/-- **Configurations of the same lines in one frame differ along the connection form.** -/
theorem sub_apply_eq_form_smul (x : M) (v : TangentSpace (𝓡 3) x) :
    (e' - e).1 x ![v] =
      (B.fibreData hβ).form x ![v] • (e' - e).1 x ![(B.fibreData hβ).field x] := by
  set D := B.fibreData hβ
  set δ := (e' - e).1
  have hδ : Manifold.IsSmoothForm (𝓡 3) δ := (e' - e).2.1
  have hzero : δ - D.wedgeForm 0 (D.contractForm 0 δ) = 0 := by
    refine B.eq_zero_of_forall_chart hβ (hδ.sub (D.isSmoothForm_wedgeForm
      (FibreData.isSmoothForm_contractForm finrank_euclideanSpace_fin (hasSmoothStar _ o _) 0 δ
        hδ))) fun p hp => ContinuousAlternatingMap.ext fun w => ?_
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℂ, chartVector B p u = w 0 :=
      (B.bijective_mfderiv_chart hβ hp).2 (w 0)
    rw [show w = ![chartVector B p u] from funext fun k => by fin_cases k; exact hu.symm]
    have hX : D.field (B.chart p) = chartVector B p ((1, 0) : ℝ × ℂ) := B.circleField_chart hβ hp
    have hη : D.form (B.chart p) ![chartVector B p u] =
        u.1 + connectionForm α β p.2 u.2 := B.contactForm_chart hβ hp u
    have hδp : ∀ u : ℝ × ℂ, δ (B.chart p) ![chartVector B p u] =
        H p * imagDiag ((u.1 + connectionForm α β p.2 u.2) • (c' - c)) * star (H p) := fun u => by
      have h1 : e.1 (B.chart p) ![chartVector B p u] = _ := he p hp u
      have h2 : e'.1 (B.chart p) ![chartVector B p u] = _ := he' p hp u
      simp only [δ, AddSubgroupClass.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
        h1, h2, gaugeForm_apply]
      rw [show c' = c + (c' - c) by abel, lineForm_add, add_sub_cancel_left]
      noncomm_ring
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, FibreData.wedgeForm,
      Manifold.wedgeOne_apply_zero, FibreData.contractForm_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    rw [hX, hη, hδp, hδp, ContinuousLinearMap.lsmul_apply]
    simp
  have h := congrArg (fun β => β x ![v]) hzero
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, FibreData.wedgeForm,
    Manifold.wedgeOne_apply_zero, FibreData.contractForm_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ContinuousLinearMap.lsmul_apply] at h
  exact sub_eq_zero.1 h

include he he' in
/-- **The horizontal parts of pairs with configurations of the same lines agree.** -/
theorem horizontalOp_matrixPair_eq {f : skewHermitianForms (𝓡 3) M}
    {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues)}
    (hΦe : Φ = (matrixPair (𝓡 3) M (f, e)).1) (hΨe : Ψ = (matrixPair (𝓡 3) M (f, e')).1)
    (hF : ∀ x v, twistedCurvature Φ x ((B.fibreData hβ).field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hF' : ∀ x v, twistedCurvature Ψ x ((B.fibreData hβ).field x) v = 0)
    (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ) :
    (B.fibreData hβ).horizontalOp hF' hΨ = (B.fibreData hβ).horizontalOp hF hΦ := by
  refine (B.fibreData hβ).horizontalOp_eq_of_vertical hF hΦ hF' hΨ fun x v => ?_
  have h : ∀ u : TangentSpace (𝓡 3) x,
      (Ψ - Φ) x ![u] = -matrixMulRight ((e' - e).1 x ![u]) := fun u => by
    simp [hΦe, hΨe, coe_matrixPair, matrixPairForm, compForm_apply]
  rw [h, h, sub_apply_eq_form_smul B hβ he he' x v, map_smul, smul_neg]

end SeifertFlow

end Gauge

end
