/-
Symplectic forms are the smooth closed nondegenerate two-forms.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Symplectic forms and the exterior derivative on a manifold

A `SymplecticForm` asks, point by point, for smoothness and closedness of the form read in the
chart of the point. This is the same as a smooth differential form on the manifold whose exterior
derivative vanishes.

## Main results

* `SymplecticForm.exists_toFun_eq_iff`: a two-form is symplectic if and only if it is smooth,
  closed and nondegenerate.
-/

open Filter Manifold Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Near the coordinates of a point, a two-form read with the derivative of the inverse chart is
the form read with the change of coordinates of the tangent bundle. -/
theorem Manifold.formInChartB_eventuallyEq_localTwoForm
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    formInChartB I x η =ᶠ[𝓝[range I] (extChartAt I x x)] localTwoForm I M η x := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hz' := (extChartAt I x).map_target hz
  rw [extChartAt_source] at hz'
  have hd := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hz'
  rw [(extChartAt I x).right_inv hz] at hd
  exact congrArg (η ((extChartAt I x).symm z)).compContinuousLinearMap hd.symm

/-- A two-form on a manifold is a `SymplecticForm` if and only if it is smooth, its exterior
derivative is zero, and no tangent vector other than zero pairs to zero with all others. -/
theorem SymplecticForm.exists_toFun_eq_iff (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ σ : SymplecticForm I M, σ.toFun = η) ↔ IsSmoothForm I η ∧ Manifold.extDeriv I η = 0 ∧
      ∀ (x : M) (v : TangentSpace I x), (∀ w, η x ![v, w] = 0) → v = 0 := by
  have h := formInChartB_eventuallyEq_localTwoForm η
  have hd (x : M) : Manifold.extDeriv I η x =
      extDerivWithin (localTwoForm I M η x) (range I) (extChartAt I x x) :=
    (h x).extDerivWithin_eq_of_mem (mem_range_self _)
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨isSmoothForm_of_forall_contDiffWithinAt fun x => (σ.contDiffWithinAt x)
        |>.congr_of_eventuallyEq (h x) ((h x).self_of_nhdsWithin (mem_range_self _)),
      funext fun x => (hd x).trans (σ.closed x), σ.nondegenerate⟩
  · rintro ⟨hs, hc, hn⟩
    refine ⟨⟨η, fun x => ?_, fun x => (hd x).symm.trans (congrFun hc x), hn⟩, rfl⟩
    exact ((hs x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)).congr_of_eventuallyEq (h x).symm
        ((h x).self_of_nhdsWithin (mem_range_self _)).symm
