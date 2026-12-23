import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm

/-!
# The Kähler form of a quantised moduli space

## Main results

* `FurtherTheory.Faithful.isKahlerForm_form`: the symplectic form of a quantised moduli space is a
  Kähler form for the complex structure of every point of Teichmüller space.
-/

open FlatConnection Manifold QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- A symplectic form is a smooth and closed differential form. -/
theorem isSmoothForm_and_extDeriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (σ : SymplecticForm I M) :
    IsSmoothForm I σ.toFun ∧ Manifold.extDeriv I σ.toFun = 0 := by
  have hev : ∀ x : M, formInChartB I x σ.toFun =ᶠ[𝓝[range I] (extChartAt I x x)]
      localTwoForm I M σ.toFun x := fun x => by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    have hzs := (extChartAt I x).map_target hz
    rw [extChartAt_source] at hzs
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hzs
    rw [(extChartAt I x).right_inv hz] at h
    show (σ.toFun _).compContinuousLinearMap _ = (σ.toFun _).compContinuousLinearMap _
    rw [h]
  exact ⟨isSmoothForm_of_forall_contDiffWithinAt fun x => (σ.contDiffWithinAt x)
      |>.congr_of_eventuallyEq (hev x) ((hev x).self_of_nhdsWithin (mem_range_self _)),
    funext fun x =>
      ((hev x).extDerivWithin_eq_of_mem (mem_range_self _)).trans (σ.closed x)⟩

/-- **The symplectic form is a Kähler form** for the complex structure of every point of
Teichmüller space. -/
theorem isKahlerForm_form {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    letI := Q.isManifold
    IsKahlerForm (𝓡 (moduliDim g n)) (fun m => (Q.complexStructureData h hh m).1) Q.form := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  obtain ⟨hs, hc⟩ := isSmoothForm_and_extDeriv_eq_zero σ
  exact ⟨⟨σ.toFun, hs, hc, fun m v w => (hσ m v w).symm⟩,
    fun m v => (Q.complexStructureData h hh m).2.1 v, form_complexStructure Q h hh,
    fun m v hv => form_complexStructure_pos Q h hh m hv⟩

end FurtherTheory.Faithful
