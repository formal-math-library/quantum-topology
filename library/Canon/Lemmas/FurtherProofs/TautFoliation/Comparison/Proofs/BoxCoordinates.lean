/-
Crossing boxes of a flow are straightening charts of its diagram.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Coordinates
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Corner

/-!
# Coordinates at a crossing

The first two coordinates of a crossing box of a flow, scaled up, are a straightening chart of the
diagram read off from the flow at the foot of the orbit.

## Main results

* `FurtherProofs.TautFoliation.FlowReading.exists_isStraightening`
-/

open Set Filter Topology HeegaardFloer FloerAnalysis
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation.FlowReading

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev JS : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) :=
  𝓘(ℝ, ℂ).prod 𝓘(ℝ)

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {D : PointedDiagram}
  (R : FlowReading H D) {q q' : M.carrier} {e : OpenPartialHomeomorph M.carrier E3}

/-- **The coordinates of a crossing box**, scaled up, are a straightening chart of the diagram, in
which the circles are the axes. -/
theorem exists_isStraightening (hq : q ∈ H.zeros 1) (hq' : q' ∈ H.zeros 2) {z : D.Surface} {t : ℝ}
    (he : IsCrossingBox H q q' (R.collar (z, t)) e) {O : Set D.Surface} (hO : O ∈ 𝓝 z) :
    ∃ (r : ℝ) (Ψ : OpenPartialHomeomorph D.Surface ℂ), 0 < r ∧ IsStraightening 1 z Ψ ∧
      Ψ.source ⊆ O ∧ ∀ y ∈ Ψ.source, R.collar (y, t) ∈ e.source ∧
        e (R.collar (y, t)) 0 = r * (Ψ y).re ∧ e (R.collar (y, t)) 1 = r * (Ψ y).im ∧
        (y ∈ ⋃ k, range (D.lower k) ↔ (Ψ y).im = 0) ∧
        (y ∈ ⋃ k, range (D.upper k) ↔ (Ψ y).re = 0) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set φ := chartAt ℂ z
  have hz : z ∈ φ.source := mem_chart_source ℂ z
  have hs : φ.symm (φ z) = z := φ.left_inv hz
  set F : D.Surface → ℂ := fun y => ⟨e (R.collar (y, t)) 0, e (R.collar (y, t)) 1⟩
  let P : E3 →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight Complex.I
  have hP : ∀ x, P x = ⟨x 0, x 1⟩ := fun x => by
    apply Complex.ext <;> simp [P]
  have hFP : F = fun y => P (e (R.collar (y, t))) := funext fun y => (hP _).symm
  let dE : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) e (R.collar (z, t))
  let dC : ℂ × ℝ →L[ℝ] E3 := mfderiv JS (𝓡 3) R.collar (z, t)
  have hS : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z) (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨φ.continuousAt_symm (φ.map_source hz), ?_⟩
    simp only [writtenInExtChartAt, hs, mfld_simps]
    refine (((hasFDerivAt_id (𝕜 := ℝ) (φ z)).congr_of_eventuallyEq ?_).hasFDerivWithinAt)
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hz)] with w hw
    exact φ.right_inv hw
  have hEs := contMDiffAt_of_mem_maximalAtlas he.mem_maximalAtlas he.mem_source
  have hCs := R.isFlowCollar.isLocalDiffeomorph (z, t)
  have hE : HasMFDerivAt (𝓡 3) (𝓡 3) e (R.collar (φ.symm (φ z), t)) dE := by
    rw [hs]
    exact (hEs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hC : HasMFDerivAt JS (𝓡 3) R.collar (φ.symm (φ z), t) dC := by
    rw [hs]
    exact (hCs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd : HasFDerivAt (F ∘ φ.symm)
      (P.comp (dE.comp (dC.comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)))) (φ z) := by
    rw [hFP]
    exact P.hasFDerivAt.comp (φ z) (hasMFDerivAt_iff_hasFDerivAt.1
      (hE.comp (φ z) (hC.comp (φ z) (hS.prodMk (hasMFDerivAt_const t (φ z))))))
  have hdet : 0 < (fderiv ℝ (F ∘ φ.symm) (φ z)).det := by
    have h := R.jacobian_pos he (dE := dE) (dC := dC) rfl rfl
    rw [hd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hP]
    linarith
  have hsm : ContDiffAt ℝ 1 (F ∘ φ.symm) (φ z) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ z) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hz))
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => R.collar (φ.symm w, t)) (φ z) :=
      ContMDiffAt.comp (φ z) (by rw [hs]; exact hCs.contMDiffAt) (h1.prodMk contMDiffAt_const)
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => e (R.collar (φ.symm w, t))) (φ z) :=
      ContMDiffAt.comp (φ z) (by rw [hs]; exact hEs) h2
    rw [hFP]
    exact P.contDiff.contDiffAt.comp (φ z) ((contMDiffAt_iff_contDiffAt.1 h3).of_le (by simp))
  have hO' : {y | R.collar (y, t) ∈ e.source} ∈ 𝓝 z :=
    (R.isFlowCollar.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      (e.open_source.mem_nhds he.mem_source)
  obtain ⟨r, Ψ, hr, hΨ, hsub, hval⟩ := exists_isStraightening_of_coordinates
    (p := z) (F := F) (by simp [F, he.map_eq]; rfl) hsm hdet (inter_mem hO hO')
  refine ⟨r, Ψ, hr, hΨ, fun y hy => (hsub hy).1, fun y hy => ?_⟩
  have hye := (hsub hy).2
  have hre : e (R.collar (y, t)) 0 = r * (Ψ y).re := by
    simpa [F] using congrArg Complex.re (hval y hy)
  have him : e (R.collar (y, t)) 1 = r * (Ψ y).im := by
    simpa [F] using congrArg Complex.im (hval y hy)
  refine ⟨hye, hre, him, ?_, ?_⟩
  · have key := he.comesFrom_iff _ hye
    rw [him, mul_eq_zero, or_iff_right hr.ne'] at key
    simp only [mem_iUnion, R.range_lower, ← R.isFlowCollar.tendsto_atBot_iff (s := t)]
    exact ⟨fun ⟨i, hi⟩ => ((key _ (R.lowIndex i).2).1 hi).2, fun h =>
      ⟨R.lowIndex.symm ⟨q, hq⟩, by rw [Equiv.apply_symm_apply]; exact (key _ hq).2 ⟨rfl, h⟩⟩⟩
  · have key := he.goesTo_iff _ hye
    rw [hre, mul_eq_zero, or_iff_right hr.ne'] at key
    simp only [mem_iUnion, R.range_upper, ← R.isFlowCollar.tendsto_atTop_iff (s := t)]
    exact ⟨fun ⟨i, hi⟩ => ((key _ (R.highIndex i).2).1 hi).2, fun h =>
      ⟨R.highIndex.symm ⟨q', hq'⟩, by rw [Equiv.apply_symm_apply]; exact (key _ hq').2 ⟨rfl, h⟩⟩⟩

end FurtherProofs.TautFoliation.FlowReading

end
