/-
Smooth maps between manifolds of equal dimension have fibres of isolated points.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Isolated fibres

Almost every fibre of a smooth map from a manifold to a space of the same dimension consists of
isolated points.

## Main results

* `FurtherProofs.PropertyP.exists_isolated_fibre`
-/

open scoped Manifold ContDiff Topology
open Set Module MeasureTheory Filter

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Sard's theorem in equal dimensions**: off a null set the points of a fibre of a smooth map
on an open set are isolated in it. -/
theorem exists_isolated_fibre [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {W : Set M}
    (hW : IsOpen W) {f : M → F} (hf : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, F) ∞ f x) {V : Set F}
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ y ∈ V, ∀ x ∈ W, f x = y → ∀ᶠ z in 𝓝 x, f z = y → z = x := by
  borelize E
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hEF.symm
  let T : M → Set E := fun c => (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W
  let G : M → E → E := fun c z => L (f ((extChartAt I c).symm z))
  have hT : ∀ c, IsOpen (T c) := fun c =>
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hW
  have hG : ∀ c, ∀ z ∈ T c, ContDiffAt ℝ ∞ (G c) z := fun c z hz =>
    L.contDiff.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.1 ((hf _ hz.2).comp z
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
        ((isOpen_extChartAt_target c).mem_nhds hz.1))))
  obtain ⟨s, hsc, hs⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (extChartAt I x).source) fun x => extChartAt_source_mem_nhds (I := I) x
  have hnull : Measure.addHaar (⋃ c ∈ s, G c '' {z ∈ T c | (fderiv ℝ (G c) z).det = 0}) = 0 :=
    (measure_biUnion_null_iff hsc).2 fun c _ =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (fun z hz =>
        ((hG c z hz.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  obtain ⟨y, hyV, hy⟩ : ∃ y ∈ L.symm ⁻¹' V,
      y ∉ ⋃ c ∈ s, G c '' {z ∈ T c | (fderiv ℝ (G c) z).det = 0} := by
    by_contra! h
    exact ((hV.preimage L.symm.continuous).measure_pos Measure.addHaar
      (hne.preimage L.symm.surjective)).ne' (measure_mono_null h hnull)
  refine ⟨L.symm y, hyV, fun x hx hxy => ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hs ▸ mem_univ x : x ∈ ⋃ c ∈ s, (extChartAt I c).source)
  set φ := extChartAt I c with hφ
  have hinv : φ.symm (φ x) = x := φ.left_inv hxc
  have hxT : φ x ∈ T c := ⟨φ.map_source hxc, show φ.symm (φ x) ∈ W by rwa [hinv]⟩
  have hGx : G c (φ x) = y := by
    simp only [G, ← hφ, hinv, hxy, L.apply_symm_apply]
  have hd : (fderiv ℝ (G c) (φ x)).det ≠ 0 := fun h0 =>
    hy (mem_biUnion hc ⟨φ x, ⟨hxT, h0⟩, hGx⟩)
  have hst : HasStrictFDerivAt (G c)
      ((fderiv ℝ (G c) (φ x)).toContinuousLinearEquivOfDetNeZero hd : E →L[ℝ] E) (φ x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hG c _ hxT).hasStrictFDerivAt (by simp)
  filter_upwards [(continuousAt_extChartAt' hxc).eventually
      ((hst.toOpenPartialHomeomorph _).open_source.mem_nhds
        hst.mem_toOpenPartialHomeomorph_source),
    (isOpen_extChartAt_source (I := I) c).mem_nhds hxc] with z hz hzc hzy
  refine φ.injOn hzc hxc ((hst.toOpenPartialHomeomorph _).injOn hz
    hst.mem_toOpenPartialHomeomorph_source ?_)
  rw [hst.toOpenPartialHomeomorph_coe, hGx]
  simp only [G, ← hφ, φ.left_inv hzc, hzy, L.apply_symm_apply]

end FurtherProofs.PropertyP
