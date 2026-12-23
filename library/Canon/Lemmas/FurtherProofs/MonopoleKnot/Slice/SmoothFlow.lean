/-
The spectral flow between two pairs as that of operators on smooth sections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SpectralFlow.RegularFamily
import Canon.Lemmas.SpectralFlow.StretchedFamily

/-!
# The flow of operators on smooth sections

Let operators with compact resolvent map a dense space of vectors to itself and be regular there.
Then their eigenvectors lie in that space, and their spectral flow is the flow of the operators on
it.  So the flow between two pairs on a slice is that of the extended Hessians on smooth sections.

## Main results

* `FurtherProofs.MonopoleKnot.isSpectralFlow_boundedFlow`
* `FurtherProofs.MonopoleKnot.SliceDatum.isSpectralFlow_flow`
-/

open Set Filter MeasureTheory Manifold Module AffineMap MonopoleFloer
open scoped Manifold ContDiff RealInnerProductSpace Topology
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Abstract

variable {X 𝓗 S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup S] [InnerProductSpace ℝ S] {j A : X →L[ℝ] 𝓗}
  (ι : S →ₗᵢ[ℝ] 𝓗) (hι : DenseRange ι) {J : S → X} (hJ : ∀ u, j (J u) = ι u)

include hι hJ

/-- The eigenvectors of an operator which is regular on a dense space lie in this space. -/
theorem eigenspace_toPMap_eq_map (hA : CompactResolvent j A) {T : End ℝ S} (hT : RegularOperator T)
    (h : ∀ u, A (J u) = ι (T u)) (μ : ℝ) : eigenspace (CompactResolvent.toPMap j A) μ =
      (eigenspace (T.toPMap ⊤) μ).map ι.toLinearMap := by
  have h0 (v : S) : A (J v) - μ • j (J v) = ι (T v - μ • v) := by
    rw [h, hJ, map_sub, map_smul]
  rw [CompactResolvent.eigenspace_toPMap hA.injective]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : A a - μ • j a = 0 := ha
    obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 (hι (j a))
    choose u hu using hx
    obtain rfl : (fun n => ι (u n)) = x := funext hu
    have h1 (v : S) : Tendsto (fun n => ⟪u n, T v - μ • v⟫) atTop (𝓝 0) := by
      have h2 := hxa.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ι (T v - μ • v)))
      have h3 : ⟪j a, ι (T v - μ • v)⟫ = 0 := by
        rw [← h0, inner_sub_right, ← hA.symm, real_inner_smul_right, ← real_inner_smul_left,
          ← inner_sub_left, ha', inner_zero_left]
      simpa only [h3, ι.inner_map_map] using h2
    obtain ⟨w, hw⟩ := hT.exists_tendsto μ u (ι.isometry.isUniformInducing.cauchy_map_iff.1
      (by rw [map_map]; exact hxa.cauchySeq)) h1
    refine ⟨w, mem_eigenspace_toPMap_iff.2 (sub_eq_zero.1 (ext_inner_right ℝ fun v => ?_)),
      tendsto_nhds_unique ((ι.continuous.tendsto w).comp hw) hxa⟩
    rw [inner_zero_left, inner_sub_left, hT.isSymmetric, real_inner_smul_left,
      ← real_inner_smul_right, ← inner_sub_right]
    exact tendsto_nhds_unique (hw.inner tendsto_const_nhds) (h1 v)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨J v, ?_, hJ v⟩
    show A (J v) - μ • j (J v) = 0
    rw [h0, mem_eigenspace_toPMap_iff.1 hv, sub_self, map_zero]

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **The flow of operators which are regular on a dense space** is the flow of the operators on
this space. -/
theorem isSpectralFlow_boundedFlow (hA : CompactResolvent j A) {L L' : 𝓗 →L[ℝ] 𝓗}
    (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗) {T : ℝ → End ℝ S} (hT : ∀ t, RegularOperator (T t))
    (h : ∀ t u, perturbed j A (lineMap L L' t) (J u) = ι (T t u)) :
    IsSpectralFlow (fun t => (T t).toPMap ⊤) 0 1 (boundedFlow j A L L') := by
  have hc (s t : ℝ) (v : S) : ‖T s v - T t v‖ ≤ |s - t| * ‖L' - L‖ * ‖v‖ := by
    have h1 : ι (T s v - T t v) = (s - t) • (L' - L) (ι v) := by
      rw [map_sub, ← h, ← h, perturbed_apply, perturbed_apply, hJ, lineMap_apply_module',
        lineMap_apply_module']
      simp only [_root_.add_apply, _root_.smul_apply]
      module
    rw [← ι.norm_map, h1, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((L' - L).le_opNorm _).trans_eq (by rw [ι.norm_map]))
      (abs_nonneg _)
  have hs (t : ℝ) : lineMap L L' t ∈ symmOps 𝓗 := fun v w => by
    simp only [lineMap_apply_module, _root_.add_apply, _root_.smul_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, hL v w, hL' v w]
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Icc 0 1] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖) := fun t _ ε hε => by
    have h1 : Tendsto (fun s : ℝ => |s - t| * ‖L' - L‖) (𝓝[Icc 0 1] t) (𝓝 (|t - t| * ‖L' - L‖)) :=
      (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
    rw [sub_self, abs_zero, zero_mul] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with s hs v
    refine (hc s t v).trans ((mul_le_mul_of_nonneg_right hs.le (norm_nonneg v)).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_of_regularOperator zero_le_one LinearMap.id
    Function.injective_id (D := fun t => (T t).toPMap ⊤) (fun _ _ _ => (Submodule.map_id _).symm)
      (fun t _ => hT t) hcont
  have h1 := isSpectralFlow_segmentFlow (S := perturbed j A) convex_symmOps
    (continuous_perturbed j A).continuousOn (fun p hp => compactResolvent_perturbed hA hp) hL hL'
  rwa [boundedFlow, h1.unique (hn.map_of_eigenspace_eq ι.toLinearMap ι.injective fun t μ =>
    eigenspace_toPMap_eq_map ι hι hJ (compactResolvent_perturbed hA (hs t)) (hT t) (h t) μ)]

end Abstract

/-- **The flow between two pairs** is that of the extended Hessians on smooth sections. -/
theorem SliceDatum.isSpectralFlow_flow (D : SliceDatum)
    {c : MonopoleFloer.Field D.Slice} (hq : D.perturbation = fun _ => c)
    {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hxy : ∀ t : ℝ, IsSmoothField (AffineMap.lineMap x y t)) :
    IsSpectralFlow (fun t => (sliceOperator (he := D.isLocalFrameOn)
      (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
      isSmoothMap_zero (hxy t)).toPMap ⊤) 0 1 (D.flow x y) := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hs : IsSmoothMap D.perturbation := D.isTame.smooth
  have h1 (t : ℝ) : sliceOperator (he := D.isLocalFrameOn) hn isSmoothMap_zero (hxy t) =
      sliceOperator hn hs (hxy t) := LinearMap.ext fun v => FrameFields.ext' <| by
    rw [coe_sliceOperator_zero hn, coe_sliceOperator_of_eq_const hq]
  refine isSpectralFlow_boundedFlow (toLpIsometry SpinorPair D.isLocalFrameOn)
    denseRange_toLpIsometry jetValue_smoothJet (compactResolvent_diracL isCliffordSystem_sliceSymbol
      D.isLocalFrameOn isFrameChange_one) (zeroPart_mem_symmOps hx) (zeroPart_mem_symmOps hy)
        (fun t => ?_) fun t v => ?_
  · rw [h1]
    exact (solvableOperator_sliceOperator hs (hxy t) D.isTame D.contMDiff_field
      D.field_ne_zero hn).toRegularOperator
  · rw [← zeroPart_lineMap hq hx hy (hxy t), h1]
    exact isZeroPart_zeroPart (hxy t) v

end FurtherProofs.MonopoleKnot
