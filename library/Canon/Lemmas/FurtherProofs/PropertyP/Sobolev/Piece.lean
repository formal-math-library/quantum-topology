/-
Pieces of framed manifolds on which the inequality of Sobolev of dimension four holds.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameVolumeFinite

/-!
# The inequality of Sobolev on pieces

On a framed manifold of dimension four the fourth power of a function is bounded by the square of
its energy.  The frame need not be continuous, if the derivatives of smooth functions along it are
measurable.  The constant of a manifold which is covered by countably many pieces depends only on
those of the pieces and on the overlap of cut-offs, and identifications of the frames carry pieces
to pieces.  So one constant serves long necks of any length.

## Main definitions

* `FurtherProofs.PropertyP.IsMeasurableFrame I e`: derivatives along the frame are measurable.
* `FurtherProofs.PropertyP.frameEnergy e w`: the energy of a function.
* `FurtherProofs.PropertyP.IsSobolevPiece I e S C`: the inequality for functions with support in
  `S`.

## Main results

* `FurtherProofs.PropertyP.IsSobolevPiece.of_cutoffs`: pieces together.
* `FurtherProofs.PropertyP.IsSobolevPiece.comp`: along identifications.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Powers of norms of Lebesgue spaces are integrals. -/
theorem eLpNorm_pow_eq_lintegral {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (f : X → V) (μ : Measure X) (n : ℕ) [NeZero n] : eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := n)
    (by exact_mod_cast NeZero.ne n)
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The square of a sum. -/
private theorem enorm_add_sq_le (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : (‖a‖₊ + ‖b‖₊) ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) := by
    simpa using add_pow_le (zero_le (a := ‖a‖₊)) (zero_le (a := ‖b‖₊)) 2
  calc ‖a + b‖ₑ ^ 2 ≤ (‖a‖ₑ + ‖b‖ₑ) ^ 2 := by gcongr; exact enorm_add_le a b
    _ ≤ _ := by
      simp only [enorm_eq_nnnorm]
      exact_mod_cast h

/-- The energy of a function which is cut off. -/
private theorem energy_mul_le {χ w : M → ℝ} {x : M} (hχ : MDifferentiableAt I 𝓘(ℝ) χ x)
    (hw : MDifferentiableAt I 𝓘(ℝ) w x) :
    ‖χ x * w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i (fun y => χ y * w y) x‖ₑ ^ 2 ≤
      2 * (‖χ x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i χ x‖ₑ ^ 2) *
        (‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i w x‖ₑ ^ 2) := by
  have h (i : ι) : ‖frameDeriv e i (fun y => χ y * w y) x‖ₑ ^ 2 ≤
      2 * (‖χ x‖ₑ ^ 2 * ‖frameDeriv e i w x‖ₑ ^ 2 + ‖frameDeriv e i χ x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) := by
    have h1 : frameDeriv e i (fun y => χ y * w y) x =
        χ x * frameDeriv e i w x + frameDeriv e i χ x * w x := frameDeriv_fun_smul e i hχ hw
    rw [h1, ← mul_pow, ← mul_pow, ← enorm_mul, ← enorm_mul]
    exact enorm_add_sq_le _ _
  set A := ‖χ x‖ₑ ^ 2
  set W := ‖w x‖ₑ ^ 2
  calc ‖χ x * w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i (fun y => χ y * w y) x‖ₑ ^ 2
      ≤ A * W + ∑ i, 2 * (A * ‖frameDeriv e i w x‖ₑ ^ 2 + ‖frameDeriv e i χ x‖ₑ ^ 2 * W) := by
        rw [enorm_mul, mul_pow]
        gcongr with i
        exact h i
    _ = A * W + 2 * (A * ∑ i, ‖frameDeriv e i w x‖ₑ ^ 2) +
          2 * ((∑ i, ‖frameDeriv e i χ x‖ₑ ^ 2) * W) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_add,
          add_assoc]
    _ ≤ 2 * (A * W) + 2 * (A * ∑ i, ‖frameDeriv e i w x‖ₑ ^ 2) +
          2 * ((∑ i, ‖frameDeriv e i χ x‖ₑ ^ 2) * W) +
          2 * ((∑ i, ‖frameDeriv e i χ x‖ₑ ^ 2) * ∑ i, ‖frameDeriv e i w x‖ₑ ^ 2) := by
        refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_self_add
        rw [two_mul (A * W)]
        exact le_self_add
    _ = _ := by ring

/-- A sum of squares is at most the square of the sum. -/
private theorem tsum_sq_le {κ : Type*} (a : κ → ℝ≥0∞) : ∑' k, a k ^ 2 ≤ (∑' k, a k) ^ 2 := by
  rw [sq, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [sq]
  gcongr
  exact ENNReal.le_tsum k

variable [MeasurableSpace M]

variable (I) in
/-- The derivatives of smooth functions along the frame are measurable. -/
def IsMeasurableFrame {ι : Type*} (e : ι → (x : M) → TangentSpace I x) : Prop :=
  ∀ i (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f → Measurable (frameDeriv e i f)

variable [IsManifold I ∞ M] [BorelSpace M]

omit [Fintype ι] in
/-- Smooth frames are measurable. -/
theorem isMeasurableFrame (he : IsLocalFrameOn I E ∞ e univ) : IsMeasurableFrame I e :=
  fun i _ hf => (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf
    (by simp)).measurable

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The energy of a function along a frame: the integral of the squares of its values and of its
derivatives. -/
def frameEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → (x : M) → TangentSpace I x) (w : M → V) : ℝ≥0∞ :=
  ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i w x‖ₑ ^ 2) ∂frameVolume e

/-- The norm of a derivative in square mean is bounded by the energy. -/
theorem eLpNorm_frameDeriv_le (w : M → ℝ) (i : ι) :
    eLpNorm (frameDeriv e i w) 2 (frameVolume e) ≤ frameEnergy e w ^ (1 / 2 : ℝ) := by
  have h : eLpNorm (frameDeriv e i w) 2 (frameVolume e) ^ 2 ≤ frameEnergy e w :=
    (eLpNorm_pow_eq_lintegral _ _ 2).trans_le (lintegral_mono fun x =>
      (Finset.single_le_sum (f := fun i => ‖frameDeriv e i w x‖ₑ ^ 2) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans le_add_self)
  rwa [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_ofNat]

variable (I) in
/-- The inequality of Sobolev of dimension four, with the constant `C`, for smooth functions with
compact support in `S`. -/
def IsSobolevPiece (e : ι → (x : M) → TangentSpace I x) (S : Set M) (C : ℝ≥0) : Prop :=
  ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w → tsupport w ⊆ S →
    ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e ≤ C * frameEnergy e w ^ 2

namespace IsSobolevPiece

/-- Smaller pieces and larger constants. -/
theorem mono {S T : Set M} {C D : ℝ≥0} (h : IsSobolevPiece I e T C) (hS : S ⊆ T) (hC : C ≤ D) :
    IsSobolevPiece I e S D := fun w hw hwc hws =>
  (h w hw hwc (hws.trans hS)).trans (by gcongr)

/-- **Pieces together**: the constant depends only on those of the pieces and on the squares of the
cut-offs. -/
theorem of_cutoffs (he : IsMeasurableFrame I e) {κ : Type*} [Countable κ] {χ : κ → M → ℝ}
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k)) {S : Set M} {T : κ → Set M} {C K : ℝ≥0}
    (h1 : ∀ x ∈ S, ∃ k, χ k x = 1)
    (hK : ∀ x, ∑' k, (‖χ k x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i (χ k) x‖ₑ ^ 2) ≤ K)
    (hT : ∀ k, S ∩ tsupport (χ k) ⊆ T k) (h : ∀ k, IsSobolevPiece I e (T k) C) :
    IsSobolevPiece I e S (C * (2 * K) ^ 2) := by
  intro w hw hwc hws
  have hm (k : κ) : ContMDiff I 𝓘(ℝ) ∞ fun x => χ k x * w x := (hχ k).mul hw
  have hE : ∑' k, frameEnergy e (fun x => χ k x * w x) ≤ 2 * K * frameEnergy e w := by
    unfold frameEnergy
    rw [← lintegral_tsum fun k => ?_, ← lintegral_const_mul' _ _ (by finiteness)]
    · refine lintegral_mono fun x => ?_
      refine (ENNReal.tsum_le_tsum fun k => energy_mul_le ((hχ k).mdifferentiable (by simp) x)
        (hw.mdifferentiable (by simp) x)).trans ?_
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      gcongr
      exact hK x
    · exact (((hm k).continuous.measurable.enorm.pow_const 2).add (Finset.measurable_fun_sum _
        fun i _ => (he i _ (hm k)).enorm.pow_const 2)).aemeasurable
  calc ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e
      ≤ ∫⁻ x, ∑' k, ‖χ k x * w x‖ₑ ^ 4 ∂frameVolume e := lintegral_mono fun x => by
        by_cases hx : x ∈ S
        · obtain ⟨k, hk⟩ := h1 x hx
          exact le_of_eq_of_le (by rw [hk, one_mul]) (ENNReal.le_tsum k)
        · simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hws h')]
    _ = ∑' k, ∫⁻ x, ‖χ k x * w x‖ₑ ^ 4 ∂frameVolume e :=
        lintegral_tsum fun k => ((hm k).continuous.measurable.enorm.pow_const 4).aemeasurable
    _ ≤ ∑' k, C * frameEnergy e (fun x => χ k x * w x) ^ 2 := ENNReal.tsum_le_tsum fun k =>
        h k _ (hm k) hwc.mul_left fun x hx => hT k
          ⟨hws (tsupport_mul_subset_right hx), tsupport_mul_subset_left hx⟩
    _ ≤ C * (2 * K * frameEnergy e w) ^ 2 := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact (tsum_sq_le _).trans (by gcongr)
    _ = _ := by
        push_cast
        ring

section Comp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space M]
  {e' : ι → (x : N) → TangentSpace I' x} {j : OpenPartialHomeomorph N M}

/-- Partial diffeomorphisms which preserve derivatives along the frames and volumes carry pieces to
pieces. -/
theorem comp_of_lintegral (he : IsMeasurableFrame I e) (hj : ContMDiffOn I I' ∞ j.symm j.target)
    (hd : ∀ i, ∀ x ∈ j.source, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      frameDeriv e' i (f ∘ j) x = frameDeriv e i f (j x))
    (hv : ∀ f : M → ℝ≥0∞, Measurable f →
      ∫⁻ x in j.source, f (j x) ∂frameVolume e' = ∫⁻ y in j.target, f y ∂frameVolume e)
    {S : Set M} {C : ℝ≥0} (h : IsSobolevPiece I e S C) :
    IsSobolevPiece I' e' (j.source ∩ j ⁻¹' S) C := by
  intro v hv' hvc hvs
  have hsub : tsupport v ⊆ j.source := fun x hx => (hvs hx).1
  set u := j.target.indicator (v ∘ j.symm)
  have hK : IsCompact (j '' tsupport v) := hvc.image_of_continuousOn (j.continuousOn.mono hsub)
  have h0 : ∀ y ∉ j '' tsupport v, u y = 0 := fun y hy => by
    by_cases hyt : y ∈ j.target
    · exact (indicator_of_mem hyt _).trans (image_eq_zero_of_notMem_tsupport (f := v)
        fun h => hy ⟨_, h, j.right_inv hyt⟩)
    · exact indicator_of_notMem hyt _
  have huj : ∀ x ∈ j.source, u (j x) = v x := fun x hx =>
    (indicator_of_mem (j.map_source hx) _).trans (congrArg v (j.left_inv hx))
  have hts : tsupport u ⊆ j '' tsupport v :=
    closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK.isClosed
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := fun y => by
    by_cases hy : y ∈ j.target
    · refine (hv'.contMDiffAt.comp y (hj.contMDiffAt
        (j.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hyK : y ∉ j '' tsupport v := by
        rintro ⟨x, hx, rfl⟩
        exact hy (j.map_source (hsub hx))
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      exact h0 z hz
  have hd' : ∀ i, ∀ x ∈ j.source, frameDeriv e i u (j x) = frameDeriv e' i v x := fun i x hx => by
    rw [← hd i x hx u hu]
    have hev : u ∘ j =ᶠ[𝓝 x] v := by
      filter_upwards [j.open_source.mem_nhds hx] with z hz
      exact huj z hz
    unfold frameDeriv
    rw [hev.mfderiv_eq]
    rfl
  -- integrals of functions which vanish off the source and off the target
  have hint {f : N → ℝ≥0∞} {g : M → ℝ≥0∞} (hg : Measurable g) (hf : ∀ x ∉ j.source, f x = 0)
      (hg0 : ∀ y ∉ j.target, g y = 0) (hfg : ∀ x ∈ j.source, g (j x) = f x) :
      ∫⁻ x, f x ∂frameVolume e' = ∫⁻ y, g y ∂frameVolume e := by
    have hf' : j.source.indicator f = f :=
      indicator_eq_self.2 fun x hx => by_contra fun h => hx (hf x h)
    have hg' : j.target.indicator g = g :=
      indicator_eq_self.2 fun x hx => by_contra fun h => hx (hg0 x h)
    rw [← hf', ← hg', lintegral_indicator j.open_source.measurableSet,
      lintegral_indicator j.open_target.measurableSet, ← hv g hg]
    exact (setLIntegral_congr_fun j.open_source.measurableSet fun x hx => hfg x hx).symm
  have hmu : Measurable u := hu.continuous.measurable
  have hv0 : ∀ x ∉ j.source, v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  have hu0 : ∀ y ∉ j.target, u y = 0 := fun y hy => indicator_of_notMem hy _
  have h4 : ∫⁻ x, ‖v x‖ₑ ^ 4 ∂frameVolume e' = ∫⁻ y, ‖u y‖ₑ ^ 4 ∂frameVolume e :=
    hint (hmu.enorm.pow_const 4) (fun x hx => by simp [hv0 x hx]) (fun y hy => by simp [hu0 y hy])
      fun x hx => by rw [huj x hx]
  have h2 : frameEnergy e' v = frameEnergy e u := by
    refine hint ?_ (fun x hx => ?_) (fun y hy => ?_) fun x hx => ?_
    · exact (hmu.enorm.pow_const 2).add
        (Finset.measurable_fun_sum _ fun i _ => (he i u hu).enorm.pow_const 2)
    · simp [hv0 x hx, frameDeriv_eq_zero_of_notMem_tsupport e' _ fun h => hx (hsub h)]
    · have hy' : y ∉ tsupport u := fun h => hy (by
        obtain ⟨x, hx, rfl⟩ := hts h
        exact j.map_source (hsub hx))
      simp [hu0 y hy, frameDeriv_eq_zero_of_notMem_tsupport e _ hy']
    · rw [huj x hx]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hd' i x hx]
  rw [h4, h2]
  exact h u hu (HasCompactSupport.intro hK h0) (hts.trans (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hvs hx).2))

end Comp

/-- **Along identifications** of framed manifolds pieces are carried to pieces. -/
theorem comp [T2Space M] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
    [BorelSpace N] [BoundarylessManifold I' N] [SigmaCompactSpace N]
    {e' : ι → (x : N) → TangentSpace I' x} {j : OpenPartialHomeomorph N M}
    (he : IsMeasurableFrame I e) (hj : IsFrameIdentification e' e j) {S : Set M} {C : ℝ≥0}
    (h : IsSobolevPiece I e S C) : IsSobolevPiece I' e' (j.source ∩ j ⁻¹' S) C :=
  h.comp_of_lintegral he hj.contMDiffOn_symm
    (fun i _ hx _ hf => hj.frameDeriv_comp hx i (hf.mdifferentiableAt (by simp)))
    fun f hf => by rw [← hj.map_restrict, lintegral_map' hf.aemeasurable (hj.aemeasurable _)]

end IsSobolevPiece

end FurtherProofs.PropertyP
