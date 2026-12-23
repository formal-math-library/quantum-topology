/-
Circles of a surface that are long curves in coordinates of the plane.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FurtherProofs.BorderedSlides.CircleComplement
import Canon.Lemmas.FurtherProofs.BorderedSlides.LongCurve

/-!
# Circles as curves of the plane

Coordinates of the plane on a closed surface turn a circle that agrees far out with the real axis
into a long curve.

## Main results

* `FurtherProofs.BorderedSlides.isLongCurve_preimage`: circles in the coordinates.
* `FurtherProofs.BorderedSlides.isLongCurve_graph`: graphs of functions with bounded support.
-/

open Set Function Filter
open FloerAnalysis.Isotopy (exists_isBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]

/-- A smooth circle on a surface is a smooth curve in smooth coordinates of the plane. -/
theorem isCurveAt_preimage {f : Circle → Y} (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f)
    {e : OpenPartialHomeomorph ℂ Y} (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) {p : ℂ} (hp : p ∈ e.source)
    (hpf : e p ∈ range f) : PlaneCurve.IsCurveAt (e.source ∩ e ⁻¹' range f) p := by
  obtain ⟨hγ, hper, hd, hinj⟩ := hf.comp_circleExp (by simp)
  obtain ⟨G, hG, hG0, -, -⟩ := exists_isBand (n := Unit) (γ := fun _ => f ∘ Circle.exp)
    (fun _ => hγ) (fun _ => hper) (fun _ s h => hd s (by ext; exact h)) (fun _ => hinj)
    (fun x y h => absurd (Subsingleton.elim x y) h) isClosed_empty fun _ => disjoint_empty _
  obtain ⟨u, hu⟩ := hpf
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨Φ, hΦm, hΦ⟩ := (hG ()).isLocalDiffeomorphAt (θ, 0) (by simp)
  obtain ⟨c, hcm, hcG, hcs, hcs'⟩ : ∃ c : OpenPartialHomeomorph (ℝ × ℝ) Y, (θ, 0) ∈ c.source ∧
      EqOn (G ()) c c.source ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ c.symm c.target :=
    ⟨Φ.toOpenPartialHomeomorph, hΦm, hΦ, Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun⟩
  have hp0 : c (θ, 0) = e p := (hcG hcm).symm.trans ((hG0 () θ).trans hu)
  -- the height in the band, read in the plane
  set U : Set ℂ := e.source ∩ e ⁻¹' (c.target ∩ c.symm ⁻¹' {q | |q.2| < 1}) with hUdef
  have hU : IsOpen U := e.isOpen_inter_preimage
    (c.isOpen_inter_preimage_symm (isOpen_lt continuous_snd.abs continuous_const))
  have hpt : e p ∈ c.target := hp0 ▸ c.map_source hcm
  have hps : c.symm (e p) = (θ, 0) := hp0 ▸ c.left_inv hcm
  have hpU : p ∈ U := ⟨hp, hpt, by simp [hps]⟩
  have hk : ContDiffOn ℝ ∞ (fun v => c.symm (e v)) U :=
    (hcs'.comp (he.mono inter_subset_left) fun v hv => hv.2.1).contDiffOn
  refine ⟨U, fun v => (c.symm (e v)).2, hU, hpU, hk.snd, fun h0 => ?_, ?_⟩
  · have hq : ContDiffAt ℝ ∞ (e.symm ∘ c) (θ, 0) := ContMDiffAt.contDiffAt <|
      ContMDiffAt.comp (θ, 0) (he'.contMDiffAt (e.open_target.mem_nhds (hp0 ▸ e.map_source hp)))
        (hcs.contMDiffAt (c.open_source.mem_nhds hcm))
    have hqp : (e.symm ∘ c) (θ, 0) = p := (congrArg e.symm hp0).trans (e.left_inv hp)
    have h1 : HasFDerivAt (fun v => (c.symm (e v)).2) (0 : ℂ →L[ℝ] ℝ) ((e.symm ∘ c) (θ, 0)) := by
      rw [hqp, ← h0]
      exact ((hk.snd.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp (θ, 0) (hq.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt ((fun v => (c.symm (e v)).2) ∘ e.symm ∘ c)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, 0) :=
      hasFDerivAt_snd.congr_of_eventuallyEq (by
        filter_upwards [(c.isOpen_inter_preimage e.open_target).mem_nhds
          ⟨hcm, (hp0 ▸ e.map_source hp : c (θ, 0) ∈ e.target)⟩] with q hq
        simp only [comp_apply, e.right_inv hq.2, c.left_inv hq.1])
    simpa using congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) (h2.unique h3)
  · ext v
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_congr_left_iff]
    intro hv
    have hv' : G () (c.symm (e v)) = e v := (hcG (c.map_target hv.2.1)).trans (c.right_inv hv.2.1)
    constructor
    · rintro ⟨-, w, hw⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      exact ((hG ()).injective (t, 0) (c.symm (e v)) (by simp) hv.2.2
        ((hG0 () t).trans (hw.trans hv'.symm))).1.symm
    · intro h
      refine ⟨hv.1, Circle.exp (c.symm (e v)).1, ?_⟩
      refine (hG0 () _).symm.trans (Eq.trans ?_ hv')
      exact congrArg (G ()) (Prod.ext rfl h.symm)

omit [CompactSpace Y] in
/-- The complement of a connected part of a simple closed curve is connected. -/
theorem isPreconnected_range_diff {g : Circle → Y} (hg : Continuous g) (hi : Injective g)
    {s : Set Y} (hs : IsPreconnected s) (hsg : s ⊆ range g) : IsPreconnected (range g \ s) := by
  have hemb := hg.isClosedEmbedding hi
  have h1 : IsPreconnected (g ⁻¹' s) := by
    rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_inter_range,
      inter_eq_left.2 hsg]
    exact hs
  have h2 := (isPreconnected_compl_circle h1).image g hg.continuousOn
  rwa [← preimage_compl, image_preimage_eq_inter_range, inter_comm, ← sdiff_eq] at h2

/-- **A circle in coordinates is a long curve** when it is the real axis far out and differs from
another circle, which is the whole axis there, in a bounded set of the coordinates only. -/
theorem isLongCurve_preimage {f a : Circle → Y}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (ha : Continuous a) (hai : Injective a)
    {e : OpenPartialHomeomorph ℂ Y} (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) {A W : Set ℂ} (hA : IsClosed A)
    (hAe : A ⊆ e.source) (hW : IsOpen W) (hWA : W ⊆ A) (hfW : A ∩ e ⁻¹' range f ⊆ W)
    (haxis : ∀ v : ℂ, v.im = 0 → v ∈ A) (haA : ∀ v ∈ A, e v ∈ range a ↔ v.im = 0)
    (hout : range f \ e '' A = range a \ e '' A) {R : ℝ}
    (hR : ∀ v, R < ‖v‖ → v ∈ A ∧ (e v ∈ range f ↔ v.im = 0)) :
    IsLongCurve (A ∩ e ⁻¹' range f) where
  isClosed := (he.continuousOn.mono hAe).preimage_isClosed_of_isClosed hA
    (isCompact_range hf.contMDiff.continuous).isClosed
  isPreconnected := by
    have h1 : range a \ e '' A = range a \ e '' {v | v.im = 0} := by
      ext y
      refine and_congr_right fun hy => not_congr ⟨?_, fun h => image_mono haxis h⟩
      rintro ⟨v, hv, rfl⟩
      exact ⟨v, (haA v hv).1 hy, rfl⟩
    have h2 : IsPreconnected (range f \ e '' A) := by
      rw [hout, h1]
      refine isPreconnected_range_diff ha hai (IsPreconnected.image ?_ e
        (he.continuousOn.mono fun v hv => hAe (haxis v hv))) ?_
      · have h3 : Convex ℝ {v : ℂ | v.im = 0} := by
          exact convex_hyperplane (f := Complex.im) Complex.imLm.isLinear 0
        exact h3.isPreconnected
      · exact image_subset_iff.2 fun v hv => (haA v (haxis v hv)).2 hv
    have h3 := isPreconnected_range_diff hf.contMDiff.continuous hf.isEmbedding.injective h2
      sdiff_subset
    rw [sdiff_sdiff_right_self] at h3
    have h4 : A ∩ e ⁻¹' range f = e.symm '' (range f ∩ e '' A) := by
      refine Subset.antisymm (fun v hv => ⟨e v, ⟨hv.2, v, hv.1, rfl⟩, e.left_inv (hAe hv.1)⟩) ?_
      rintro _ ⟨_, ⟨hy, v, hv, rfl⟩, rfl⟩
      rw [e.left_inv (hAe hv)]
      exact ⟨hv, hy⟩
    rw [h4]
    refine h3.image _ (he'.continuousOn.mono ?_)
    rintro _ ⟨-, v, hv, rfl⟩
    exact e.map_source (hAe hv)
  isCurveAt p hp := (isCurveAt_preimage hf he he' (hAe hp.1) hp.2).of_inter_eq hW (hfW hp) (by
    ext v
    exact ⟨fun h => ⟨⟨hWA h.2, h.1.2⟩, h.2⟩, fun h => ⟨⟨hAe h.1.1, h.1.2⟩, h.2⟩⟩)
  exists_radius := ⟨R, fun v hv => ⟨fun h => (hR v hv).2.1 h.2,
    fun h => ⟨(hR v hv).1, (hR v hv).2.2 h⟩⟩⟩

/-- The graph of a smooth function with bounded support is a long curve. -/
theorem isLongCurve_graph {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hR : ∀ s, R < |s| → φ s = 0) : IsLongCurve {v : ℂ | v.im = φ v.re} where
  isClosed := isClosed_eq Complex.continuous_im (hφ.continuous.comp Complex.continuous_re)
  isPreconnected := by
    have h : {v : ℂ | v.im = φ v.re} = range fun s : ℝ => (⟨s, φ s⟩ : ℂ) := by
      ext v
      exact ⟨fun h => ⟨v.re, Complex.ext rfl h.symm⟩, by rintro ⟨s, rfl⟩; rfl⟩
    rw [h]
    refine isPreconnected_range ?_
    have := hφ.continuous
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  isCurveAt p _ := by
    have hs : ContDiff ℝ ∞ fun v : ℂ => v.im - φ v.re :=
      Complex.imCLM.contDiff.sub (hφ.comp Complex.reCLM.contDiff)
    refine ⟨univ, fun v => v.im - φ v.re, isOpen_univ, mem_univ p, hs.contDiffOn, fun h0 => ?_, ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => p + t • Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add p
      have h2 := (hs.differentiable (by simp) (p + (0 : ℝ) • Complex.I)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h1
      rw [zero_smul, add_zero, h0] at h2
      have h3 : HasDerivAt ((fun v : ℂ => v.im - φ v.re) ∘ fun t : ℝ => p + t • Complex.I) 1 0 := by
        refine ((hasDerivAt_id' (0 : ℝ)).add_const (p.im - φ p.re)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)
        simp
        ring
      simpa using h2.unique h3
    · ext v
      simp [sub_eq_zero]
  exists_radius := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    refine ⟨|R| + |M|, fun v hv => ?_⟩
    show v.im = φ v.re ↔ v.im = 0
    rcases lt_or_ge R |v.re| with h | h
    · rw [hR _ h]
    · have h1 := hM v.re (abs_le.1 (h.trans (le_abs_self R)))
      have h2 := Complex.norm_le_abs_re_add_abs_im v
      rw [Real.norm_eq_abs] at h1
      have h3 : |M| < |v.im| := by linarith [le_abs_self R]
      constructor <;> intro h4
      · rw [h4] at h3
        linarith [le_abs_self M]
      · rw [h4, abs_zero] at h3
        linarith [abs_nonneg M]

end FurtherProofs.BorderedSlides
