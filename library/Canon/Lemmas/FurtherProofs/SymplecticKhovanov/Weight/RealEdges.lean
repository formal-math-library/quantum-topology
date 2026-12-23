/-
Bounds for functions on a strip that are real on its edges.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Conformal
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TurningEdges

/-!
# Functions with real values on the edges of a strip

Let a function on a closed strip be holomorphic inside, and up to constant factors real on the two
edges, wherever it is large.  Then it is bounded by its values at the ends of the strip.

## Main results

* `SymplecticKhovanov.differentiableWithinAt_of_interior`: smooth functions are holomorphic up to
  the edges.
* `SymplecticKhovanov.norm_le_of_real_edges`: the bound.
-/

open Set Filter Topology Complex

noncomputable section

namespace SymplecticKhovanov

variable {S : Set ℂ} {f : ℂ → ℂ} {z : ℂ} {R T : ℝ}

/-- A function that is smooth on a convex subset is holomorphic at a point of the frontier, if it is
so at the inner points nearby. -/
theorem differentiableWithinAt_of_interior (hS : Convex ℝ S) (hne : (interior S).Nonempty)
    (hf : ContDiffOn ℝ 1 f S) (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝[interior S] z, DifferentiableAt ℂ f w) : DifferentiableWithinAt ℂ f S z := by
  have hu := uniqueDiffOn_convex hS hne
  refine (differentiableWithinAt_complex_iff_differentiableWithinAt_real (hu z hz)).2
    ⟨hf.differentiableOn one_ne_zero z hz, ?_⟩
  have : (𝓝[interior S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (hS.closure_interior_eq_closure_of_nonempty_interior hne ▸ subset_closure hz)
  have h1 := ((hf.continuousOn_fderivWithin hu le_rfl) z hz).mono interior_subset
  refine tendsto_nhds_unique_of_eventuallyEq (h1.clm_apply continuousWithinAt_const)
    (Tendsto.const_smul (h1.clm_apply continuousWithinAt_const) I) ?_
  filter_upwards [h, self_mem_nhdsWithin] with w hw hwS
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hwS)]
  exact (differentiableAt_complex_iff_differentiableAt_real.1 hw).2

/-- A function with real values along a vertical line, up to a constant factor, does not turn. -/
theorem isTurning_of_im_eq_zero {c : ℂ} (hf : ContinuousAt (fun y : ℝ => f (z.re + y * I)) z.im)
    (hc : c ≠ 0) (h0 : f z ≠ 0) (h : ∀ᶠ y : ℝ in 𝓝 z.im, (c * f (z.re + y * I)).im = 0) :
    IsTurning f 1 0 z := by
  have hz : f (z.re + z.im * I) = f z := congrArg f (re_add_im z)
  have h1 : ContinuousAt (fun y : ℝ => (f (z.re + y * I) / f z).re) z.im :=
    continuous_re.continuousAt.comp (hf.div_const _)
  have h2 : 0 < (f (z.re + z.im * I) / f z).re := by
    rw [hz, div_self h0]
    exact one_pos
  have h3 := h.self_of_nhds
  rw [hz] at h3
  refine ⟨f z / ‖f z‖, ?_⟩
  filter_upwards [h, h1.eventually (lt_mem_nhds h2)] with y hy hy'
  have h4 : f (z.re + y * I) / f z = (f (z.re + y * I) / f z).re := by
    rw [← mul_div_mul_left _ _ hc]
    refine Complex.ext rfl ?_
    rw [div_im, hy, h3, ofReal_im]
    ring
  have h5 : ‖f (z.re + y * I)‖ / ‖f z‖ = (f (z.re + y * I) / f z).re := by
    rw [← norm_div, h4, norm_real, Real.norm_of_nonneg hy'.le, ofReal_re]
  have h6 : (‖f (z.re + y * I)‖ / ‖f z‖ : ℂ) = f (z.re + y * I) / f z := by
    rw [h4, ← h5, ofReal_div]
  simp only [Pi.zero_apply, mul_zero, ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [← mul_div_assoc, mul_div_right_comm, h6, div_mul_cancel₀ _ h0]

/-- **Functions with real values on the edges of a strip.**  Where the function is larger than `R`
it is holomorphic inside the strip, and up to constant factors real on the edges. -/
theorem norm_le_of_real_edges (hf : ContDiffOn ℝ 1 f {w | w.re ∈ Icc (0 : ℝ) 1}) (hR : 0 ≤ R)
    (hol : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → R < ‖f w‖ → DifferentiableAt ℂ f w) {c c' : ℂ}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (h0 : ∀ w : ℂ, w.re = 0 → R < ‖f w‖ → (c * f w).im = 0)
    (h1 : ∀ w : ℂ, w.re = 1 → R < ‖f w‖ → (c' * f w).im = 0)
    (hT : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → T ≤ |w.im| → ‖f w‖ ≤ R) (hz : z.re ∈ Icc (0 : ℝ) 1) :
    ‖f z‖ ≤ R := by
  set S : Set ℂ := {w | w.re ∈ Icc (0 : ℝ) 1} with hS
  have hconv : Convex ℝ S := (convex_Icc 0 1).is_linear_preimage reLm.isLinear
  have hint : interior S = {w | w.re ∈ Ioo (0 : ℝ) 1} :=
    (interior_preimage_re _).trans (by rw [interior_Icc]; rfl)
  have hne : (interior S).Nonempty := ⟨(1 / 2 : ℝ), by rw [hint]; norm_num⟩
  set K : Set ℂ := Icc 0 1 ×ℂ Icc (-max T |z.im|) (max T |z.im|) with hK
  have hKz : z ∈ K := ⟨hz, neg_le_of_abs_le (le_max_right _ _), le_of_abs_le (le_max_right _ _)⟩
  -- the points nearby
  have hnear {w : ℂ} (hw : w ∈ S) (hlt : R < ‖f w‖) : ∀ᶠ v in 𝓝[S] w, v ∈ K ∧ R < ‖f v‖ := by
    have h2 : w.im ∈ Ioo (-max T |z.im|) (max T |z.im|) :=
      abs_lt.1 ((not_le.1 fun h => hlt.not_ge (hT w hw h)).trans_le (le_max_left _ _))
    filter_upwards [self_mem_nhdsWithin, (hf.continuousOn.norm w hw).eventually (lt_mem_nhds hlt),
      nhdsWithin_le_nhds (continuous_im.continuousAt.eventually (Ioo_mem_nhds h2.1 h2.2))]
      with v hv hv' hv'' using ⟨⟨hv, Ioo_subset_Icc_self hv''⟩, hv'⟩
  have hd {w : ℂ} (hw : w ∈ S) (hlt : R < ‖f w‖) : DifferentiableWithinAt ℂ f S w := by
    refine differentiableWithinAt_of_interior hconv hne hf hw ?_
    filter_upwards [nhdsWithin_mono w interior_subset (hnear hw hlt), self_mem_nhdsWithin]
      with v hv hv'
    exact hol v (hint.subset hv') hv.2
  have hturn {w c : ℂ} (hw : w ∈ S) (hlt : R < ‖f w‖) (hc : c ≠ 0)
      (h : ∀ v : ℂ, v.re = w.re → R < ‖f v‖ → (c * f v).im = 0) : IsTurning f 1 0 w := by
    have h2 : Continuous fun y : ℝ => f (w.re + y * I) :=
      hf.continuousOn.comp_continuous (by fun_prop) fun y => by simpa [hS] using hw
    refine isTurning_of_im_eq_zero h2.continuousAt hc (norm_pos_iff.1 (hR.trans_lt hlt)) ?_
    have h3 : R < ‖f (w.re + w.im * I)‖ := by rwa [re_add_im]
    filter_upwards [h2.norm.continuousAt.eventually (lt_mem_nhds h3)] with y hy
      using h _ (by simp) hy
  refine norm_le_of_isTurning_strip (isCompact_Icc.reProdIm isCompact_Icc)
    (hf.continuousOn.mono fun w hw => hw.1) hR one_pos (differentiable_const 0)
    (differentiable_const 0) (fun w hw hlt => ?_) hKz
  have hwS : w ∈ S := hw.1
  obtain h2 | h2 := hwS.1.eq_or_lt
  · have h3 : S ∈ 𝓝[{v : ℂ | 0 ≤ v.re}] w := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuous_re.continuousAt.eventually
        (gt_mem_nhds (h2.symm.trans_lt one_pos)))] with v hv hv' using ⟨hv, hv'.le⟩
    exact .inr (.inl ⟨h2.symm, ((hnear hwS hlt).filter_mono (nhdsWithin_le_of_mem h3)).mono
      fun v hv => hv.1,
      (hd hwS hlt).mono_of_mem_nhdsWithin h3, hturn hwS hlt hc fun v hv => h0 v (hv.trans h2.symm)⟩)
  obtain h3 | h3 := hwS.2.eq_or_lt
  · have h4 : S ∈ 𝓝[{v : ℂ | v.re ≤ 1}] w := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuous_re.continuousAt.eventually
        (lt_mem_nhds h2))] with v hv hv' using ⟨hv'.le, hv⟩
    exact .inr (.inr ⟨h3, ((hnear hwS hlt).filter_mono (nhdsWithin_le_of_mem h4)).mono
      fun v hv => hv.1,
      (hd hwS hlt).mono_of_mem_nhdsWithin h4, hturn hwS hlt hc' fun v hv => h1 v (hv.trans h3)⟩)
  · have h4 : interior S ∈ 𝓝 w := isOpen_interior.mem_nhds (hint ▸ ⟨h2, h3⟩)
    have h5 := hnear hwS hlt
    rw [nhdsWithin_eq_nhds.2 (mem_of_superset h4 interior_subset)] at h5
    refine .inl ?_
    filter_upwards [h4, h5] with v hv hv' using ⟨hv'.1, hol v (hint.subset hv) hv'.2⟩

end SymplecticKhovanov
