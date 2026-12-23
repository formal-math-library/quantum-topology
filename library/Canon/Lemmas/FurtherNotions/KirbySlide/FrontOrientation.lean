/-
The front boundary of a relative handlebody is oriented.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Opposite
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Front

/-!
# The orientation of the front boundary

The two ends of every 1-handle are attached with opposite orientations, so the identification of
the collars of its feet preserves the orientation of space, and the front boundary is oriented.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.exists_orientation`: the orientation of the front boundary
  that is given by an orientation of space.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region}

instance sigmaCompactSpace_front : SigmaCompactSpace R.Front := by
  have := R.outside.isOpen.locallyCompactSpace
  rw [← isSigmaCompact_univ_iff, ← R.surjective_toFront.range_eq]
  exact isSigmaCompact_range isLocalDiffeomorph_toFront.contMDiff.continuous

/-- Near a point the identification with a given point is a smooth map that preserves the
orientation of space. -/
theorem exists_transition_det_pos {p q : R.outside} (h : R.Rel p q) :
    ∃ g : Space → Space, ContDiffAt ℝ ∞ g p ∧ g p = q ∧ (∀ᶠ z in 𝓝 (p : Space), R.Rel z (g z)) ∧
      0 < (fderiv ℝ g p).det := by
  obtain h | ⟨φ, hφ, b, v, hv, hp, hq⟩ := h
  · exact ⟨id, contDiffAt_id, h, Filter.Eventually.of_forall fun _ => Or.inl rfl, by
      rw [fderiv_id]
      simp [ContinuousLinearMap.det]⟩
  have hvb := mem_closedBall_of_mem_shell hv
  have hdet := R.det_ne_zero hφ b hvb
  have hc : ContDiffAt ℝ ∞ (φ b) v := (R.isFeet.contDiff φ hφ b).contDiffAt
  have hd : HasFDerivAt (φ b) (((fderiv ℝ (φ b) v).toContinuousLinearEquivOfDetNeZero hdet :
      Space ≃L[ℝ] Space) : Space →L[ℝ] Space) v := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hl := hc.localInverse_apply_image hd (by simp)
  have hlc := hc.to_localInverse hd (by simp)
  have hr := (hc.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have hleft := (hc.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  have hi : ContDiffAt ℝ ∞ invert v := contDiffAt_invert (ne_zero_of_mem_shell hv)
  have hc' : ContDiff ℝ ∞ (φ !b) := R.isFeet.contDiff φ hφ !b
  have hg : ContDiffAt ℝ ∞ (fun z => φ (!b) (invert (hc.localInverse hd (by simp) z))) (φ b v) :=
    hc'.contDiffAt.comp _ (ContDiffAt.comp _ (by rwa [hl]) hlc)
  refine ⟨fun z => φ (!b) (invert (hc.localInverse hd (by simp) z)), hp ▸ hg, ?_, ?_, ?_⟩
  · rw [hp, hq]
    exact congrArg (fun w => φ (!b) (invert w)) hl
  · rw [hp]
    filter_upwards [hr, hlc.continuousAt.eventually (isOpen_shell.mem_nhds (by rwa [hl]))]
      with z h1 h2
    exact Or.inr ⟨φ, hφ, b, _, h2, h1.symm, rfl⟩
  · rw [hp]
    have e1 := fderiv_comp v (hg.differentiableAt (by simp)) (hc.differentiableAt (by simp))
    have e2 := fderiv_comp v (hc'.contDiffAt.differentiableAt (x := invert v) (by simp))
      (hi.differentiableAt (by simp))
    have e3 : (fun z => φ (!b) (invert (hc.localInverse hd (by simp) z))) ∘ φ b =ᶠ[𝓝 v]
        φ (!b) ∘ invert := by
      filter_upwards [hleft] with w hw
      exact congrArg (fun w => φ (!b) (invert w)) hw
    rw [← e3.fderiv_eq, e1] at e2
    have e4 := congrArg ContinuousLinearMap.det e2
    have hinv : (fderiv ℝ invert v).det < 0 := by
      have := Manifold.det_fderiv_unitInversion_neg (ne_zero_of_mem_shell hv)
      rwa [show (fun z : Space => (‖z‖ ^ 2)⁻¹ • z) = invert from
        funext Manifold.unitInversion_eq] at this
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at e4 hinv ⊢
    have hvb' := mem_closedBall_of_mem_shell (invert_mem_shell hv)
    cases b
    · have h1 := R.isFeet.det_false_pos φ hφ v hvb
      have h2 := R.isFeet.det_true_neg φ hφ _ hvb'
      simp only [ContinuousLinearMap.det] at h1 h2
      exact pos_of_mul_pos_left (e4 ▸ mul_pos_of_neg_of_neg h2 hinv) h1.le
    · have h1 := R.isFeet.det_true_neg φ hφ v hvb
      have h2 := R.isFeet.det_false_pos φ hφ _ hvb'
      simp only [ContinuousLinearMap.det] at h1 h2
      exact pos_of_mul_neg_left (e4 ▸ mul_neg_of_pos_of_neg h2 hinv) h1.le

/-- **The orientation of the front boundary** that is given by an orientation of space. -/
theorem exists_orientation (u : Orientation ℝ Space (Fin (Module.finrank ℝ Space))) :
    ∃ o : Manifold.Orientation (𝓡 3) R.Front,
      ((Manifold.Orientation.ofModel (𝓡 3) u).restrictOpens R.outside).Preserves o R.toFront := by
  classical
  refine (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    isLocalDiffeomorph_toFront R.surjective_toFront fun p q h => ?_).exists
  obtain ⟨g, hg, hgp, hr, hdet⟩ := exists_transition_det_pos (toFront_eq_toFront_iff.1 h)
  have hmem : ∀ᶠ z in 𝓝 (p : Space), g z ∈ R.outside :=
    hg.continuousAt.eventually (R.outside.isOpen.mem_nhds (by rw [hgp]; exact q.2))
  let f : R.outside → R.outside := fun z => if hz : g z ∈ R.outside then ⟨g z, hz⟩ else q
  have hf : ∀ᶠ z in 𝓝 p, (f z : Space) = g z := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hmem] with z hz
    exact congrArg Subtype.val (dif_pos hz)
  have hfp : f p = q := Subtype.ext ((hf.self_of_nhds).trans hgp)
  have hsmooth : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f) p :=
    (hg.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq hf
  have hfs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f p := by
    refine ((Manifold.isLocalDiffeomorph_subtype_val R.outside
      (f p)).contMDiffAt_comp_iff_left ?_).1 hsmooth
    exact IsInducing.subtypeVal.continuousAt_iff.2 hsmooth.continuousAt
  have hv := Manifold.Orientation.restrictOpens_preserves
    (Manifold.Orientation.ofModel (𝓡 3) u) R.outside
  rw [Manifold.Orientation.preserves_iff_forall_preservesAt] at hv
  have hd : ∀ z : R.outside, MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : R.outside → Space) z :=
    fun z => contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  refine ⟨f, hfp, ?_, hfs.mdifferentiableAt (by simp), ?_⟩
  · filter_upwards [hf, continuous_subtype_val.continuousAt.eventually hr] with z h1 h2
    refine (toFront_eq_toFront_iff.2 ?_).symm
    rwa [h1]
  · refine Manifold.Orientation.PreservesAt.of_comp_left (hv (f p)) ?_ (hd _)
      (hfs.mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (f := g ∘ Subtype.val) (hf.mono fun z hz => hz.symm)
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos u hdet) (hv p)
      (hg.differentiableAt (by simp)).mdifferentiableAt (hd p)

end FurtherNotions.RelativeHandlebody.Region

end
