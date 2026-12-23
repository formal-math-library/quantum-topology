import Canon.Lemmas.Links2.Analysis.MorsePalais
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# The critical points of a family of functions

A smooth family of functions depending on a real parameter, one of which has a non-degenerate
critical point, has a smooth curve of critical points. -/

open Filter Set Topology
open scoped ContDiff

namespace Published2.Morse

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The differential of a member of a family. -/
theorem fderiv_member {F : ℝ × W → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × W) :
    fderiv ℝ (fun w => F (p.1, w)) p.2 =
      (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ W) := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) :=
    (hF.differentiable (by simp) p).hasFDerivAt
  exact (h1.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

variable [FiniteDimensional ℝ W]

/-- **The curve of critical points.**  The function `F (0, ·)` of a smooth family has a
non-degenerate critical point at the origin, and the second differential of `F` is at the origin `0`
on the direction of the parameter and those of the space.  Then there is a smooth curve `c` of
critical points of the functions `F (t, ·)`, with `c 0 = 0` and `c' 0 = 0`. -/
theorem exists_critical_curve {F : ℝ × W → ℝ} (hF : ContDiff ℝ ∞ F)
    (h0 : fderiv ℝ F 0 = 0) (h1 : ∀ w, fderiv ℝ (fderiv ℝ F) 0 (1, 0) (0, w) = 0)
    {Q : W ≃L[ℝ] (W →L[ℝ] ℝ)} (hQ : ∀ u w, Q u w = fderiv ℝ (fderiv ℝ F) 0 (0, u) (0, w)) :
    ∃ c : ℝ → W, ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ deriv c 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, fderiv ℝ (fun w => F (t, w)) (c t) = 0 := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set Φ : ℝ × W → ℝ × (W →L[ℝ] ℝ) := fun p =>
    (p.1, (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ W)) with hΦ
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (hF'.clm_comp contDiff_const)
  have hd : HasFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Q : ℝ × W →L[ℝ] ℝ × (W →L[ℝ] ℝ)) 0 := by
    have h2 := (hF'.differentiable (by simp) 0).hasFDerivAt
    refine (hasFDerivAt_fst.prodMk (h2.clm_comp (hasFDerivAt_const _ _))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => Prod.ext (by simp) (ContinuousLinearMap.ext fun w => ?_)
    have h3 : p = p.1 • ((1, 0) : ℝ × W) + (0, p.2) := by simp
    have h4 : fderiv ℝ (fderiv ℝ F) 0 p (0, w) = Q p.2 w := by
      rw [h3, map_add, map_smul]
      simp [h1, hQ]
    simpa using h4
  obtain ⟨φ, h0φ, -, hφ, hφs, hφt⟩ := MorseLemma.exists_openPartialHomeomorph isOpen_univ
    (mem_univ (0 : ℝ × W)) hΦs.contDiffOn hd
  have h3 : φ 0 = 0 := by
    rw [hφ, hΦ]
    simp [h0]
  have h4 : (0 : ℝ × (W →L[ℝ] ℝ)) ∈ φ.target := h3 ▸ φ.map_source h0φ
  have h5 : φ.symm 0 = 0 := by rw [← h3, φ.left_inv h0φ]
  -- the curve near the parameter `0`
  have h6 : Continuous fun t : ℝ => ((t, 0) : ℝ × (W →L[ℝ] ℝ)) := by fun_prop
  obtain ⟨c, hc, hcφ⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (p := (0 : ℝ))
    (g := fun t => (φ.symm (t, 0)).2) (by
      filter_upwards [h6.continuousAt.eventually (φ.open_target.mem_nhds h4)] with t ht
      exact ((hφt.contDiffAt (φ.open_target.mem_nhds ht)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).snd)
  refine ⟨c, hc, hcφ.self_of_nhds.trans (congrArg Prod.snd h5), ?_, ?_⟩
  · have h7 : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Q :
        ℝ × W →L[ℝ] ℝ × (W →L[ℝ] ℝ)) (φ.symm 0) := by
      rw [h5]
      exact hd.congr_of_eventuallyEq (Eventually.of_forall hφ)
    have h8 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × (W →L[ℝ] ℝ))) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
    rw [hcφ.deriv_eq]
    have h9 := (φ.hasFDerivAt_symm h4 h7).comp_hasDerivAt (0 : ℝ) h8
    exact ((ContinuousLinearMap.snd ℝ ℝ W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h9).deriv.trans
      (by simp)
  · filter_upwards [hcφ, h6.continuousAt.eventually (φ.open_target.mem_nhds h4)] with t h7 h8
    have h9 := φ.right_inv h8
    rw [hφ, hΦ, Prod.mk.injEq] at h9
    obtain ⟨h9, h10⟩ := h9
    have h11 : φ.symm (t, 0) = (t, c t) := Prod.ext h9 h7.symm
    rw [h11] at h10
    exact (fderiv_member hF (t, c t)).trans h10

end Published2.Morse
