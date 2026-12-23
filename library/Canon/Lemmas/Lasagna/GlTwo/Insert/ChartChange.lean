/-
Changes of the ball given in the coordinates of a chart.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainFrame

/-!
# Changes of the ball given in a chart

A diffeomorphism of `ℝ⁴` that moves only points inside the unit ball, read in a chart around a
small ball, is a change of the ball.  A chart that agrees with a parametrised ball on the closed
ball differs from it near the closed ball by a change.

## Main results

* `Lasagna.GlTwo.exists_implantChange`
* `Lasagna.GlTwo.exists_ballTransition`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A diffeomorphism of `ℝ⁴` that is the identity near some point has positive Jacobians. -/
theorem det_pos_of_eventuallyEq_id {f g : E4 → E4} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x, g (f x) = x) {x₀ : E4} (h0 : f =ᶠ[𝓝 x₀] id) (x : E4) :
    0 < (fderiv ℝ f x).det := by
  have hne : ∀ z, (fderiv ℝ f z).det ≠ 0 := fun z h => by
    have h1 := fderiv_comp z (hg.differentiable (by simp) (f z)) (hf.differentiable (by simp) z)
    rw [show g ∘ f = id from funext hl, fderiv_id] at h1
    have h2 := congrArg (fun L : E4 →L[ℝ] E4 => LinearMap.det L.toLinearMap) h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
    rw [show LinearMap.det (fderiv ℝ f z).toLinearMap = (fderiv ℝ f z).det from rfl, h,
      mul_zero] at h2
    simp at h2
  have h1 : (fderiv ℝ f x₀).det = 1 := by
    rw [h0.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ x₀)
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))).continuousOn
    (show (0 : ℝ) ∈ Icc ((fderiv ℝ f x).det) ((fderiv ℝ f x₀).det) from
      ⟨not_lt.1 hle, by rw [h1]; exact zero_le_one⟩)
  exact hne z hz

variable (e : OpenPartialHomeomorph E4 E4)

/-- The map that is `J` in the coordinates of `e` and the identity off their range. -/
private def chartImplant (J : E4 → E4) (x : E4) : E4 :=
  open Classical in if x ∈ e.target then e (J (e.symm x)) else x

variable {e} {J Ji : E4 → E4} {q : ℝ}

/-- An injective map that fixes the points of norm at least `q` keeps the smaller ones smaller. -/
theorem norm_apply_lt_of_fix (hinj : Injective J) (hfix : ∀ y, q ≤ ‖y‖ → J y = y) {y : E4}
    (hy : ‖y‖ < q) : ‖J y‖ < q := by
  by_contra h
  have h' : J y = y := hinj (hfix _ (not_lt.1 h))
  exact h (h'.symm ▸ hy)

/-- A diffeomorphism of `ℝ⁴` that moves only points of the open unit ball, implanted in a chart
of a small ball, is a change of the ball. -/
theorem exists_implantChange (e : OpenPartialHomeomorph E4 E4) (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) (hsub : closedBall 0 1 ⊆ e.source)
    (himg : e '' closedBall 0 1 ⊆ ball 0 1) {J Ji : E4 → E4} (hJ : ContDiff ℝ ∞ J)
    (hJi : ContDiff ℝ ∞ Ji) (hl : ∀ y, Ji (J y) = y) (hr : ∀ y, J (Ji y) = y)
    {q : ℝ} (hq : q < 1) (hfix : ∀ y, q ≤ ‖y‖ → J y = y) :
    ∃ M : BallChange ℝ, (∀ s, ∀ y ∈ e.source, M.coord (s, e y) = e (J y)) ∧
      ∀ s x, x ∉ e '' closedBall 0 q → M.coord (s, x) = x := by
  have hfix' : ∀ y, q ≤ ‖y‖ → Ji y = y := fun y hy =>
    (congrArg Ji (hfix y hy)).symm.trans (hl y)
  set K := e '' closedBall 0 q
  have hqs : closedBall 0 q ⊆ closedBall (0 : E4) 1 := closedBall_subset_closedBall hq.le
  have hKb : K ⊆ ball 0 1 := (image_mono hqs).trans himg
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn.mono (hqs.trans hsub))).isClosed
  have hout : ∀ G : E4 → E4, (∀ y, q ≤ ‖y‖ → G y = y) →
      ∀ x, x ∉ K → chartImplant e G x = x := by
    intro G hG x hx
    by_cases ht : x ∈ e.target
    · rw [chartImplant, if_pos ht, hG _ (le_of_not_ge fun h => hx ⟨_,
        mem_closedBall_zero_iff.2 h,
        e.right_inv ht⟩), e.right_inv ht]
    · rw [chartImplant, if_neg ht]
  have hmaps : ∀ G : E4 → E4, Injective G → (∀ y, q ≤ ‖y‖ → G y = y) →
      ∀ y ∈ e.source, G y ∈ e.source := by
    intro G hi hG y hy
    rcases le_or_gt q ‖y‖ with h | h
    · rwa [hG y h]
    · exact hsub (mem_closedBall_zero_iff.2 ((norm_apply_lt_of_fix hi hG h).le.trans hq.le))
  have hsm : ∀ G : E4 → E4, ContDiff ℝ ∞ G → Injective G → (∀ y, q ≤ ‖y‖ → G y = y) →
      ContDiff ℝ ∞ (chartImplant e G) := by
    intro G hG hi hGf
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases ht : x ∈ e.target
    · have hmem := e.open_target.mem_nhds ht
      exact ((he.comp (hG.comp_contDiffOn he') fun z hz => hmaps G hi hGf _
        (e.map_target hz)).contDiffAt hmem).congr_of_eventuallyEq
        (eventually_of_mem hmem fun z hz => if_pos hz)
    · have hx : x ∉ K := fun ⟨y, hy, h⟩ => ht (h ▸ e.map_source (hsub (hqs hy)))
      exact contDiffAt_id.congr_of_eventuallyEq
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx) (hout G hGf))
  have hinv : ∀ G G' : E4 → E4, Injective G → (∀ y, q ≤ ‖y‖ → G y = y) →
      (∀ y, G' (G y) = y) → ∀ x, chartImplant e G' (chartImplant e G x) = x := by
    intro G G' hi hG h x
    by_cases ht : x ∈ e.target
    · have hs := hmaps G hi hG _ (e.map_target ht)
      rw [show chartImplant e G x = e (G (e.symm x)) from if_pos ht,
        show chartImplant e G' (e (G (e.symm x))) = e (G' (e.symm (e (G (e.symm x))))) from
          if_pos (e.map_source hs), e.left_inv hs, h, e.right_inv ht]
    · rw [show chartImplant e G x = x from if_neg ht]
      exact if_neg ht
  have hnorm : ∀ G : E4 → E4, Injective G → (∀ y, q ≤ ‖y‖ → G y = y) →
      ∀ x : E4, ‖x‖ ≤ 1 → ‖chartImplant e G x‖ ≤ 1 := by
    intro G hi hG x hx
    by_cases hK : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hK
      rw [chartImplant, if_pos (e.map_source (hsub (hqs hy))), e.left_inv (hsub (hqs hy))]
      refine (mem_ball_zero_iff.1 (hKb (mem_image_of_mem e (mem_closedBall_zero_iff.2 ?_)))).le
      rcases (mem_closedBall_zero_iff.1 hy).eq_or_lt with h | h
      · rw [hG y h.ge]
        exact h.le
      · exact (norm_apply_lt_of_fix hi hG h).le
    · rwa [hout G hG x hK]
  have hiJ : Injective J := LeftInverse.injective hl
  have hiJi : Injective Ji := LeftInverse.injective hr
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E4 zero_le_one
  refine ⟨BallChange.ofMaps (fun x : ℝ × E4 => chartImplant e J x.2)
    (fun x => chartImplant e Ji x.2)
    isOpen_univ isOpen_univ ((hsm J hJ hiJ hfix).comp contDiff_snd).contDiffOn
    ((hsm Ji hJi hiJi hfix').comp contDiff_snd).contDiffOn
    (fun x _ => ⟨mem_univ _, hinv J Ji hiJ hfix hl x.2⟩)
    (fun x _ => ⟨mem_univ _, hinv Ji J hiJi hfix' hr x.2⟩)
    (fun _ y hy => ⟨mem_univ _, hnorm J hiJ hfix y hy⟩)
    (fun _ y hy => ⟨mem_univ _, hnorm Ji hiJi hfix' y hy⟩) (fun _ => ?_), fun _ y hy => ?_,
    fun _ x hx => hout J hfix x hx⟩
  · refine det_pos_of_eventuallyEq_id (hsm J hJ hiJ hfix) (hsm Ji hJi hiJi hfix')
      (hinv J Ji hiJ hfix hl) (x₀ := x₀)
      (eventually_of_mem (hKc.isOpen_compl.mem_nhds fun h => ?_) (hout J hfix)) 0
    exact (mem_ball_zero_iff.1 (hKb h)).ne hx₀
  · show chartImplant e J (e y) = e (J y)
    rw [chartImplant, if_pos (e.map_source hy), e.left_inv hy]

/-- A chart that agrees on the closed ball with a parametrised ball gives a change that turns
the one into the other near the closed ball. -/
theorem exists_ballTransition (b : Ball (Manifold.Orientation.euclidean 4))
    (e : OpenPartialHomeomorph E4 E4) (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) (hsub : closedBall 0 1 ⊆ e.source)
    (heq : EqOn e b.toFun (closedBall 0 1)) :
    ∃ c : BallChange ℝ, ∀ s, (∀ y, ‖y‖ ≤ 1 → c.coord (s, y) = y) ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), b.toFun (c.coord (s, y)) = e y := by
  obtain ⟨hb, hbsub, hbd, hbd', -⟩ := ballChart_spec b
  set a := ballChart b
  have hea : ∀ y : E4, ‖y‖ ≤ 1 → e y = a y := fun y hy => by
    rw [hb]
    exact heq (mem_closedBall_zero_iff.2 hy)
  have hid : ∀ y : E4, ‖y‖ ≤ 1 → a.symm (e y) = y := fun y hy => by
    rw [hea y hy]
    exact a.left_inv (hbsub (mem_closedBall_zero_iff.2 hy))
  have hid' : ∀ y : E4, ‖y‖ ≤ 1 → e.symm (a y) = y := fun y hy => by
    rw [← hea y hy]
    exact e.left_inv (hsub (mem_closedBall_zero_iff.2 hy))
  have hmem : ∀ y : E4, ‖y‖ ≤ 1 → y ∈ (e.trans a.symm).source := fun y hy =>
    ⟨hsub (mem_closedBall_zero_iff.2 hy), by
      show e y ∈ a.target
      rw [hea y hy]
      exact a.map_source (hbsub (mem_closedBall_zero_iff.2 hy))⟩
  have hmem' : ∀ y : E4, ‖y‖ ≤ 1 → y ∈ (e.trans a.symm).target := fun y hy =>
    hid y hy ▸ (e.trans a.symm).map_source (hmem y hy)
  refine ⟨BallChange.ofMaps (fun x : ℝ × E4 => a.symm (e x.2)) (fun x => e.symm (a x.2))
    (U := Prod.snd ⁻¹' (e.trans a.symm).source) (V := Prod.snd ⁻¹' (e.trans a.symm).target)
    ((e.trans a.symm).open_source.preimage continuous_snd)
    ((e.trans a.symm).open_target.preimage continuous_snd)
    ((hbd'.comp (he.mono inter_subset_left) fun x hx => hx.2).comp contDiffOn_snd fun x hx => hx)
    ((he'.comp (hbd.mono inter_subset_left) fun x hx => hx.2).comp contDiffOn_snd fun x hx => hx)
    (fun x hx => ⟨(e.trans a.symm).map_source hx, (e.trans a.symm).left_inv hx⟩)
    (fun x hx => ⟨(e.trans a.symm).map_target hx, (e.trans a.symm).right_inv hx⟩)
    (fun _ y hy => ⟨hmem y hy, (congrArg norm (hid y hy)).trans_le hy⟩)
    (fun _ y hy => ⟨hmem' y hy, (congrArg norm (hid' y hy)).trans_le hy⟩) (fun _ => ?_),
    fun _ => ⟨hid, ?_⟩⟩
  · have h : (fun y => a.symm (e y)) =ᶠ[𝓝 0] id :=
      eventually_of_mem (closedBall_mem_nhds (0 : E4) one_pos) fun y hy =>
        hid y (mem_closedBall_zero_iff.1 hy)
    rw [h.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  · refine eventually_of_mem ((e.trans a.symm).open_source.mem_nhdsSet.2 fun y hy =>
      hmem y (mem_closedBall_zero_iff.1 hy)) fun y hy => ?_
    show b.toFun (a.symm (e y)) = e y
    rw [← hb]
    exact a.right_inv hy.2

end Lasagna.GlTwo

end
