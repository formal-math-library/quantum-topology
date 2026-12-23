/-
Diffeomorphisms of the punctured plane with a given germ at the puncture.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc

/-!
# Germs at a puncture

An orientation preserving smooth embedding `g` of a punctured neighbourhood of `0` in the plane
which tends to `0` at `0` agrees near `0` with a homeomorphism of the plane that fixes `0`, is a
diffeomorphism off `0` and is the identity outside a compact set.  The image of a small circle is
a smooth loop, so `g` agrees near it with a diffeomorphism of the plane, and by the disc theorem
this may be taken with compact support.

## Main result

* `FloerAnalysis.exists_homeomorph_puncturedGerm`.
-/

open Set Filter Function Metric Complex
open scoped Topology ContDiff Manifold Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis

/-- The parametrised unit circle is a loop with nowhere vanishing velocity. -/
theorem isLoop_circleMap : Canon.PlaneCurves.IsLoop fun t : ℝ => circleMap 0 1 (2 * π * t) where
  contDiff := (contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)
  periodic t := by
    show circleMap 0 1 (2 * π * (t + 1)) = _
    rw [mul_add, mul_one, periodic_circleMap 0 1]
  inj s t h := by
    obtain ⟨m, hm⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).1 h
    refine ⟨-m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    have hπ := Real.pi_pos
    push_cast
    nlinarith
  deriv_ne t := by
    have h := (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
    intro h0
    have h1 := h.deriv.symm.trans h0
    simp [Real.pi_ne_zero, circleMap_eq_center_iff] at h1

/-- A smooth map of the plane with invertible differentials which is injective and the identity
outside a compact set is a homeomorphism of the plane. -/
theorem exists_homeomorph_of_injective {F : ℂ → ℂ} (hc : Continuous F) (hb : Bijective F) :
    ∃ H : ℂ ≃ₜ ℂ, ⇑H = F := by
  have ho : IsOpenMap F := fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hc.continuousOn hb.1.injOn
  exact ⟨(Equiv.ofBijective F hb).toHomeomorphOfContinuousOpen hc ho, rfl⟩

/-- The inverse of a homeomorphism of the plane is smooth where the homeomorphism has an
invertible differential. -/
theorem contDiffAt_symm_of_det {H : ℂ ≃ₜ ℂ} {x : ℂ} (hs : ContDiffAt ℝ ∞ H x)
    (hdet : (fderiv ℝ H x).det ≠ 0) : ContDiffAt ℝ ∞ H.symm (H x) := by
  refine H.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _)
    (f₀' := (fderiv ℝ H x).toContinuousLinearEquivOfDetNeZero hdet) ?_ ?_
  · simpa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (hs.differentiableAt (by simp)).hasFDerivAt
  · simpa using hs

/-- The disc theorem with the ball carried along: an embedding of the plane with positive Jacobian
agrees near the closed unit ball with a homeomorphism of the plane that is smooth with positive
Jacobian and is the identity outside a compact set. -/
theorem exists_compactlySupported_eqOn_ball {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hinj : Injective ψ) (hdet : ∀ x, 0 < (fderiv ℝ ψ x).det) :
    ∃ Y : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ Y ∧ (∀ x, 0 < (fderiv ℝ Y x).det) ∧
      (∀ᶠ x in 𝓝ˢ (closedBall (0 : ℂ) 1), Y x = ψ x) ∧
      ∃ C, IsCompact C ∧ ∀ x ∉ C, Y x = x := by
  obtain ⟨Θ, hΘ, hΘe⟩ := Manifold.exists_supportedFamily_eqOn_ball (W := univ) isOpen_univ
    (subset_univ _) hψ.contDiffOn hinj.injOn
    (fun x _ => ((fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero (hdet x).ne').bijective)
    (hdet 0)
  obtain ⟨Y, hY⟩ := exists_homeomorph_of_injective (hΘ.contDiff 1).continuous (hΘ.bijective 1)
  obtain ⟨C, hC, -, hCid⟩ := hΘ.2.2.2
  refine ⟨Y, hY ▸ hΘ.contDiff 1, fun x => ?_, ?_, C, hC, fun x hx => ?_⟩
  · rw [hY]
    exact hΘ.det_fderiv_pos 1 x
  · rw [hY]
    exact hΘe
  · rw [hY]
    exact hCid 1 x hx

/-- An orientation preserving embedding of a punctured neighbourhood of the closed unit disc,
tending to the centre there, agrees on the disc with a homeomorphism of the plane fixing the
centre which is the identity outside a compact set and a diffeomorphism off the centre. -/
theorem exists_homeomorph_eqOn_puncturedBall {h : ℂ → ℂ}
    (hh : ContDiffOn ℝ ∞ h (ball 0 2 \ {0})) (hinj : InjOn h (ball 0 2 \ {0}))
    (hdet : ∀ z ∈ ball (0 : ℂ) 2 \ {0}, 0 < (fderiv ℝ h z).det)
    (hne : ∀ z ∈ ball (0 : ℂ) 2 \ {0}, h z ≠ 0) (hlim : Tendsto h (𝓝[≠] 0) (𝓝 0)) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → G z = h z) ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ G z ∧ 0 < (fderiv ℝ G z).det) ∧
      ∃ C, IsCompact C ∧ ∀ z ∉ C, G z = z := by
  classical
  set V : Set ℂ := ball 0 2 \ {0} with hVdef
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨b, hb⟩ : ∃ b : ℂ → ℂ, b = update h 0 0 := ⟨_, rfl⟩
  have hb0 : b 0 = 0 := by simp [hb]
  have hbh : ∀ z, z ≠ 0 → b z = h z := fun z hz => by simp [hb, hz]
  have hbe : ∀ z, z ≠ 0 → b =ᶠ[𝓝 z] h := fun z hz =>
    eventually_of_mem (isOpen_compl_singleton.mem_nhds hz) fun w hw => hbh w hw
  have hbinj : InjOn b (ball 0 2) := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · rw [hx0, hy0]
    · subst hx0
      rw [hb0, hbh y hy0] at hxy
      exact absurd hxy.symm (hne y ⟨hy, hy0⟩)
    · subst hy0
      rw [hb0, hbh x hx0] at hxy
      exact absurd hxy (hne x ⟨hx, hx0⟩)
    · rw [hbh x hx0, hbh y hy0] at hxy
      exact hinj ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy
  have hbc : ∀ z ∈ ball (0 : ℂ) 2, ContinuousAt b z := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0
      rw [hb]
      exact continuousAt_update_same.2 hlim
    · exact ((hh.contDiffAt (hV.mem_nhds ⟨hz, h0⟩)).continuousAt).congr (hbe z h0).symm
  have h12 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hinside : Jordan.inside (b '' sphere 0 1) = b '' ball 0 1 :=
    Jordan.inside_image_sphere (fun z hz => (hbc z (h12 hz)).continuousWithinAt)
      (hbinj.mono h12)
  have hs0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h0 => by simp [h0] at hz
  have hsV : sphere (0 : ℂ) 1 ⊆ V := fun z hz => ⟨h12 (sphere_subset_closedBall hz), hs0 z hz⟩
  have himg : h '' sphere 0 1 = b '' sphere 0 1 :=
    image_congr fun z hz => (hbh z (hs0 z hz)).symm
  -- a diffeomorphism of the plane that agrees with the map near the circle
  obtain ⟨Q, hQdet, hQh, hQin⟩ := Standardisation.exists_diffeomorph_near_loop isLoop_circleMap hV
    (by rw [Standardisation.range_circleMap_two_pi]; exact hsV) hh
    (by rw [Standardisation.range_circleMap_two_pi]; exact hinj.mono hsV)
    (by rw [Standardisation.range_circleMap_two_pi]; exact fun z hz => hdet z (hsV hz))
    (by
      rw [Standardisation.range_circleMap_two_pi, himg, hinside]
      rintro z ⟨hzV, hzo⟩ ⟨w, hw, hwz⟩
      rw [← hbh z hzV.2] at hwz
      have hwz' := hbinj (h12 (ball_subset_closedBall hw)) hzV.1 hwz
      subst hwz'
      refine Set.disjoint_left.1 (Jordan.disjoint_inside_outside _) ?_ hzo
      rw [Jordan.inside_sphere one_pos]
      exact hw)
  rw [Standardisation.range_circleMap_two_pi, Jordan.inside_sphere one_pos, himg, hinside] at hQin
  rw [Standardisation.range_circleMap_two_pi] at hQh
  obtain ⟨Y, hYs, hYdet, hYQ, C, hC, hCid⟩ := exists_compactlySupported_eqOn_ball
    (show ContDiff ℝ ∞ Q from Q.contDiff) Q.injective hQdet
  have hYball : ∀ x ∈ closedBall (0 : ℂ) 1, Y x = Q x := fun x hx =>
    ((eventually_nhdsSet_iff_forall.1 hYQ) x hx).self_of_nhds
  have hYimg : Y '' ball 0 1 = b '' ball 0 1 :=
    (image_congr fun x hx => hYball x (ball_subset_closedBall hx)).trans hQin
  -- inside the circle the map, outside the compactly supported diffeomorphism
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun z => if ‖z‖ < 1 then b z else Y z := ⟨_, rfl⟩
  have hFin : ∀ z, ‖z‖ < 1 → F =ᶠ[𝓝 z] b := fun z hz =>
    eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz) fun w hw => by
      rw [hFdef]; exact if_pos hw
  have hFout : ∀ z, 1 ≤ ‖z‖ → F =ᶠ[𝓝 z] Y := by
    intro z hz
    rcases hz.lt_or_eq with hlt | heq
    · exact eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)
        fun w hw => by rw [hFdef]; exact if_neg (not_lt.2 (le_of_lt hw))
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 heq.symm
      filter_upwards [hQh z hzs, hbe z (hs0 z hzs),
        (eventually_nhdsSet_iff_forall.1 hYQ) z (sphere_subset_closedBall hzs)] with w h1 h2 h3
      simp only [hFdef]
      split_ifs
      · rw [h2, h3, h1]
      · rfl
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => by
    rcases lt_or_ge ‖z‖ 1 with hz | hz
    · exact (hbc z (mem_ball_zero_iff.2 (hz.trans one_lt_two))).congr (hFin z hz).symm
    · exact Y.continuous.continuousAt.congr (hFout z hz).symm
  have hFinj : Injective F := by
    intro x y hxy
    have key : ∀ u v, ‖u‖ < 1 → ¬‖v‖ < 1 → b u ≠ Y v := by
      intro u v hu hv he
      obtain ⟨w, hw, hwv⟩ : b u ∈ Y '' ball 0 1 :=
        hYimg ▸ mem_image_of_mem b (mem_ball_zero_iff.2 hu)
      rw [he] at hwv
      exact hv (Y.injective hwv ▸ mem_ball_zero_iff.1 hw)
    simp only [hFdef] at hxy
    split_ifs at hxy with hx hy hy
    · exact hbinj (mem_ball_zero_iff.2 (hx.trans one_lt_two))
        (mem_ball_zero_iff.2 (hy.trans one_lt_two)) hxy
    · exact absurd hxy (key x y hx hy)
    · exact absurd hxy.symm (key y x hy hx)
    · exact Y.injective hxy
  have hFsurj : Surjective F := by
    intro y
    by_cases hy : y ∈ Y '' ball 0 1
    · obtain ⟨w, hw, hwy⟩ := hYimg ▸ hy
      exact ⟨w, by rw [hFdef]; simp only; rw [if_pos (mem_ball_zero_iff.1 hw), hwy]⟩
    · refine ⟨Y.symm y, ?_⟩
      have hn : ¬‖Y.symm y‖ < 1 := fun hlt =>
        hy ⟨Y.symm y, mem_ball_zero_iff.2 hlt, Y.apply_symm_apply y⟩
      rw [hFdef]
      simp only [if_neg hn, Y.apply_symm_apply]
  obtain ⟨G, hG⟩ := exists_homeomorph_of_injective hFc ⟨hFinj, hFsurj⟩
  refine ⟨G, ?_, ?_, ?_, C ∪ closedBall 0 1, hC.union (isCompact_closedBall _ _), ?_⟩
  · rw [hG, hFdef]
    simp [hb0]
  · intro z hz hz0
    rw [hG, (hFin z (mem_ball_zero_iff.1 hz)).eq_of_nhds, hbh z hz0]
  · intro z hz
    rw [hG]
    rcases lt_or_ge ‖z‖ 1 with hn | hn
    · have hzV : z ∈ V := ⟨mem_ball_zero_iff.2 (hn.trans one_lt_two), hz⟩
      have he : F =ᶠ[𝓝 z] h := (hFin z hn).trans (hbe z hz)
      refine ⟨(hh.contDiffAt (hV.mem_nhds hzV)).congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq]
      exact hdet z hzV
    · refine ⟨hYs.contDiffAt.congr_of_eventuallyEq (hFout z hn), ?_⟩
      rw [(hFout z hn).fderiv_eq]
      exact hYdet z
  · intro z hz
    simp only [mem_union, not_or] at hz
    have hn : ¬‖z‖ < 1 := fun hlt => hz.2 (mem_closedBall_zero_iff.2 hlt.le)
    rw [hG, hFdef]
    simp only [if_neg hn]
    exact hCid z hz.1

/-- **Germs at a puncture.**  An orientation preserving smooth embedding of a punctured
neighbourhood of `0` of the plane which tends to `0` at `0` and misses it agrees near `0` with a
homeomorphism of the plane that fixes `0`, is the identity outside a compact set, and is off `0`
a diffeomorphism with positive Jacobian. -/
theorem exists_homeomorph_puncturedGerm {W : Set ℂ} (hW : W ∈ 𝓝 (0 : ℂ)) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (W \ {0})) (hinj : InjOn g (W \ {0}))
    (hdet : ∀ z ∈ interior W, z ≠ 0 → 0 < (fderiv ℝ g z).det)
    (hne : ∀ z ∈ W, z ≠ 0 → g z ≠ 0) (hlim : Tendsto g (𝓝[≠] 0) (𝓝 0)) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = 0 ∧ G =ᶠ[𝓝[≠] 0] g ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ G z ∧ 0 < (fderiv ℝ G z).det) ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ G.symm z) ∧
      ∃ C, IsCompact C ∧ ∀ z ∉ C, G z = z := by
  obtain ⟨r, hr, hrW⟩ : ∃ r > 0, ball (0 : ℂ) (2 * r) ⊆ interior W := by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 isOpen_interior 0 (mem_interior_iff_mem_nhds.2 hW)
    exact ⟨ε / 2, by positivity, by rwa [mul_div_cancel₀ ε two_ne_zero]⟩
  set L : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ with hL
  have hLpos : 0 < L.det := by
    rw [hL, Canon.det_smul_id]
    positivity
  have hmem : ∀ {x : ℂ}, x ∈ ball (0 : ℂ) 2 \ {0} → L x ∈ interior W ∧ L x ≠ 0 := by
    intro x hx
    have h1 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx.1
    refine ⟨hrW (mem_ball_zero_iff.2 ?_), smul_ne_zero hr.ne' hx.2⟩
    show ‖r • x‖ < 2 * r
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hmem' : MapsTo L (ball (0 : ℂ) 2 \ {0}) (W \ {0}) := fun x hx =>
    ⟨interior_subset (hmem hx).1, (hmem hx).2⟩
  have hinjL : Injective L := fun x y h => smul_right_injective ℂ hr.ne' h
  obtain ⟨G₁, hG₁0, hG₁h, hG₁d, C₁, hC₁, hC₁id⟩ := exists_homeomorph_eqOn_puncturedBall
    (h := g ∘ L) (hg.comp L.contDiff.contDiffOn hmem')
    (hinj.comp hinjL.injOn hmem')
    (fun x hx => by
      have hd : DifferentiableAt ℝ g (L x) :=
        ((hg.mono fun y hy => ⟨interior_subset hy.1, hy.2⟩).contDiffAt
          ((isOpen_interior.sdiff isClosed_singleton).mem_nhds (hmem hx))).differentiableAt
            (by simp)
      rw [fderiv_comp x hd L.differentiableAt, L.fderiv, Canon.det_clm_comp]
      exact mul_pos (hdet _ (hmem hx).1 (hmem hx).2) hLpos)
    (fun x hx => hne _ (interior_subset (hmem hx).1) (hmem hx).2)
    (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨(L.continuous.tendsto' 0 0 (map_zero L)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx => smul_ne_zero hr.ne' hx⟩))
  obtain ⟨Y, hYs, hYdet, hYL, C₂, hC₂, hC₂id⟩ := exists_compactlySupported_eqOn_ball
    L.contDiff hinjL (fun x => by rw [L.fderiv]; exact hLpos)
  have hY0 : Y 0 = 0 := by
    rw [((eventually_nhdsSet_iff_forall.1 hYL) 0 (mem_closedBall_self zero_le_one)).self_of_nhds,
      map_zero]
  have hY0' : Y.symm 0 = 0 := Y.symm_apply_eq.2 hY0.symm
  have hYsymm : ∀ z, ContDiffAt ℝ ∞ Y.symm z := fun z => by
    have := contDiffAt_symm_of_det (H := Y) (x := Y.symm z) hYs.contDiffAt (hYdet _).ne'
    rwa [Y.apply_symm_apply] at this
  have hdetSymm : ∀ z, 0 < (fderiv ℝ Y.symm z).det := fun z => by
    have h1 : ((fderiv ℝ Y (Y.symm z)).comp (fderiv ℝ Y.symm z)).det = 1 := by
      rw [← fderiv_comp z ((hYs.differentiable (by simp)) _)
        ((hYsymm z).differentiableAt (by simp)), Y.self_comp_symm, fderiv_id]
      simp [ContinuousLinearMap.det]
    rw [Canon.det_clm_comp] at h1
    exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).1 (hYdet _)
  refine ⟨Y.symm.trans G₁, ?_, ?_, ?_, ?_, Y '' C₁ ∪ C₂,
    (hC₁.image Y.continuous).union hC₂, ?_⟩
  · simp [hY0', hG₁0]
  · have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y.symm z ∈ ball (0 : ℂ) 1 :=
      ((Y.symm.continuous.tendsto' 0 0 hY0').eventually
        (ball_mem_nhds 0 one_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, eventually_mem_nhdsWithin] with z hz hz0
    have hne' : Y.symm z ≠ 0 := fun e => hz0 (by rw [← Y.apply_symm_apply z, e, hY0]; rfl)
    show G₁ (Y.symm z) = g z
    rw [hG₁h _ hz hne']
    show g (L (Y.symm z)) = g z
    congr 1
    rw [← ((eventually_nhdsSet_iff_forall.1 hYL) _ (ball_subset_closedBall hz)).self_of_nhds,
      Y.apply_symm_apply]
  · intro z hz
    have hne' : Y.symm z ≠ 0 := fun e => hz (by rw [← Y.apply_symm_apply z, e, hY0])
    refine ⟨(hG₁d _ hne').1.comp z (hYsymm z), ?_⟩
    show 0 < (fderiv ℝ (G₁ ∘ Y.symm) z).det
    rw [fderiv_comp z ((hG₁d _ hne').1.differentiableAt (by simp))
      ((hYsymm z).differentiableAt (by simp)), Canon.det_clm_comp]
    exact mul_pos (hG₁d _ hne').2 (hdetSymm z)
  · intro z hz
    have hne' : G₁.symm z ≠ 0 := fun e => hz (by rw [← G₁.apply_symm_apply z, e, hG₁0])
    have h1 := contDiffAt_symm_of_det (H := G₁) (hG₁d _ hne').1 (hG₁d _ hne').2.ne'
    rw [G₁.apply_symm_apply] at h1
    exact hYs.contDiffAt.comp z h1
  · intro z hz
    simp only [mem_union, not_or] at hz
    show G₁ (Y.symm z) = z
    rw [hC₁id _ fun h => hz.1 ⟨_, h, Y.apply_symm_apply z⟩]
    exact (Y.symm_apply_eq).2 (hC₂id z hz.2).symm

end FurtherProofs.RationalSurgery.FloerAnalysis
