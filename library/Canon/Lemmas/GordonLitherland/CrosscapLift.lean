/-
The surface with a crosscap is a deformation of the old one with the core added.
-/
import Canon.Lemmas.GordonLitherland.CrosscapInsert
import Canon.Lemmas.GordonLitherland.CrosscapSheet
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.Potential
import Canon.Lemmas.Knot.GordonLitherland.InwardPush

/-!
# Increases on the surface with a crosscap

The old surface can be pushed within itself off the box, into the new one, and retracts onto its
part there.  So a circle-valued function on the new surface without increase round the pushed
loops and round the core has none round any loop; and round the kinked component it increases as
round the pushed one less twice the increase round the core.

## Main definitions

* `Knot.GordonLitherland.EdgeBox.push`, `Knot.GordonLitherland.EdgeBox.retract`,
  `Knot.GordonLitherland.EdgeBox.coreLoop`.

## Main results

* `Knot.GordonLitherland.EdgeBox.isSpanningSurface_surface`.
* `Knot.GordonLitherland.EdgeBox.liftIncrease_eq_zero`.
* `Knot.GordonLitherland.EdgeBox.liftIncrease_arcLink`.
-/

open Set Metric Filter AddCircle Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland

/-- Near each point a smooth surface with edge has lifts and smooth paths. -/
private theorem exists_lift_nhds {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {F H : Set E3} (hH : IsClosed H)
    (hHc : Convex ℝ H) (hFH : φ '' (φ.source ∩ F) = φ.target ∩ H) {p : ℝ} [Fact (0 < p)]
    {Φ : E3 → AddCircle p} (hΦ : ContinuousOn Φ F) {x : E3} (hx : x ∈ φ.source) (hxF : x ∈ F) :
    ∃ (U : Set E3) (θ : E3 → ℝ), U ∈ 𝓝[F] x ∧ x ∈ U ∧ ContinuousOn θ U ∧
      (∀ y ∈ U, (θ y : AddCircle p) = Φ y) ∧ U ⊆ F ∧
      ∀ y ∈ U, ∃ γ, IsSmoothPathIn U x y γ := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hx))
  set K := closedBall (φ x) r ∩ H with hK
  have hxK : φ x ∈ K := ⟨mem_closedBall_self hr.le, (hFH.subset ⟨x, ⟨hx, hxF⟩, rfl⟩).2⟩
  have hKF : φ.symm '' K ⊆ F := by
    rintro _ ⟨y, ⟨hy, hyH⟩, rfl⟩
    obtain ⟨z, ⟨hz, hzF⟩, rfl⟩ := hFH.superset ⟨hball hy, hyH⟩
    rwa [φ.left_inv hz]
  have hKc : Convex ℝ K := (convex_closedBall _ _).inter hHc
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have hKt : K ⊆ φ.target := fun y hy => hball hy.1
  have hKk : IsCompact K := (isCompact_closedBall _ _).inter_right hH
  have hb : ContinuousOn (φ.symm : E3 → E3) K := φ.continuousOn_symm.mono hKt
  have hinj : InjOn (φ.symm : E3 → E3) K := φ.symm.injOn.mono hKt
  have hΦK : ContinuousOn Φ ((φ.symm : E3 → E3) '' K) := hΦ.mono hKF
  obtain ⟨θ, hθ, hθΦ⟩ :=
    exists_continuousOn_lift_image (p := p) hKk hKc ⟨φ x, hxK⟩ hb hinj hΦK
  refine ⟨φ.symm '' K, θ, ?_, ⟨φ x, hxK, φ.left_inv hx⟩, hθ, hθΦ, hKF, ?_⟩
  · refine mem_nhdsWithin.2 ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, φ.isOpen_inter_preimage isOpen_ball,
      ⟨hx, mem_preimage.2 (mem_ball_self hr)⟩, ?_⟩
    rintro y ⟨⟨hy, hyb⟩, hyF⟩
    exact ⟨φ y, ⟨ball_subset_closedBall hyb, (hFH.subset ⟨y, ⟨hy, hyF⟩, rfl⟩).2⟩, φ.left_inv hy⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hγ := SmoothPath.isSmoothPathIn_segment (X := K) (hKc.segment_subset hxK hy)
    refine ⟨_, hsymm.comp_contDiff hγ.1 fun t => hKt (hγ.2.2.2 t), fun t ht => ?_, fun t ht => ?_,
      fun t => mem_image_of_mem _ (hγ.2.2.2 t)⟩
    · show φ.symm _ = x
      rw [hγ.2.1 t ht, φ.left_inv hx]
    · show φ.symm _ = φ.symm y
      rw [hγ.2.2.1 t ht]

/-- **A lift on a surface.**  A circle-valued function on a smooth surface with edge without
increase round smooth loops has a continuous lift. -/
theorem exists_continuousOn_lift_of_isSurfaceAt {F C : Set E3}
    (hint : ∀ q ∈ F \ C, IsSurfaceAt F q) (hedge : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q) {p : ℝ}
    [Fact (0 < p)] {Φ : E3 → AddCircle p} (hΦ : ContinuousOn Φ F)
    (hloop : ∀ x, IsLoopIn F x → liftIncrease (fun t => Φ (x t)) 0 (2 * Real.pi) = 0) :
    ∃ f : E3 → ℝ, ContinuousOn f F ∧ ∀ q ∈ F, (f q : AddCircle p) = Φ q := by
  refine exists_continuousOn_lift_of_smooth_loops hΦ (fun x hx => ?_)
    fun g h1 h2 h3 => hloop g ⟨h1, h2, h3⟩
  have hc : ∀ i : Fin 3, Continuous fun q : E3 => q i := fun i => PiLp.continuous_apply 2 _ i
  have h0 : Convex ℝ {y : E3 | y 0 = 0} :=
    convex_hyperplane (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap.isLinear 0
  by_cases hxC : x ∈ C
  · obtain ⟨φ, hφ, hxφ, hF, -⟩ := hedge x hxC
    exact exists_lift_nhds hφ ((isClosed_eq (hc 0) continuous_const).inter
      (isClosed_le continuous_const (hc 1))) (h0.inter (convex_halfSpace_ge
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap.isLinear 0)) hF hΦ hxφ hx
  · obtain ⟨φ, hφ, hxφ, hF⟩ := hint x ⟨hx, hxC⟩
    exact exists_lift_nhds hφ (isClosed_eq (hc 0) continuous_const) h0 hF hΦ hxφ hx

/-- The push in the model. -/
def pushModel (u : ℝ) (p : E3) : E3 :=
  vec (p 0) (p 1 + 10 * Real.smoothTransition u *
    Real.smoothTransition (((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18)) (p 2)

/-- The retraction in the model. -/
def retractModel (p : E3) : E3 := vec (p 0) (max (p 1) (4 - |p 2|)) (p 2)

/-- The push is smooth. -/
theorem contDiff_pushModel : ContDiff ℝ ∞ fun q : ℝ × E3 => pushModel q.1 q.2 := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  exact contDiff_vec (hc 0) ((hc 1).add ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp contDiff_fst)).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const _)))) (hc 2)

/-- The push at the start moves nothing. -/
theorem pushModel_zero (p : E3) : pushModel 0 p = p := by
  simp [pushModel, vec_eta]

/-- The push moves nothing outside the ball of radius nine and a half. -/
theorem pushModel_of_le (u : ℝ) {p : E3} (hp : 19 / 2 ≤ ‖p‖) : pushModel u p = p := by
  have h : ((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18 ≤ 0 := by
    have := pow_le_pow_left₀ (by norm_num) hp 2
    linarith
  rw [pushModel, Real.smoothTransition.zero_of_nonpos h, mul_zero, add_zero, vec_eta]

/-- The push keeps the ball of radius twenty. -/
theorem pushModel_mem_ball (u : ℝ) {p : E3} (hp : p ∈ ball (0 : E3) 20) :
    pushModel u p ∈ ball (0 : E3) 20 := by
  rcases le_or_gt (19 / 2) ‖p‖ with h | h
  · rwa [pushModel_of_le u h]
  · rw [mem_ball_zero_iff]
    set a := 10 * Real.smoothTransition u *
      Real.smoothTransition (((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18)
    have hu := Real.smoothTransition.nonneg u
    have hu' := Real.smoothTransition.le_one u
    have hb := Real.smoothTransition.nonneg (((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18)
    have hb' := Real.smoothTransition.le_one (((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18)
    have ha : 0 ≤ a ∧ a ≤ 10 := ⟨by positivity, by simp only [a]; nlinarith⟩
    have he : pushModel u p = p + vec 0 a 0 := by
      ext i
      fin_cases i <;> simp [pushModel, vec, a]
    have hv : ‖vec 0 a 0‖ = a := by
      have h2 : ‖vec 0 a 0‖ ^ 2 = a ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec_zero, vec_one, vec_two]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) ha.1).1 h2
    rw [he]
    have := norm_add_le p (vec 0 a 0)
    linarith [ha.2]

/-- The push keeps the half-plane. -/
theorem pushModel_mem_halfPlane (u : ℝ) {p : E3} (hp : p ∈ halfPlane) :
    pushModel u p ∈ halfPlane := by
  refine ⟨hp.1, ?_⟩
  simp only [pushModel, vec_one]
  have : 0 ≤ 10 * Real.smoothTransition u *
      Real.smoothTransition (((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg u))
      (Real.smoothTransition.nonneg _)
  linarith [hp.2]

/-- Pushed completely, the half-plane lies above the broken line and away from the core. -/
theorem pushModel_one {p : E3} (hp : p ∈ halfPlane) :
    pushModel 1 p ∈ farPart ∧ 5 < ‖pushModel 1 p‖ := by
  obtain ⟨h0, h1⟩ := pushModel_mem_halfPlane 1 hp
  set b := Real.smoothTransition (((19 / 2) ^ 2 - ‖p‖ ^ 2) / 18) with hb
  set q := pushModel 1 p with hq
  have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have e1 : q 1 = p 1 + 10 * b := by
    rw [hq, pushModel, vec_one, Real.smoothTransition.one, mul_one]
  have e2 : q 2 = p 2 := by rw [hq, pushModel, vec_two]
  have hn : ‖p‖ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hp.1]; ring
  have hnq : ‖q‖ ^ 2 = q 1 ^ 2 + q 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0]; ring
  rcases le_or_gt ‖p‖ (17 / 2) with h | h
  · have hb1 : b = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]; nlinarith [norm_nonneg p])
    rw [hb1] at e1
    have h8 : 8 ≤ q 1 := by linarith [hp.2]
    exact ⟨⟨h0, h1, by linarith [abs_nonneg (q 2)]⟩, by nlinarith [norm_nonneg q]⟩
  · have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
    have h2 : (17 / 2) ^ 2 < p 1 ^ 2 + p 2 ^ 2 := by rw [← hn]; nlinarith
    have hsum : 4 ≤ p 1 + |p 2| := by
      by_contra hlt
      push Not at hlt
      rw [← sq_abs (p 2)] at h2
      nlinarith [abs_nonneg (p 2), hp.2]
    refine ⟨⟨h0, h1, by rw [e1, e2]; linarith⟩, ?_⟩
    rw [← e2] at h2
    have h25 : (25 : ℝ) < q 1 ^ 2 + q 2 ^ 2 := by
      rcases lt_or_ge 5 (q 1) with h5 | h5
      · nlinarith [sq_nonneg (q 2)]
      · have hp5 : p 1 ≤ 5 := by linarith
        nlinarith [mul_nonneg (show 0 ≤ p 1 + 5 by linarith [hp.2]) (sub_nonneg.2 hp5),
          sq_nonneg (q 1)]
    by_contra hlt
    nlinarith [norm_nonneg q, not_lt.1 hlt]

/-- Above the broken line and far away the retraction moves nothing. -/
theorem retractModel_eq_self {p : E3} (h : 4 ≤ p 1 + |p 2|) : retractModel p = p := by
  rw [retractModel, max_eq_left (by linarith), vec_eta]

/-- The retraction ends above the broken line. -/
theorem retractModel_mem {p : E3} (hp : p ∈ halfPlane) : retractModel p ∈ farPart := by
  refine ⟨hp.1, ?_, ?_⟩ <;> simp only [retractModel, vec_one, vec_two]
  · exact le_max_of_le_left hp.2
  · linarith [le_max_right (p 1) (4 - |p 2|)]

/-- The retraction of the model is continuous. -/
theorem continuous_retractModel : Continuous retractModel := by
  have hc : ∀ i : Fin 3, Continuous fun q : E3 => q i := fun i => PiLp.continuous_apply 2 _ i
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hc 0
  · exact (hc 1).max (continuous_const.sub (hc 2).abs)
  · exact hc 2

/-- The surface below the broken line lies in the ball of radius eight. -/
theorem norm_lt_of_mem_nearPart {p : E3} (h : p ∈ nearPart) : ‖p‖ < 8 := by
  obtain ⟨h1, h0⟩ := bounds_of_mem_surface h.1
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨a1, a2⟩ := abs_le.1 h0
  have h2 := h.2
  rw [← sq_abs (p 2)] at hn
  nlinarith [abs_nonneg (p 2), norm_nonneg p]

/-- A half-plane point far from the origin lies above the broken line. -/
theorem le_add_abs_of_norm {p : E3} (hp : p ∈ halfPlane) (h : 8 ≤ ‖p‖) : 4 ≤ p 1 + |p 2| := by
  have hn : ‖p‖ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hp.1]; ring
  by_contra hlt
  push Not at hlt
  rw [← sq_abs (p 2)] at hn
  nlinarith [abs_nonneg (p 2), hp.2]

/-- A point with a scaled parameter: increases do not depend on the scale. -/
theorem liftIncrease_comp_mul {p : ℝ} [Fact (0 < p)] {Φ : ℝ → AddCircle p} {a b r : ℝ}
    (hr : 0 < r) (hab : a ≤ b) (hΦ : ContinuousOn Φ (Icc (r * a) (r * b))) :
    liftIncrease (fun s => Φ (r * s)) a b = liftIncrease Φ (r * a) (r * b) := by
  have hle : r * a ≤ r * b := mul_le_mul_of_nonneg_left hab hr.le
  rw [← uIcc_of_le hle] at hΦ
  obtain ⟨θ, hθ, h⟩ := exists_lift_uIcc hΦ
  have hm : MapsTo (fun s => r * s) (uIcc a b) (uIcc (r * a) (r * b)) := fun s hs => by
    rw [uIcc_of_le hab] at hs
    rw [uIcc_of_le hle]
    exact ⟨mul_le_mul_of_nonneg_left hs.1 hr.le, mul_le_mul_of_nonneg_left hs.2 hr.le⟩
  rw [liftIncrease_eq (c := 0) hθ fun t ht => by rw [h t ht, add_zero],
    liftIncrease_eq (c := 0) (θ := fun s => θ (r * s)) (hθ.comp (by fun_prop) hm)
      fun s hs => by rw [h _ (hm hs), add_zero]]

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}

namespace EdgeBox

variable (B : EdgeBox L F j)

open scoped Classical in
/-- The push of space that moves the old surface off the box. -/
def push (u : ℝ) (x : E3) : E3 :=
  if x ∈ B.chart.target then B.map (pushModel u (B.chart.symm x)) else x

open scoped Classical in
/-- The retraction of the old surface onto its part outside the box. -/
def retract (x : E3) : E3 :=
  if x ∈ B.map '' closedBall 0 10 then B.map (retractModel (B.chart.symm x)) else x

/-- The core of the new band. -/
def coreLoop (t : ℝ) : E3 := B.map (core t)

/-- The part of the old surface above the broken line. -/
def farSet : Set E3 := F \ B.map '' (ball 0 20 ∩ {p | p 1 + |p 2| < 4})

/-- The new surface below the broken line. -/
def nearSet (B : EdgeBox L F j) : Set E3 := B.map '' nearPart

/-- The inverse of the chart in the box. -/
theorem symm_map {p : E3} (hp : p ∈ ball (0 : E3) 20) : B.chart.symm (B.map p) = p := by
  rw [← B.eqOn p hp, B.chart.left_inv (B.source_eq ▸ hp)]

/-- The images of the closed balls are closed. -/
theorem isClosed_image_closedBall (r : ℝ) : IsClosed (B.map '' closedBall 0 r) :=
  ((isCompact_closedBall 0 r).image B.contDiff_map.continuous).isClosed

/-- In the box the push is the push of the model. -/
theorem push_map (u : ℝ) {p : E3} (hp : p ∈ ball (0 : E3) 20) :
    B.push u (B.map p) = B.map (pushModel u p) := by
  rw [push, if_pos (B.image_ball ▸ mem_image_of_mem _ hp), B.symm_map hp]

/-- Outside the middle of the box the push moves nothing. -/
theorem push_eq_self (u : ℝ) {x : E3} (hx : x ∉ B.map '' closedBall 0 (19 / 2)) :
    B.push u x = x := by
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    rw [B.push_map u hp, pushModel_of_le u]
    by_contra h
    exact hx ⟨p, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
  · rw [push, if_neg ht]

/-- The push is smooth in both variables. -/
theorem contDiff_push : ContDiff ℝ ∞ fun q : ℝ × E3 => B.push q.1 q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2 ∈ B.map '' closedBall 0 (19 / 2)
  · have ht : q.2 ∈ B.chart.target := B.image_closedBall_subset (by norm_num) hq
    have hg := B.mem_groupoid
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
    have hs : ContDiffOn ℝ ∞ B.chart.symm B.chart.target := by
      simpa [contDiffPregroupoid] using hg.2
    refine ContDiffAt.congr_of_eventuallyEq
      (f := fun q : ℝ × E3 => B.map (pushModel q.1 (B.chart.symm q.2))) ?_ ?_
    · exact (B.contDiff_map.comp contDiff_pushModel).contDiffAt.comp q
        (contDiffAt_fst.prodMk ((hs.contDiffAt (B.chart.open_target.mem_nhds ht)).comp q
          contDiffAt_snd))
    · filter_upwards [(continuous_snd.tendsto q).eventually (B.chart.open_target.mem_nhds ht)]
        with q' hq'
      exact if_pos hq'
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto q).eventually
      ((B.isClosed_image_closedBall _).isOpen_compl.mem_nhds hq)] with q' hq'
    exact B.push_eq_self q'.1 hq'

/-- The push at the start moves nothing. -/
theorem push_zero (x : E3) : B.push 0 x = x := by
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    rw [B.push_map 0 hp, pushModel_zero]
  · rw [push, if_neg ht]

/-- The push keeps the old surface. -/
theorem push_mem (u : ℝ) {x : E3} (hx : x ∈ F) : B.push u x ∈ F := by
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    rw [B.push_map u hp, B.mem_iff _ (pushModel_mem_ball u hp)]
    exact pushModel_mem_halfPlane u ((B.mem_iff p hp).1 hx)
  · rwa [push, if_neg ht]

/-- Pushed completely the old surface avoids the middle of the box. -/
theorem push_one_mem {x : E3} (hx : x ∈ F) :
    B.push 1 x ∈ B.farSet ∧ B.push 1 x ∉ B.map '' closedBall 0 5 := by
  refine ⟨⟨B.push_mem 1 hx, ?_⟩, ?_⟩ <;> by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    rw [B.push_map 1 hp]
    rintro ⟨q, ⟨hq, hq'⟩, e⟩
    rw [B.injOn_map hq (pushModel_mem_ball 1 hp) e] at hq'
    exact not_lt.2 (pushModel_one ((B.mem_iff p hp).1 hx)).1.2.2 hq'
  · rw [push, if_neg ht]
    exact fun h => ht (B.image_ball ▸ image_mono inter_subset_left h)
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    rw [B.push_map 1 hp]
    rintro ⟨q, hq, e⟩
    rw [B.injOn_map (closedBall_subset_ball (by norm_num) hq) (pushModel_mem_ball 1 hp) e,
      mem_closedBall_zero_iff] at hq
    linarith [(pushModel_one ((B.mem_iff p hp).1 hx)).2]
  · rw [push, if_neg ht]
    exact fun h => ht (B.image_closedBall_subset (by norm_num) h)

/-- In the box the far part of the old surface is the half-plane above the broken line. -/
theorem map_mem_farSet_iff {p : E3} (hp : p ∈ ball (0 : E3) 20) :
    B.map p ∈ B.farSet ↔ p ∈ farPart := by
  rw [farSet, Set.mem_sdiff, B.mem_iff p hp]
  refine ⟨fun h => ⟨h.1.1, h.1.2, not_lt.1 fun h' => h.2 ⟨p, ⟨hp, h'⟩, rfl⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, ?_⟩⟩
  rintro ⟨q, ⟨hq, hq'⟩, e⟩
  rw [B.injOn_map hq hp e] at hq'
  exact not_lt.2 h.2.2 hq'

/-- The new surface consists of its part below the broken line and the old one above it. -/
theorem surface_eq_union : B.surface = B.nearSet ∪ B.farSet := by
  ext x
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    rw [B.map_mem_surface_iff hp, mem_union, B.map_mem_farSet_iff hp, Crosscap.surface_eq_union]
    refine ⟨fun h => h.imp_left fun h => ⟨p, h, rfl⟩, fun h => h.imp_left ?_⟩
    rintro ⟨q, hq, e⟩
    rwa [← B.injOn_map (mem_ball_zero_iff.2 (by linarith [norm_lt_of_mem_nearPart hq])) hp e]
  · refine ⟨fun h => h.elim (fun ⟨q, hq, e⟩ => ?_) fun h => Or.inr ⟨h.1, fun h' => ?_⟩,
      fun h => h.elim (fun ⟨q, hq, e⟩ => ?_) fun h => Or.inr ⟨h.1, ht⟩⟩
    · exact absurd (B.image_ball ▸ e ▸ mem_image_of_mem _ hq.1) ht
    · exact ht (B.image_ball ▸ image_mono inter_subset_left h')
    · exact absurd (B.image_ball ▸ e ▸ mem_image_of_mem _
        (mem_ball_zero_iff.2 (by linarith [norm_lt_of_mem_nearPart hq]))) ht

/-- The retraction is continuous on the old surface. -/
theorem continuousOn_retract : ContinuousOn B.retract F := by
  have hopen : IsOpen (B.map '' ball 0 9) :=
    B.isOpen_image isOpen_ball (ball_subset_ball (by norm_num))
  have hid : ∀ x ∈ F \ B.map '' ball 0 9, B.retract x = x := by
    rintro x ⟨hx, hx'⟩
    rw [retract]
    split_ifs with h
    · obtain ⟨p, hp, rfl⟩ := h
      have hp20 := closedBall_subset_ball (by norm_num : (10 : ℝ) < 20) hp
      rw [B.symm_map hp20, retractModel_eq_self (le_add_abs_of_norm ((B.mem_iff p hp20).1 hx) ?_)]
      by_contra h9
      exact hx' ⟨p, mem_ball_zero_iff.2 (by linarith [not_le.1 h9]), rfl⟩
    · rfl
  have h1 : ContinuousOn B.retract (B.map '' closedBall 0 10) := by
    refine ContinuousOn.congr (f := fun x => B.map (retractModel (B.chart.symm x))) ?_
      fun x hx => if_pos hx
    exact B.contDiff_map.continuous.comp_continuousOn (continuous_retractModel.comp_continuousOn
      (B.chart.continuousOn_symm.mono (B.image_closedBall_subset (by norm_num))))
  intro x hx
  by_cases h : x ∈ B.map '' ball 0 9
  · refine ((h1 x (image_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
      h)).mono_of_mem_nhdsWithin ?_)
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (hopen.mem_nhds h)
      (image_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)))
  · by_cases h' : x ∈ B.map '' closedBall 0 10
    · have hu : ContinuousWithinAt B.retract
          (F ∩ B.map '' closedBall 0 10 ∪ (F \ B.map '' ball 0 9)) x :=
        ((h1 x h').mono inter_subset_right).union
          ((continuousWithinAt_id.congr hid (hid x ⟨hx, h⟩)))
      refine hu.mono fun y hy => ?_
      by_cases hy' : y ∈ B.map '' ball 0 9
      · exact Or.inl ⟨hy, image_mono ((ball_subset_ball (by norm_num)).trans
          ball_subset_closedBall) hy'⟩
      · exact Or.inr ⟨hy, hy'⟩
    · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hid x ⟨hx, h⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((B.isClosed_image_closedBall 10).isOpen_compl.mem_nhds h'), self_mem_nhdsWithin]
        with y hy hyF
      exact hid y ⟨hyF, fun hc => hy (image_mono ((ball_subset_ball (by norm_num)).trans
        ball_subset_closedBall) hc)⟩

/-- The retraction ends above the broken line. -/
theorem retract_mem {x : E3} (hx : x ∈ F) : B.retract x ∈ B.farSet := by
  rw [retract]
  split_ifs with h
  · obtain ⟨p, hp, rfl⟩ := h
    have hp20 := closedBall_subset_ball (by norm_num : (10 : ℝ) < 20) hp
    have hr := retractModel_mem ((B.mem_iff p hp20).1 hx)
    rw [B.symm_map hp20]
    refine (B.map_mem_farSet_iff (mem_ball_zero_iff.2 ?_)).2 hr
    have hn : ‖retractModel p‖ ^ 2 = retractModel p 1 ^ 2 + retractModel p 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hr.1]; ring
    have hp' : ‖p‖ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ((B.mem_iff p hp20).1 hx).1]; ring
    have hp10 := mem_closedBall_zero_iff.1 hp
    generalize ‖retractModel p‖ = r at hn ⊢
    simp only [retractModel, vec_one, vec_two] at hn
    have h100 : p 1 ^ 2 + p 2 ^ 2 ≤ 100 := by
      have := pow_le_pow_left₀ (norm_nonneg p) hp10 2
      linarith
    rcases max_choice (p 1) (4 - |p 2|) with e | e <;> rw [e] at hn
    · by_contra hge
      nlinarith [not_lt.1 hge]
    · have hY : |p 2| ≤ 10 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
      by_contra hge
      nlinarith [not_lt.1 hge, mul_nonneg (abs_nonneg (p 2)) (sub_nonneg.2 hY), sq_nonneg (p 1)]
  · refine ⟨hx, ?_⟩
    rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    refine h ⟨p, mem_closedBall_zero_iff.2 ?_, rfl⟩
    by_contra h10
    have := le_add_abs_of_norm ((B.mem_iff p hp).1 hx) (by linarith [not_le.1 h10])
    exact not_lt.2 this hp'

/-- The retraction fixes the part above the broken line. -/
theorem retract_eq_self {x : E3} (hx : x ∈ B.farSet) : B.retract x = x := by
  rw [retract]
  split_ifs with h
  · obtain ⟨p, hp, rfl⟩ := h
    have hp20 := closedBall_subset_ball (by norm_num : (10 : ℝ) < 20) hp
    rw [B.symm_map hp20, retractModel_eq_self ((B.map_mem_farSet_iff hp20).1 hx).2.2]
  · rfl

/-- The broken line in space lies in both parts. -/
theorem map_tentPt_mem {t : ℝ} (ht : |t| ≤ 6) :
    B.map (tentPt t) ∈ B.nearSet ∧ B.map (tentPt t) ∈ B.farSet :=
  ⟨⟨_, (tentPt_mem ht).1, rfl⟩, (B.map_mem_farSet_iff (mem_ball_zero_iff.2
    (by linarith [norm_lt_of_mem_nearPart (tentPt_mem ht).1]))).2 (tentPt_mem ht).2⟩

/-- The two parts meet in the broken line only. -/
theorem exists_eq_map_tentPt {x : E3} (h : x ∈ B.nearSet) (h' : x ∈ B.farSet) :
    ∃ t ∈ Icc (-6 : ℝ) 6, x = B.map (tentPt t) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := exists_eq_tentPt hp ((B.map_mem_farSet_iff
    (mem_ball_zero_iff.2 (by linarith [norm_lt_of_mem_nearPart hp]))).1 h')
  exact ⟨t, ht, rfl⟩

/-- The new surface is connected if the old one is. -/
theorem isConnected_surface (hC : IsConnected F) : IsConnected B.surface := by
  have hfar : B.retract '' F = B.farSet :=
    Subset.antisymm (image_subset_iff.2 fun x hx => B.retract_mem hx)
      fun x hx => ⟨x, hx.1, B.retract_eq_self hx⟩
  rw [B.surface_eq_union]
  refine IsConnected.union ⟨_, B.map_tentPt_mem (t := 0) (by norm_num)⟩
    (isConnected_nearPart.image _ B.contDiff_map.continuous.continuousOn) ?_
  exact hfar ▸ hC.image _ B.continuousOn_retract

/-- Off the kink the kinked link is the old one, and the retraction fixes it. -/
theorem arcLink_kink_eq_and_retract_eq {i : Fin n} {t : ℝ}
    (ht : i = j → ∀ k : ℤ, 6 * B.scale ≤ |t + k * (2 * Real.pi)|) :
    B.arcLink kink isModelArc_kink i t = L i t ∧ B.retract (L i t) = L i t := by
  refine ⟨?_, ?_⟩
  · show B.arcCurve kink i t = L i t
    rcases B.box_cases i t with ⟨rfl, s, k, hs, rfl⟩ | hout
    · have hs6 : 6 ≤ |s| := by
        have h6 := ht rfl (-k)
        rw [show B.scale * s + k * (2 * Real.pi) + ((-k : ℤ) : ℝ) * (2 * Real.pi) = B.scale * s by
          push_cast; ring, abs_mul, abs_of_pos B.scale_pos, mul_comm] at h6
        exact le_of_mul_le_mul_left h6 B.scale_pos
      rw [B.arcCurve_eq_map isModelArc_kink k (line_mem_ball (by linarith)),
        kink_eq_line (by linarith), B.apply_line_add s k (line_mem_ball (by linarith))]
    · exact B.arcCurve_eq_self isModelArc_kink (B.le_abs_of_notMem hout)
  · rw [retract]
    split_ifs with h
    · obtain ⟨q, hq, hqe⟩ := h
      have hq20 := closedBall_subset_ball (by norm_num : (10 : ℝ) < 20) hq
      obtain ⟨hi, hline, k, hk⟩ := B.eq_of_apply_eq_map hq20 hqe.symm
      have h6 := ht hi (-k)
      rw [hk, show B.scale * q 2 + k * (2 * Real.pi) + ((-k : ℤ) : ℝ) * (2 * Real.pi) =
        B.scale * q 2 by push_cast; ring, abs_mul, abs_of_pos B.scale_pos, mul_comm] at h6
      rw [← hqe, B.symm_map hq20, retractModel_eq_self]
      have h1 : q 1 = -2 := by rw [hline, vec_one]
      linarith [le_of_mul_le_mul_left h6 B.scale_pos]
    · rfl

/-- The new surface with the kinked link is a spanning surface. -/
theorem isSpanningSurface_surface (hF : L.IsSpanningSurface F) :
    (B.arcLink kink isModelArc_kink).IsSpanningSurface B.surface := by
  have hfar : ∀ p ∈ B.farSet, (connectedComponentIn B.surface p ∩
      (B.arcLink kink isModelArc_kink).carrier).Nonempty := by
    intro p hp
    obtain ⟨_, hq, hqL⟩ := hF.2.1 p hp.1
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hqL
    have hπ : L i Real.pi ∈ connectedComponentIn F p := by
      rw [connectedComponentIn_eq hq]
      exact (isPreconnected_range (L.contDiff i).continuous).subset_connectedComponentIn
        (mem_range_self t) (range_subset_iff.2 (hF.apply_mem i)) (mem_range_self _)
    obtain ⟨h1, h2⟩ := B.arcLink_kink_eq_and_retract_eq (i := i) (t := Real.pi) fun _ k => by
      have hk : (1 : ℝ) ≤ |1 + 2 * (k : ℝ)| := by
        exact_mod_cast Int.one_le_abs (show 1 + 2 * k ≠ 0 by omega)
      rw [show Real.pi + k * (2 * Real.pi) = Real.pi * (1 + 2 * k) by ring, abs_mul,
        abs_of_pos Real.pi_pos]
      nlinarith [B.scale_lt, B.scale_pos, Real.pi_pos]
    refine ⟨L i Real.pi, ?_, mem_iUnion.2 ⟨i, Real.pi, h1⟩⟩
    refine (isPreconnected_connectedComponentIn.image _ (B.continuousOn_retract.mono
      (connectedComponentIn_subset F p))).subset_connectedComponentIn
        ⟨p, mem_connectedComponentIn hp.1, B.retract_eq_self hp⟩ ?_ ⟨_, hπ, h2⟩
    rintro _ ⟨x, hx, rfl⟩
    exact B.surface_eq_union ▸ Or.inr (B.retract_mem (connectedComponentIn_subset F p hx))
  refine ⟨B.isCompact_surface hF, fun p hp => ?_, B.isSurfaceAt_surface hF,
    B.isSurfaceWithEdgeAt_surface hF⟩
  rcases B.surface_eq_union ▸ hp with hp' | hp'
  · obtain ⟨h1, h2⟩ := B.map_tentPt_mem (t := 0) (by norm_num)
    rw [connectedComponentIn_eq ((isConnected_nearPart.isPreconnected.image _
      B.contDiff_map.continuous.continuousOn).subset_connectedComponentIn hp'
      (B.surface_eq_union ▸ subset_union_left) h1)]
    exact hfar _ h2
  · exact hfar p hp'

/-- A pushed loop is a loop of the new surface. -/
theorem isLoopIn_push {x : ℝ → E3} (hx : IsLoopIn F x) :
    IsLoopIn B.surface fun t => B.push 1 (x t) :=
  ⟨(B.contDiff_push.comp ((contDiff_const (c := (1 : ℝ))).prodMk hx.contDiff)),
    fun t => congrArg (B.push 1) (hx.periodic t),
    fun t => B.surface_eq_union ▸ Or.inr (B.push_one_mem (hx.mem t)).1⟩

/-- The core is a loop of the new surface. -/
theorem isLoopIn_coreLoop : IsLoopIn B.surface B.coreLoop :=
  ⟨B.contDiff_map.comp contDiff_core, fun t => congrArg B.map (periodic_core t),
    fun t => (B.map_mem_surface_iff (mem_ball_zero_iff.2 (by linarith [norm_core_lt t]))).2
      (core_mem_surface t)⟩

/-- A loop of the old surface and its push are homotopic in it. -/
theorem isHomotopy_push {x : ℝ → E3} (hx : IsLoopIn F x) :
    ContinuousOn (fun q : ℝ × ℝ => B.push q.1 (x q.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), B.push s (x t) ∈ F) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, B.push s (x 0) = B.push s (x (2 * Real.pi)) :=
  ⟨(B.contDiff_push.continuous.comp (continuous_fst.prodMk
    (hx.contDiff.continuous.comp continuous_snd))).continuousOn,
    fun s _ t _ => B.push_mem s (hx.mem t),
    fun s _ => congrArg (B.push s) hx.periodic.eq.symm⟩

variable {p : ℝ} [Fact (0 < p)] {Φ : E3 → AddCircle p}

omit [Fact (0 < p)] in
/-- A function on the new surface, retracted, is continuous on the old one. -/
theorem continuousOn_comp_retract (hΦ : ContinuousOn Φ B.surface) :
    ContinuousOn (fun x => Φ (B.retract x)) F :=
  hΦ.comp B.continuousOn_retract fun _ hx => B.surface_eq_union ▸ Or.inr (B.retract_mem hx)

omit [Fact (0 < p)] in
/-- Round a loop of the old surface the retracted function increases as round its push. -/
theorem liftIncrease_retract (hΦ : ContinuousOn Φ B.surface) {x : ℝ → E3} (hx : IsLoopIn F x) :
    liftIncrease (fun t => Φ (B.retract (x t))) 0 (2 * Real.pi) =
      liftIncrease (fun t => Φ (B.push 1 (x t))) 0 (2 * Real.pi) := by
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨hc, hm, he⟩ := B.isHomotopy_push hx
  have key := liftIncrease_eq_of_homotopy (a := 0) (b := 2 * Real.pi)
    (H := fun s t => Φ (B.retract (B.push s (x t))))
    (by
      rw [uIcc_of_le h2π]
      exact (B.continuousOn_comp_retract hΦ).comp hc fun q hq => hm _ hq.1 _ hq.2)
    fun s hs => congrArg (fun y => Φ (B.retract y)) (he s hs)
  simp only [B.push_zero] at key
  rw [key]
  exact liftIncrease_congr fun t _ => congrArg Φ (B.retract_eq_self (B.push_one_mem (hx.mem t)).1)

/-- **The loops of the new surface come from the pushed old ones and the core.** -/
theorem liftIncrease_eq_zero (hF : L.IsSpanningSurface F) (hΦ : ContinuousOn Φ B.surface)
    (hold : ∀ x, IsLoopIn F x → liftIncrease (fun t => Φ (B.push 1 (x t))) 0 (2 * Real.pi) = 0)
    (hcore : liftIncrease (fun t => Φ (B.coreLoop t)) 0 (2 * Real.pi) = 0) {y : ℝ → E3}
    (hy : IsLoopIn B.surface y) : liftIncrease (fun t => Φ (y t)) 0 (2 * Real.pi) = 0 := by
  classical
  obtain ⟨g, hg, hgΦ⟩ := exists_continuousOn_lift_of_isSurfaceAt hF.2.2.1 hF.2.2.2
    (B.continuousOn_comp_retract hΦ) fun x hx => (B.liftIncrease_retract hΦ hx).trans (hold x hx)
  have hnb : ∀ q ∈ nearPart, q ∈ ball (0 : E3) 20 := fun q hq =>
    mem_ball_zero_iff.2 (by linarith [norm_lt_of_mem_nearPart hq])
  have hnS : B.nearSet ⊆ B.surface := B.surface_eq_union ▸ subset_union_left
  obtain ⟨f, hf, hfΦ⟩ := exists_continuousOn_lift_nearPart (Φ := fun q => Φ (B.map q))
    (hΦ.comp B.contDiff_map.continuous.continuousOn fun q hq => hnS ⟨q, hq, rfl⟩) hcore
  set fB : E3 → ℝ := fun x => f (B.chart.symm x) with hfB
  have hfBc : ContinuousOn fB B.nearSet := hf.comp (B.chart.continuousOn_symm.mono
    (by rintro _ ⟨q, hq, rfl⟩; exact B.image_ball ▸ mem_image_of_mem _ (hnb q hq)))
    (by rintro _ ⟨q, hq, rfl⟩; rw [B.symm_map (hnb q hq)]; exact hq)
  have hfBΦ : ∀ x ∈ B.nearSet, (fB x : AddCircle p) = Φ x := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hfB]
    simp only [B.symm_map (hnb q hq)]
    exact hfΦ q hq
  have hgΦ' : ∀ x ∈ B.farSet, (g x : AddCircle p) = Φ x := fun x hx => by
    rw [hgΦ x hx.1, B.retract_eq_self hx]
  set T : Set E3 := (fun t => B.map (tentPt t)) '' Icc (-6) 6 with hT
  have hTsub : ∀ x ∈ T, x ∈ B.nearSet ∧ x ∈ B.farSet := by
    rintro _ ⟨t, ht, rfl⟩
    exact B.map_tentPt_mem (abs_le.2 ht)
  have hTc : IsPreconnected T := by
    refine isPreconnected_Icc.image _ (B.contDiff_map.continuous.comp ?_).continuousOn
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const.sub continuous_abs
      · exact continuous_id)
  set x₀ := B.map (tentPt 0) with hx₀
  have hx₀T : x₀ ∈ T := ⟨0, by norm_num, rfl⟩
  set c := fB x₀ - g x₀ with hc
  have hagree : ∀ x ∈ T, fB x - g x = c := fun x hx =>
    AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) hTc (hfBc.mono fun y hy => (hTsub y hy).1)
      (hg.mono fun y hy => (hTsub y hy).2.1) (c := 0)
      (fun y hy => by rw [hfBΦ y (hTsub y hy).1, hgΦ' y (hTsub y hy).2, sub_self]) hx hx₀T
  have hclN : IsClosed B.nearSet :=
    (isCompact_nearPart.image B.contDiff_map.continuous).isClosed
  have hclF : IsClosed B.farSet := by
    refine (hF.1.diff (B.isOpen_image ?_ inter_subset_left)).isClosed
    exact isOpen_ball.inter (isOpen_lt ((PiLp.continuous_apply 2 _ 1).add
      (PiLp.continuous_apply 2 _ 2).abs) continuous_const)
  set h : E3 → ℝ := fun x => if x ∈ B.nearSet then fB x else g x + c with hh
  have hN : EqOn h fB B.nearSet := fun x hx => if_pos hx
  have hA : EqOn h (fun x => g x + c) B.farSet := fun x hx => by
    by_cases hxN : x ∈ B.nearSet
    · obtain ⟨t, ht, rfl⟩ := B.exists_eq_map_tentPt hxN hx
      rw [hh]
      simp only [if_pos hxN]
      linarith [hagree _ ⟨t, ht, rfl⟩]
    · exact if_neg hxN
  have hhc : ContinuousOn h B.surface := B.surface_eq_union ▸
    (hfBc.congr hN).union_of_isClosed
      (((hg.mono fun x hx => hx.1).add continuousOn_const).congr hA) hclN hclF
  have hcc : (c : AddCircle p) = 0 := by
    rw [hc, AddCircle.coe_sub, hfBΦ x₀ (hTsub x₀ hx₀T).1, hgΦ' x₀ (hTsub x₀ hx₀T).2, sub_self]
  have hhΦ : ∀ x ∈ B.surface, (h x : AddCircle p) = Φ x + 0 := by
    intro x hx
    rw [add_zero]
    rcases B.surface_eq_union ▸ hx with hx' | hx'
    · rw [hN hx', hfBΦ x hx']
    · rw [hA hx', AddCircle.coe_add, hgΦ' x hx', hcc, add_zero]
  rw [liftIncrease_comp_eq hhc hhΦ hy.contDiff.continuous.continuousOn fun t _ => hy.mem t,
    ← hy.periodic.eq, sub_self]

/-- **The increase round the kinked link.** -/
theorem liftIncrease_arcLink (hF : L.IsSpanningSurface F) (hΦ : ContinuousOn Φ B.surface)
    (i : Fin n) :
    liftIncrease (fun t => Φ (B.arcLink kink isModelArc_kink i t)) 0 (2 * Real.pi) =
      liftIncrease (fun t => Φ (B.push 1 (L i t))) 0 (2 * Real.pi) -
        if i = j then 2 * liftIncrease (fun t => Φ (B.coreLoop t)) 0 (2 * Real.pi) else 0 := by
  rw [← B.liftIncrease_retract hΦ ⟨L.contDiff i, L.periodic i, hF.apply_mem i⟩]
  by_cases hi : i = j
  swap
  · rw [if_neg hi, sub_zero]
    exact liftIncrease_congr fun t _ => by
      obtain ⟨h1, h2⟩ := B.arcLink_kink_eq_and_retract_eq (t := t) fun h => absurd h hi
      rw [h1, h2]
  subst hi
  rw [if_pos rfl]
  have hr := B.scale_pos
  have hr' := B.scale_lt
  have hL2 : Continuous fun t => Φ (B.arcLink kink isModelArc_kink i t) :=
    hΦ.comp_continuous ((B.arcLink kink isModelArc_kink).contDiff i).continuous fun t =>
      (B.isSpanningSurface_surface hF).apply_mem i t
  have hL : Continuous fun t => Φ (B.retract (L i t)) :=
    (B.continuousOn_comp_retract hΦ).comp_continuous (L.contDiff i).continuous (hF.apply_mem i)
  have split : ∀ f : ℝ → AddCircle p, Continuous f → Function.Periodic f (2 * Real.pi) →
      liftIncrease f 0 (2 * Real.pi) = liftIncrease f (-Real.pi) (B.scale * -6) +
        liftIncrease f (B.scale * -6) (B.scale * 6) + liftIncrease f (B.scale * 6) Real.pi := by
    intro f hf hper
    have h := liftIncrease_periodic hf hper 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    rw [h, liftIncrease_add_adjacent (by linarith) (by linarith) hf.continuousOn,
      liftIncrease_add_adjacent (by linarith) (by linarith) hf.continuousOn]
  have houter : ∀ t, 6 * B.scale ≤ |t| → |t| ≤ Real.pi →
      Φ (B.arcLink kink isModelArc_kink i t) = Φ (B.retract (L i t)) := by
    intro t h6 hπ
    obtain ⟨h1, h2⟩ := B.arcLink_kink_eq_and_retract_eq (i := i) (t := t) fun _ k => by
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using h6
      · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        have h := abs_sub_abs_le_abs_sub ((k : ℝ) * (2 * Real.pi)) (-t)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_neg, sub_neg_eq_add,
          add_comm] at h
        nlinarith [Real.pi_pos]
    rw [h1, h2]
  rw [split _ hL2 fun t => congrArg Φ ((B.arcLink kink isModelArc_kink).periodic i t),
    split _ hL fun t => congrArg (fun y => Φ (B.retract y)) (L.periodic i t)]
  have o1 : liftIncrease (fun t => Φ (B.arcLink kink isModelArc_kink i t)) (-Real.pi)
      (B.scale * -6) = liftIncrease (fun t => Φ (B.retract (L i t))) (-Real.pi) (B.scale * -6) :=
    liftIncrease_congr fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact houter t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
        (abs_le.2 ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
  have o3 : liftIncrease (fun t => Φ (B.arcLink kink isModelArc_kink i t)) (B.scale * 6)
      Real.pi = liftIncrease (fun t => Φ (B.retract (L i t))) (B.scale * 6) Real.pi :=
    liftIncrease_congr fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact houter t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
        (abs_le.2 ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  have m1 : liftIncrease (fun s => Φ (B.arcLink kink isModelArc_kink i (B.scale * s))) (-6) 6 =
      liftIncrease (fun s => Φ (B.map (kink s))) (-6) 6 :=
    liftIncrease_congr fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      have := B.arcCurve_eq_map isModelArc_kink 0 (s := s)
        (line_mem_ball (by linarith [abs_le.2 hs]))
      rw [Int.cast_zero, zero_mul, add_zero] at this
      exact congrArg Φ this
  have m2 : liftIncrease (fun s => Φ (B.retract (L i (B.scale * s)))) (-6) 6 =
      liftIncrease (fun s => Φ (B.map (tentPt s))) (-6) 6 :=
    liftIncrease_congr fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      have hs' := abs_le.2 hs
      have hb : vec 0 (-2) s ∈ ball (0 : E3) 20 := line_mem_ball (by linarith)
      have h10 : vec 0 (-2) s ∈ closedBall (0 : E3) 10 := by
        rw [mem_closedBall_zero_iff]
        have hn : ‖vec 0 (-2) s‖ ^ 2 = 4 + s ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec_zero, vec_one, vec_two]
          ring
        nlinarith [norm_nonneg (vec 0 (-2) s), hs.1, hs.2]
      show Φ (B.retract (L i (B.scale * s))) = Φ (B.map (tentPt s))
      rw [B.apply_line s hb, retract, if_pos ⟨_, h10, rfl⟩, B.symm_map hb, retractModel, vec_zero,
        vec_one, vec_two, max_eq_right (by linarith)]
      rfl
  rw [o1, o3, ← liftIncrease_comp_mul hr (by norm_num) hL2.continuousOn, m1,
    ← liftIncrease_comp_mul hr (by norm_num) hL.continuousOn, m2]
  have hmap : ContinuousOn (fun q => Φ (B.map q)) nearPart :=
    hΦ.comp B.contDiff_map.continuous.continuousOn fun q hq =>
      B.surface_eq_union ▸ Or.inl ⟨q, hq, rfl⟩
  rw [liftIncrease_kink hmap]
  simp only [coreLoop]
  ring

end EdgeBox

end Knot.GordonLitherland
