/-
The open pair of pants is the plane without two points.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Punctures in place of holes

The radial map about `a` with `r ↦ min r (2 r - 1)` shrinks the disc of radius `1/2` about `a` to
its centre and fixes all points at distance at least `1` from `a`.  Two such maps for the holes of
the standard pair of pants and a radial stretch of the disc of radius `2` to the plane carry the
open pair of pants onto the plane without two points.

## Main definitions

* `FurtherTheory.PantsTriangle.puncture`: this homeomorphism.
-/

open Metric Set Surface.Planar

noncomputable section

namespace FurtherTheory.PantsTriangle

/-- The factor by which the radius `r` shrinks. -/
def shrinkFactor (r : ℝ) : ℝ :=
  min 1 (2 - 1 / r)

/-- The factor by which the radius `r` grows in the inverse map. -/
def growFactor (r : ℝ) : ℝ :=
  max 1 ((1 + 1 / r) / 2)

theorem shrinkFactor_of_le {r : ℝ} (hr : 1 ≤ r) : shrinkFactor r = 1 := by
  have : 1 / r ≤ 1 := (div_le_one (by linarith)).2 hr
  exact min_eq_left (by linarith)

theorem growFactor_of_le {r : ℝ} (hr : 1 ≤ r) : growFactor r = 1 := by
  have : 1 / r ≤ 1 := (div_le_one (by linarith)).2 hr
  exact max_eq_left (by linarith)

theorem mul_shrinkFactor {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) : r * shrinkFactor r = 2 * r - 1 := by
  have : 1 ≤ 1 / r := (one_le_div h0).2 hr
  rw [shrinkFactor, min_eq_right (by linarith)]
  field_simp

theorem mul_growFactor {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) : r * growFactor r = (r + 1) / 2 := by
  have : 1 ≤ 1 / r := (one_le_div h0).2 hr
  rw [growFactor, max_eq_right (by linarith)]
  field_simp

/-- Outside the disc of radius `1/2` the shrinking factor is positive and growing undoes it. -/
theorem shrinkFactor_spec {r : ℝ} (hr : 1 / 2 < r) :
    0 < shrinkFactor r ∧ shrinkFactor r * growFactor (r * shrinkFactor r) = 1 := by
  have h0 : 0 < r := lt_trans (by norm_num) hr
  rcases le_total 1 r with h | h
  · simp [shrinkFactor_of_le h, growFactor_of_le h]
  · have h1 := mul_shrinkFactor h0 h
    have h2 : 0 < shrinkFactor r := pos_of_mul_pos_right (h1 ▸ by linarith) h0.le
    refine ⟨h2, mul_left_cancel₀ h0.ne' ?_⟩
    rw [← mul_assoc, mul_growFactor (mul_pos h0 h2) (by linarith), h1]
    ring

/-- Growing leads out of the disc of radius `1/2`, and shrinking undoes it. -/
theorem growFactor_spec {r : ℝ} (h0 : 0 < r) :
    1 / 2 < r * growFactor r ∧ growFactor r * shrinkFactor (r * growFactor r) = 1 := by
  rcases le_total 1 r with h | h
  · rw [growFactor_of_le h, mul_one, shrinkFactor_of_le h]
    constructor <;> linarith
  · have h1 := mul_growFactor h0 h
    refine ⟨by linarith, mul_left_cancel₀ h0.ne' ?_⟩
    rw [← mul_assoc, mul_shrinkFactor (by linarith) (by linarith), h1]
    ring

/-- The factor `growFactor` is positive. -/
theorem growFactor_pos (r : ℝ) : 0 < growFactor r :=
  lt_max_of_lt_left one_pos

/-- The radial map about `a` which shrinks the disc of radius `1/2` to its centre. -/
def pinch (a : ℂ) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := a + (z - a) * shrinkFactor ‖z - a‖
  invFun w := a + (w - a) * growFactor ‖w - a‖
  source := (closedBall a (1 / 2))ᶜ
  target := {a}ᶜ
  map_source' z hz := by
    rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] at hz
    have h := (shrinkFactor_spec hz).1.ne'
    simpa [h, sub_eq_zero] using norm_pos_iff.1 (lt_trans (by norm_num) hz)
  map_target' w hw := by
    have h := (growFactor_spec (norm_pos_iff.2 (sub_ne_zero.2 hw))).1
    rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (growFactor_pos _).le]
    exact h
  left_inv' z hz := by
    rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] at hz
    obtain ⟨h1, h2⟩ := shrinkFactor_spec hz
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le, mul_assoc,
      ← Complex.ofReal_mul, h2, Complex.ofReal_one, mul_one, add_sub_cancel]
  right_inv' w hw := by
    have h := (growFactor_spec (norm_pos_iff.2 (sub_ne_zero.2 hw))).2
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (growFactor_pos _).le,
      mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_one, mul_one, add_sub_cancel]
  open_source := isClosed_closedBall.isOpen_compl
  open_target := isOpen_compl_singleton
  continuousOn_toFun := by
    have : ∀ z ∈ (closedBall a (1 / 2))ᶜ, ‖z - a‖ ≠ 0 := fun z hz h => hz (by
      rw [mem_closedBall, dist_eq_norm, h]; norm_num)
    unfold shrinkFactor
    fun_prop (disch := assumption)
  continuousOn_invFun := by
    have : ∀ w ∈ ({a}ᶜ : Set ℂ), ‖w - a‖ ≠ 0 := fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
    unfold growFactor
    fun_prop (disch := assumption)

theorem pinch_apply (a z : ℂ) : pinch a z = a + (z - a) * shrinkFactor ‖z - a‖ := rfl

theorem pinch_symm_apply (a w : ℂ) : (pinch a).symm w = a + (w - a) * growFactor ‖w - a‖ := rfl

/-- Points at distance at least `1` from `a` are fixed. -/
theorem pinch_of_le {a z : ℂ} (h : 1 ≤ ‖z - a‖) : pinch a z = z ∧ (pinch a).symm z = z := by
  simp [pinch_apply, pinch_symm_apply, shrinkFactor_of_le h, growFactor_of_le h]

/-- Points off the hole in the open disc of radius `1` about `a` stay in this disc. -/
theorem norm_pinch_lt {a z : ℂ} (h : 1 / 2 ≤ ‖z - a‖) (h1 : ‖z - a‖ < 1) :
    ‖pinch a z - a‖ < 1 := by
  have h0 : 0 < ‖z - a‖ := by linarith
  have h2 := mul_shrinkFactor h0 h1.le
  have h3 : 0 ≤ shrinkFactor ‖z - a‖ := (mul_nonneg_iff_of_pos_left h0).1 (by linarith)
  rw [pinch_apply, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3, h2]
  linarith

/-- The inverse map keeps the open disc of radius `1` about `a`. -/
theorem norm_pinch_symm_lt {a w : ℂ} (h1 : ‖w - a‖ < 1) : ‖(pinch a).symm w - a‖ < 1 := by
  rcases eq_or_ne w a with rfl | h
  · simp [pinch_symm_apply]
  · rw [pinch_symm_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (growFactor_pos _).le,
      mul_growFactor (norm_pos_iff.2 (sub_ne_zero.2 h)) h1.le]
    linarith

/-- The map is continuous off the centre, also in the hole. -/
theorem continuousAt_pinch {a z : ℂ} (hz : z ≠ a) : ContinuousAt (pinch a) z := by
  have : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  show ContinuousAt (fun z => a + (z - a) * (shrinkFactor ‖z - a‖ : ℂ)) z
  unfold shrinkFactor
  fun_prop (disch := assumption)

/-- The open pair of pants as the plane without two points: the two holes shrink to points and
the disc of radius `2` is stretched to the plane. -/
def puncture : OpenPartialHomeomorph ℂ ℂ :=
  ((pinch 1).trans (pinch (-1))).trans (OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm

theorem puncture_apply (z : ℂ) :
    puncture z = (OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm (pinch (-1) (pinch 1 z)) := rfl

/-- The open discs of radius `1` about two opposite points of the unit circle are disjoint and lie
in the disc of radius `2`. -/
theorem one_lt_norm_sub_neg {a z : ℂ} (ha : ‖a‖ = 1) (h : ‖z - a‖ < 1) :
    1 < ‖z - -a‖ ∧ ‖z‖ < 2 := by
  have h1 : ‖(2 : ℂ) * a‖ ≤ ‖z - -a‖ + ‖z - a‖ := by
    rw [show 2 * a = (z - -a) - (z - a) by ring]
    exact norm_sub_le _ _
  have h2 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
  rw [norm_mul, Complex.norm_ofNat, ha] at h1
  rw [ha] at h2
  constructor <;> linarith

theorem puncture_source : puncture.source = openHoledDisc 2 pantsHoles := by
  ext z
  have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have key : z ∈ puncture.source ↔ (1 / 2 < ‖z - 1‖ ∧ 1 / 2 < ‖pinch 1 z - -1‖) ∧
      ‖pinch (-1) (pinch 1 z)‖ < 2 := by
    simp only [puncture, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.univBall_target _ two_pos, mem_inter_iff, mem_preimage,
      mem_ball_zero_iff]
    simp [pinch, dist_eq_norm]
  rw [key, mem_openHoledDisc_pants, ← sub_neg_eq_add]
  rcases lt_or_ge ‖z - 1‖ 1 with h | h
  · obtain ⟨h2, h3⟩ := one_lt_norm_sub_neg norm_one h
    constructor
    · rintro ⟨⟨h4, -⟩, -⟩
      exact ⟨h3, by linarith, h4⟩
    · rintro ⟨-, -, h4⟩
      obtain ⟨h5, h6⟩ := one_lt_norm_sub_neg norm_one (norm_pinch_lt h4.le h)
      exact ⟨⟨h4, by linarith⟩, by rwa [(pinch_of_le h5.le).1]⟩
  · rw [(pinch_of_le h).1]
    rcases lt_or_ge ‖z - -1‖ 1 with h' | h'
    · have h3 := (one_lt_norm_sub_neg h1 h').2
      constructor
      · rintro ⟨⟨-, h4⟩, -⟩
        exact ⟨h3, h4, by linarith⟩
      · rintro ⟨-, h4, -⟩
        exact ⟨⟨by linarith, h4⟩, (one_lt_norm_sub_neg h1 (norm_pinch_lt h4.le h')).2⟩
    · rw [(pinch_of_le h').1]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact ⟨h6, h5, h4⟩
      · rintro ⟨h4, h5, h6⟩
        exact ⟨⟨h6, h5⟩, h4⟩

/-- The lowest points of the holes go where their centres go. -/
theorem puncture_points :
    puncture leftPoint = (OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm (-1) ∧
      puncture rightPoint = (OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm 1 := by
  have key : ∀ a : ℂ, pinch a (a - Complex.I / 2) = a := by
    intro a
    have : ‖a - Complex.I / 2 - a‖ = 1 / 2 := by simp
    rw [pinch_apply, this]
    norm_num [shrinkFactor]
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) - -1‖ := by norm_num
  have h2 : (1 : ℝ) ≤ ‖leftPoint - 1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    norm_num [leftPoint]
  exact ⟨by rw [puncture_apply, (pinch_of_le h2).1, leftPoint, key],
    by rw [puncture_apply, rightPoint, key, (pinch_of_le h1).1]⟩

theorem puncture_target : puncture.target = {puncture leftPoint, puncture rightPoint}ᶜ := by
  set e := OpenPartialHomeomorph.univBall (0 : ℂ) 2 with he
  have hsrc : ∀ w, w ∈ e.source := fun w => by simp [he]
  have hs : ∀ {v : ℂ}, v ∈ ball (0 : ℂ) 2 → ∀ w, e w = v ↔ w = e.symm v := fun hv w =>
    ⟨fun h => h ▸ (e.left_inv (hsrc w)).symm, fun h => h ▸ e.right_inv
      (by rwa [he, OpenPartialHomeomorph.univBall_target _ two_pos])⟩
  ext w
  have h1 : (pinch (-1)).symm (e w) = 1 ↔ e w = 1 := by
    have h2 : (1 : ℝ) ≤ ‖(1 : ℂ) - -1‖ := by norm_num
    rcases lt_or_ge ‖e w - -1‖ 1 with h | h
    · have h3 := norm_pinch_symm_lt h
      exact ⟨fun h' => absurd h3 (by rwa [h', not_lt]), fun h' => absurd h (by rwa [h', not_lt])⟩
    · rw [(pinch_of_le h).2]
  have key : w ∈ puncture.target ↔ ¬ e w = -1 ∧ ¬ (pinch (-1)).symm (e w) = 1 := by
    simp only [puncture, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, ← he, mem_inter_iff, hsrc, true_and, mem_preimage]
    rfl
  rw [key, h1, hs (by simp), hs (by simp), puncture_points.1, puncture_points.2]
  simp [not_or, ← he]

/-- The map is injective also with the lowest points of the holes added. -/
theorem injOn_puncture :
    InjOn puncture (openHoledDisc 2 pantsHoles ∪ {leftPoint, rightPoint}) := by
  have hne : puncture leftPoint ≠ puncture rightPoint := by
    rw [puncture_points.1, puncture_points.2]
    have hsrc : ∀ a : ℂ, ‖a‖ = 1 → a ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm.source :=
      fun a ha => by
        rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.univBall_target _ two_pos,
          mem_ball_zero_iff, ha]
        norm_num
    intro h
    have := (OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm.injOn (hsrc (-1) (by simp))
      (hsrc 1 norm_one) h
    norm_num at this
  have key : ∀ {z w}, z ∈ openHoledDisc 2 pantsHoles → w ∈ ({leftPoint, rightPoint} : Set ℂ) →
      puncture z ≠ puncture w := by
    intro z w hz hw h
    rw [← puncture_source] at hz
    have h1 := puncture.map_source hz
    rw [puncture_target, h] at h1
    rcases hw with rfl | rfl
    exacts [h1 (Or.inl rfl), h1 (Or.inr rfl)]
  rintro z (hz | hz) w (hw | hw) h
  · exact puncture.injOn (puncture_source ▸ hz) (puncture_source ▸ hw) h
  · exact absurd h (key hz hw)
  · exact absurd h.symm (key hw hz)
  · rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [rfl, absurd h hne, absurd h.symm hne, rfl]

/-- The open pair of pants and the lowest points of the holes lie in the open disc of radius `2` and
outside the open holes. -/
theorem norm_bounds {z : ℂ} (hz : z ∈ openHoledDisc 2 pantsHoles ∪ {leftPoint, rightPoint}) :
    1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z - -1‖ ∧ ‖z‖ < 2 := by
  have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have key : ∀ a : ℂ, ‖a - Complex.I / 2 - a‖ = 1 / 2 := fun a => by simp
  rcases hz with hz | rfl | rfl
  · rw [mem_openHoledDisc_pants, ← sub_neg_eq_add] at hz
    exact ⟨hz.2.2.le, hz.2.1.le, hz.1⟩
  · have h2 := one_lt_norm_sub_neg h1 (z := leftPoint) (by rw [leftPoint, key]; norm_num)
    exact ⟨by rw [neg_neg] at h2; linarith, (key (-1)).ge, h2.2⟩
  · have h2 := one_lt_norm_sub_neg norm_one (z := rightPoint) (by rw [rightPoint, key]; norm_num)
    exact ⟨(key 1).ge, by linarith, h2.2⟩

/-- The map is continuous also at the lowest points of the holes. -/
theorem continuousOn_puncture :
    ContinuousOn puncture (openHoledDisc 2 pantsHoles ∪ {leftPoint, rightPoint}) := by
  intro z hz
  obtain ⟨h1, h2, hz2⟩ := norm_bounds hz
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  have key : pinch 1 z ≠ -1 ∧ ‖pinch (-1) (pinch 1 z)‖ < 2 := by
    rcases lt_or_ge ‖z - 1‖ 1 with h | h
    · obtain ⟨h5, h6⟩ := one_lt_norm_sub_neg norm_one (norm_pinch_lt h1 h)
      exact ⟨fun h' => by rw [h'] at h5; norm_num at h5, by rwa [(pinch_of_le h5.le).1]⟩
    · rw [(pinch_of_le h).1]
      refine ⟨fun h' => by rw [h'] at h2; norm_num at h2, ?_⟩
      rcases lt_or_ge ‖z - -1‖ 1 with h' | h'
      · exact (one_lt_norm_sub_neg hn (norm_pinch_lt h2 h')).2
      · rwa [(pinch_of_le h').1]
  refine ContinuousAt.continuousWithinAt ?_
  have hz1 : z ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  exact ContinuousAt.comp (f := pinch (-1) ∘ pinch 1)
    ((OpenPartialHomeomorph.continuousOn_univBall_symm (0 : ℂ) 2).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 key.2)))
    (ContinuousAt.comp (continuousAt_pinch key.1) (continuousAt_pinch hz1))

/-- The lowest point of the outer circle goes to infinity. -/
theorem tendsto_puncture :
    Filter.Tendsto puncture (nhdsWithin outerPoint (ball 0 2)) (Filter.cocompact ℂ) := by
  set e := OpenPartialHomeomorph.univBall (0 : ℂ) 2 with he
  have hfar : ∀ a : ℂ, a = 1 ∨ a = -1 → ∀ᶠ z in nhdsWithin outerPoint (ball 0 2), 1 ≤ ‖z - a‖ := by
    intro a ha
    have hc : ContinuousAt (fun z : ℂ => ‖z - a‖) outerPoint := by fun_prop
    have h2 : |(outerPoint - a).im| = 2 := by rcases ha with rfl | rfl <;> norm_num [outerPoint]
    have h1 : 1 < ‖outerPoint - a‖ := by linarith [Complex.abs_im_le_norm (outerPoint - a)]
    exact ((hc.eventually (lt_mem_nhds h1)).mono fun z h => le_of_lt h).filter_mono
      nhdsWithin_le_nhds
  refine (Filter.hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  have hK' : IsCompact (e '' K) := hK.image (OpenPartialHomeomorph.continuous_univBall 0 2)
  have hout : outerPoint ∉ e '' K := by
    rintro ⟨w, -, hw⟩
    have h1 : e w ∈ e.target := e.map_source (by simp [he])
    rw [he, OpenPartialHomeomorph.univBall_target _ two_pos, ← he, hw] at h1
    simp [outerPoint] at h1
  filter_upwards [hfar 1 (Or.inl rfl), hfar (-1) (Or.inr rfl), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hK'.isClosed.isOpen_compl.mem_nhds hout)] with z h1 h2 h3 h4 h5
  rw [puncture_apply, (pinch_of_le h1).1, (pinch_of_le h2).1] at h5
  exact h4 ⟨_, h5, e.right_inv (by rwa [he, OpenPartialHomeomorph.univBall_target _ two_pos])⟩

end FurtherTheory.PantsTriangle
