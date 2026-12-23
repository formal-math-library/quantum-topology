/-
How often an arc between the holes of the pair of pants turns, before and after the half twist.
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.HoleWinding
import Canon.Lemmas.FurtherNotions.LegoGraph.PantsCharts

/-!
# The turns of a seam between the holes

From a point of the pair of pants one sees the centres of the two holes under an angle.  It is the
same at the lowest points of both holes, so along an arc from one to the other it grows by a whole
number of turns.  The half twist adds one turn or none.

## Main definition

* `FurtherNotions.LegoGraph.IsSeamTurn`: the number of turns of an arc.

## Main results

* `FurtherNotions.LegoGraph.eq_of_mem_seams`: a marking without curves has one number of turns.
* `FurtherNotions.LegoGraph.eq_add_ite`: the half twist adds one turn in charts which keep the outer
  circle and none in others.
* `FurtherNotions.LegoGraph.isSeamTurn_seam`, `isSeamTurn_halfTwist`: the standard seam does not turn,
  and its image under the half twist turns once.
-/

open scoped Manifold
open Metric Set Complex Surface Surface.Planar Surface.PantsModel
open BordismPresentation.SeamOrientation BordismPresentation.PantsParity ContinuousLog

noncomputable section

namespace FurtherNotions.LegoGraph

/-- The arc `A` of the standard pair of pants joins the lowest points of the two holes and makes `n`
turns: on the way from the left hole to the right one, the angle from the centre `1` to the centre
`-1`, as seen from the moving point, grows by `n` full turns. -/
def IsSeamTurn (A : Set Pants) (n : ℤ) : Prop :=
  lift leftPoint ∈ A ∧ lift rightPoint ∈ A ∧ ∃ θ : Pants → ℂ, ContinuousOn θ A ∧
    (∀ x ∈ A, (x : ℂ) + 1 = exp (θ x) * (x - 1)) ∧
      (θ (lift rightPoint) - θ (lift leftPoint)).im = 2 * Real.pi * n

/-- The number of turns is read off from any continuous logarithm along the arc. -/
theorem IsSeamTurn.im_eq {A : Set Pants} {n : ℤ} (h : IsSeamTurn A n) {ψ : ℂ → Pants} {s : Set ℂ}
    (hs : IsPreconnected s) (hψ : ContinuousOn ψ s) (hA : ψ '' s = A) {Λ : ℂ → ℂ}
    (hΛ : ContinuousOn Λ s) (he : ∀ z ∈ s, (ψ z : ℂ) + 1 = exp (Λ z) * (ψ z - 1)) {p q : ℂ}
    (hp : p ∈ s) (hq : q ∈ s) (hψp : ψ p = lift leftPoint) (hψq : ψ q = lift rightPoint) :
    (Λ q - Λ p).im = 2 * Real.pi * n := by
  obtain ⟨-, -, θ, hθ, hθe, hn⟩ := h
  have hm : MapsTo ψ s A := hA ▸ mapsTo_image ψ s
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq hs hΛ (hθ.comp hψ hm) (fun z hz =>
    mul_right_cancel₀ (ne_centre (ψ z)).2 ((he z hz).symm.trans (hθe _ (hm hz)))) hp
  rw [hk q hq, hk p hp, Function.comp_apply, Function.comp_apply, hψp, hψq, ← hn]
  congr 1
  ring

/-- A connected arc has one number of turns. -/
theorem IsSeamTurn.unique {A : Set Pants} {n n' : ℤ} (hA : IsPreconnected A) (h : IsSeamTurn A n)
    (h' : IsSeamTurn A n') : n = n' := by
  obtain ⟨hl, hr, θ, hθ, he, hn⟩ := h
  obtain ⟨-, -, θ', hθ', he', hn'⟩ := h'
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq hA hθ hθ' (fun x hx =>
    mul_right_cancel₀ (ne_centre x).2 ((he x hx).symm.trans (he' x hx))) hl
  rw [hk _ hr, hk _ hl, add_sub_add_right_eq_sub, hn'] at hn
  exact_mod_cast (mul_left_cancel₀ (by positivity) hn).symm

/-- A marking of the pair of pants without curves has one seam between the holes, and one number of
turns. -/
theorem eq_of_mem_seams {M : Marking eSurface} (hM : M.curves = ∅) {A A' : Set Pants}
    (hA : A ∈ M.seams) (hA' : A' ∈ M.seams) {n n' : ℤ} (h : IsSeamTurn A n)
    (h' : IsSeamTurn A' n') : n = n' := by
  obtain ⟨φ, T, hφ, hT, hs⟩ := exists_seams hM
  obtain ⟨s, hsT, rfl⟩ := hs.subset hA
  obtain ⟨s', hsT', rfl⟩ := hs.subset hA'
  have hi : ∀ {z w x}, z ∈ s → w ∈ s' → φ z = x → φ w = x → z = w := fun hz hw e e' =>
    (chart_plane hφ).2.1 (range_corner ▸ seam_subset hT hsT hz)
      (range_corner ▸ seam_subset hT hsT' hw) (congrArg Subtype.val (e.trans e'.symm))
  obtain ⟨⟨z, hz, ez⟩, ⟨w, hw, ew⟩, -⟩ := id h
  obtain ⟨⟨z', hz', ez'⟩, ⟨w', hw', ew'⟩, -⟩ := id h'
  obtain rfl := hi hz hz' ez ez'
  obtain rfl := hi hw hw' ew ew'
  have hne : z ≠ w := by
    rintro rfl
    have := congrArg Complex.re (injOn_lift (vertex_mem (by simp)) (vertex_mem (by simp))
      (ez.symm.trans ew))
    norm_num [leftPoint, rightPoint] at this
  obtain ⟨A, B, C, ⟨α, hα, rfl, -⟩, ⟨β, hβ, rfl, -⟩, ⟨γ, hγ, rfl, -⟩, hAB, hAC, hBC, rfl⟩ := id hT
  have hmeet : ∀ {B C : Set ℂ} {p : ℂ}, B ∩ C = {p} → z ∈ B → z ∈ C → w ∈ B → w ∈ C → False :=
    fun e h1 h2 h3 h4 => hne ((e.subset ⟨h1, h2⟩).trans (e.subset ⟨h3, h4⟩).symm)
  obtain rfl : s = s' := by
    rcases hsT with rfl | rfl | rfl <;> rcases hsT' with rfl | rfl | rfl <;> grind
  refine h.unique (IsPreconnected.image ?_ φ (hφ.1.mono ?_)) h'
  · rcases hsT with rfl | rfl | rfl
    exacts [isPreconnected_range hα.continuous, isPreconnected_range hβ.continuous,
      isPreconnected_range hγ.continuous]
  · exact carrier_eq ▸ (seams_subset hT hsT).1

/-- A point below the real axis turned by at most a half turn avoids the negative reals. -/
theorem mul_exp_mem_slitPlane {w : ℂ} (hw : w.im < 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    w * exp ((θ : ℂ) * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  simp [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at hre him
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  rcases hs.lt_or_eq with hs | hs
  · have e : (w.re * Real.cos θ - w.im * Real.sin θ) * -w.im =
        (w.re ^ 2 + w.im ^ 2) * Real.sin θ := by linear_combination (-w.re) * him
    nlinarith [mul_pos hs (mul_pos (neg_pos.2 hw) (neg_pos.2 hw)),
      mul_nonneg (sub_nonneg.2 hre) (neg_nonneg.2 hw.le), mul_nonneg (sq_nonneg w.re) hs.le]
  · rw [← hs] at him
    rcases mul_eq_zero.1 (by linarith : w.im * Real.cos θ = 0) with e | e
    · exact hw.ne e
    · have := Real.sin_sq_add_cos_sq θ
      rw [e, ← hs] at this
      norm_num at this

/-- A point off the negative reals stays so when it moves to the right. -/
theorem add_mem_slitPlane {u : ℂ} (hu : u ∈ slitPlane) {c : ℝ} (hc : 0 ≤ c) :
    u + c ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hu ⊢
  simp
  rcases hu with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr h

/-- The half twist carries no point below the real axis to the real axis left of `-1`, and at most
points near the right hole to the real axis left of `1`. -/
theorem halfTwist_lower {z : ℂ} (hz : z.im < 0) :
    halfTwist z + 1 ∈ slitPlane ∧ (3 / 5 ≤ ‖z - 1‖ → halfTwist z - 1 ∈ slitPlane) := by
  have hpi := Real.pi_pos
  have hprof : ∀ r s x, profile r s x ∈ Icc (0 : ℝ) 1 := fun r s x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  -- a turn by `-π` in a collar followed by the rotation
  have hexp : ∀ p : ℝ, -exp ((-Real.pi * p : ℝ) * I) = exp ((Real.pi * (1 - p) : ℝ) * I) :=
    fun p => by
      rw [show ((Real.pi * (1 - p) : ℝ) : ℂ) * I =
        (Real.pi : ℂ) * I + ((-Real.pi * p : ℝ) : ℂ) * I by push_cast; ring, exp_add, exp_pi_mul_I]
      ring
  have hdist : ∀ w : ℂ, 2 ≤ ‖w - 1‖ + ‖w - -1‖ ∧ ‖w‖ ≤ ‖w - 1‖ + 1 ∧ ‖w‖ ≤ ‖w - -1‖ + 1 := by
    intro w
    have h1 := norm_sub_le (w - -1) (w - 1)
    have h2 := norm_add_le (w - 1) 1
    have h3 := norm_add_le (w - -1) (-1)
    rw [show w - -1 - (w - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h1
    rw [sub_add_cancel, norm_one] at h2
    rw [sub_add_cancel, norm_neg, norm_one] at h3
    exact ⟨by linarith, h2, h3⟩
  simp only [halfTwist, Function.comp_apply]
  rcases lt_or_ge ‖z - 1‖ (3 / 5) with h1 | h1
  · have hn := norm_turn_sub 1 (-Real.pi) (1 / 2) (3 / 5) z
    obtain ⟨d1, d2, -⟩ := hdist (turn 1 (-Real.pi) (1 / 2) (3 / 5) z)
    rw [turn_of_ge (a := -1) (by norm_num) (by linarith), turn_pi_of_le (by linarith)]
    refine ⟨?_, fun h => absurd h1 h.not_gt⟩
    obtain ⟨p0, p1⟩ := hprof (1 / 2) (3 / 5) ‖z - 1‖
    rw [show -turn 1 (-Real.pi) (1 / 2) (3 / 5) z + 1 = (z - 1) *
      -exp ((-Real.pi * profile (1 / 2) (3 / 5) ‖z - 1‖ : ℝ) * I) by rw [turn]; ring, hexp]
    exact mul_exp_mem_slitPlane (by simpa using hz) (mul_nonneg hpi.le (by linarith)) (by nlinarith)
  rw [turn_of_ge (a := 1) (by norm_num) h1]
  rcases lt_or_ge ‖z - -1‖ (3 / 5) with h2 | h2
  · have hn := norm_turn_sub (-1) (-Real.pi) (1 / 2) (3 / 5) z
    obtain ⟨-, -, d3⟩ := hdist (turn (-1) (-Real.pi) (1 / 2) (3 / 5) z)
    rw [turn_pi_of_le (by linarith)]
    obtain ⟨p0, p1⟩ := hprof (1 / 2) (3 / 5) ‖z - -1‖
    have key : -turn (-1) (-Real.pi) (1 / 2) (3 / 5) z - 1 ∈ slitPlane := by
      rw [show -turn (-1) (-Real.pi) (1 / 2) (3 / 5) z - 1 =
        (z - -1) * -exp ((-Real.pi * profile (1 / 2) (3 / 5) ‖z - -1‖ : ℝ) * I) by
          rw [turn]; ring, hexp]
      exact mul_exp_mem_slitPlane (by simpa using hz) (mul_nonneg hpi.le (by linarith))
        (by nlinarith)
    refine ⟨?_, fun _ => key⟩
    have := add_mem_slitPlane key zero_le_two
    rwa [show -turn (-1) (-Real.pi) (1 / 2) (3 / 5) z - 1 + ((2 : ℝ) : ℂ) =
      -turn (-1) (-Real.pi) (1 / 2) (3 / 5) z + 1 by push_cast; ring] at this
  · rw [turn_of_ge (a := -1) (by norm_num) h2]
    obtain ⟨p0, p1⟩ := hprof (8 / 5) 2 ‖z - 0‖
    have hv : turn 0 Real.pi (8 / 5) 2 z ∈ slitPlane := by
      rw [turn, zero_add, sub_zero]
      rw [sub_zero] at p0 p1
      exact mul_exp_mem_slitPlane hz (by positivity) (by nlinarith)
    refine ⟨by simpa using add_mem_slitPlane hv zero_le_one, fun _ => ?_⟩
    have hn := norm_turn_sub 0 Real.pi (8 / 5) 2 z
    rw [sub_zero, sub_zero] at hn
    by_contra h
    rw [mem_slitPlane_iff] at h hv
    push Not at h
    simp at h
    have hpos := hv.resolve_right (not_not.2 h.2)
    have hle : ‖turn 0 Real.pi (8 / 5) 2 z‖ ≤ 1 := by
      rw [← Complex.abs_re_eq_norm.2 h.2, abs_of_pos hpos]
      exact h.1
    have e := h.2
    rw [turn_pi_of_le (by linarith), neg_im] at e
    linarith

variable {φ : ℂ → Pants}

/-- Points of the standard seams lie below the real axis. -/
theorem im_neg_of_mem {s : Set ℂ} (hs : s ∈ standardSeams) {z : ℂ} (hz : z ∈ s) : z.im < 0 := by
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz <;>
    simp [leftPoint, rightPoint, outerPoint] <;> linarith

/-- Points of the standard seams are not on the real axis to the left of a centre. -/
theorem mem_slitPlane_of_mem {s : Set ℂ} (hs : s ∈ standardSeams) {z : ℂ} (hz : z ∈ s) :
    z + 1 ∈ slitPlane ∧ z - 1 ∈ slitPlane :=
  ⟨.inr (by simpa using (im_neg_of_mem hs hz).ne), .inr (by simpa using (im_neg_of_mem hs hz).ne)⟩

/-- In a chart `φ` the turns of a seam and of the image of a seam under the half twist compare by a
logarithm `L` along the latter.  The chart enters only by the number `b` of turns about the right
hole. -/
theorem turn_sub {a b : ℤ} {F : ℂ → ℂ} (hc : ContinuousOn φ pants.carrier)
    (hF : ContinuousOn F pants.carrier) (hD : ∀ z ∈ pants.carrier,
      (φ z : ℂ) + 1 = (z + 1) ^ a * (z - 1) ^ b * exp (F z) * (φ z - 1))
    {s s' : Set ℂ} (hs : s ∈ standardSeams) (hs' : s' ∈ standardSeams) {n n' : ℤ}
    (hn : IsSeamTurn (φ '' s) n) (hn' : IsSeamTurn (φ '' (halfTwist '' s')) n') {p q p' q' : ℂ}
    (hp : p ∈ s) (hq : q ∈ s) (hp' : p' ∈ s') (hq' : q' ∈ s') (hpp : halfTwist p' = p)
    (hqq : halfTwist q' = q) (hφp : φ p = lift leftPoint) (hφq : φ q = lift rightPoint)
    {L : ℂ → ℂ} (hL : ContinuousOn L s') (he : ∀ z ∈ s', halfTwist z - 1 = exp (L z)) :
    b * (L q' - L p' - log (q - 1) + log (p - 1)).im = 2 * Real.pi * (n' - n) := by
  have hpre : ∀ {t : Set ℂ}, t ∈ standardSeams → IsPreconnected t := by
    rintro _ (rfl | rfl | rfl) <;> exact (convex_segment _ _).isPreconnected
  have hsub := (seams_subset isPantsSeams_standardSeams hs).1
  have hsub' : MapsTo halfTwist s' pants.carrier := mapsTo_iff_image_subset.2
    (seams_subset isPantsSeams_standardSeams.halfTwist (mem_image_of_mem _ hs')).1
  have hh : Continuous halfTwist := halfTwistHomeo.continuous
  have hslit : ∀ z ∈ s, z + 1 ∈ slitPlane ∧ z - 1 ∈ slitPlane := fun z => mem_slitPlane_of_mem hs
  have hslit' : ∀ z ∈ s', halfTwist z + 1 ∈ slitPlane := fun z hz =>
    (halfTwist_lower (im_neg_of_mem hs' hz)).1
  have h1 := hn.im_eq (hpre hs) (hc.mono hsub) rfl
    (Λ := fun z => a * log (z + 1) + b * log (z - 1) + F z)
    (((continuousOn_const.mul ((continuousOn_id.add continuousOn_const).clog
      fun z hz => (hslit z hz).1)).add (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).clog fun z hz => (hslit z hz).2))).add
          (hF.mono hsub)) (fun z hz => by
      rw [hD z (hsub hz), exp_add, exp_add, exp_int_mul, exp_int_mul,
        exp_log (slitPlane_ne_zero (hslit z hz).1), exp_log (slitPlane_ne_zero (hslit z hz).2)])
    hp hq hφp hφq
  have h2 := hn'.im_eq (hpre hs') (hc.comp hh.continuousOn hsub') (image_comp φ halfTwist s')
    (Λ := fun z => a * log (halfTwist z + 1) + b * L z + F (halfTwist z))
    (((continuousOn_const.mul ((hh.continuousOn.add continuousOn_const).clog hslit')).add
      (continuousOn_const.mul hL)).add (hF.comp hh.continuousOn hsub')) (fun z hz => by
      rw [Function.comp_apply, hD _ (hsub' hz), exp_add, exp_add, exp_int_mul, exp_int_mul,
        exp_log (slitPlane_ne_zero (hslit' z hz)), he z hz])
    hp' hq' (by rw [Function.comp_apply, hpp, hφp]) (by rw [Function.comp_apply, hqq, hφq])
  rw [mul_sub, ← h2, ← h1, ← sub_im, hpp, hqq]
  rw [show (b : ℝ) * (L q' - L p' - log (q - 1) + log (p - 1)).im =
    ((b : ℂ) * (L q' - L p' - log (q - 1) + log (p - 1))).im by simp]
  congr 1
  ring

/-- A continuous logarithm of the half twist about the right centre, along the standard seam between
the holes, differs at the ends from that of the identity by a full turn. -/
theorem exists_log_halfTwist : ∃ L : ℂ → ℂ, ContinuousOn L (segment ℝ leftPoint rightPoint) ∧
    (∀ z ∈ segment ℝ leftPoint rightPoint, halfTwist z - 1 = exp (L z)) ∧
      (L leftPoint - L rightPoint - log (rightPoint - 1) + log (leftPoint - 1)).im =
        -(2 * Real.pi) := by
  have hseg : ∀ z ∈ segment ℝ leftPoint rightPoint, ∃ t ∈ Icc (0 : ℝ) 1,
      z = seamPoint t ∧ (z.re + 1) / 2 = t := fun z hz => by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine ⟨t, ht, rfl, ?_⟩
    change ((seamPoint t).re + 1) / 2 = t
    rw [seamPoint_re]
    ring
  refine ⟨fun z => logTwisted ((z.re + 1) / 2) + Real.pi * I, ?_, fun z hz => ?_, ?_⟩
  · refine (continuousOn_logTwisted.comp (by fun_prop) fun z hz => ?_).add continuousOn_const
    obtain ⟨t, ht, -, e⟩ := hseg z hz
    exact e ▸ ht
  · obtain ⟨t, ht, hz', e⟩ := hseg z hz
    beta_reduce
    rw [e, exp_add, exp_logTwisted ht, exp_pi_mul_I, hz']
    ring
  · have h1 : (leftPoint.re + 1) / 2 = 0 := by simp [leftPoint]
    have h2 : (rightPoint.re + 1) / 2 = 1 := by simp [rightPoint]
    have hp : profile (1 / 2) (3 / 5) ‖leftPoint + 1‖ = 1 := profile_eq_one (by norm_num) (by
      rw [show leftPoint + 1 = -(I / 2) by rw [leftPoint]; ring]
      simp)
    beta_reduce
    rw [h1, h2, logTwisted, logTwisted, if_pos (by norm_num), if_neg (by norm_num),
      show seamPoint 1 = rightPoint by simp [seamPoint],
      show seamPoint 0 = leftPoint by simp [seamPoint], hp, turn_negPi_of_le (by simp [rightPoint])]
    rw [show 2 * 1 - rightPoint + 1 = 2 + I / 2 by rw [rightPoint]; ring,
      show leftPoint - 1 = -(2 + I / 2) by rw [leftPoint]; ring,
      show rightPoint - 1 = leftPoint + 1 by rw [rightPoint, leftPoint]; ring]
    simp only [add_im, sub_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos (x := 2 + I / 2) (by simp)]
    simp
    ring

open Classical in
/-- **A half twist turns the seam between the holes.**  A chart of the pair of pants carries some
standard seam, and the image of some standard seam under the half twist, to arcs between the lowest
points of the holes.  The second arc turns once more than the first if the chart keeps the outer
circle, and as often as the first if not. -/
theorem eq_add_ite
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) {s s' : Set ℂ}
    (hs : s ∈ standardSeams) (hs' : s' ∈ standardSeams) {n n' : ℤ} (hn : IsSeamTurn (φ '' s) n)
    (hn' : IsSeamTurn (φ '' (halfTwist '' s')) n') :
    n' = n + if φ outerPoint = lift outerPoint then 1 else 0 := by
  obtain ⟨hc, hi, hori, π, hπ⟩ := chart_plane hφ
  have hφc : ContinuousOn φ pants.carrier := hφ.1.mono carrier_eq.subset
  replace hc := hc.mono carrier_eq.subset
  -- the ends of the arcs
  have hcorner : ∀ k, φ (corner (π.symm k)) = lift (corner k) := fun k => by
    refine Subtype.ext ?_
    rw [hπ, Equiv.apply_symm_apply, val_lift (vertices_subset (range_corner ▸ mem_range_self k)).1]
  have hsub : ∀ {t : Set ℂ}, t ∈ standardSeams → t ⊆ openHoledDisc 2 pantsHoles ∪ range corner :=
    fun ht => range_corner ▸ seam_subset isPantsSeams_standardSeams ht
  have hinj : ∀ {z : ℂ} {k : Fin 3}, z ∈ openHoledDisc 2 pantsHoles ∪ range corner →
      φ z = lift (corner k) → z = corner (π.symm k) := fun {z k} hz e =>
    hi hz (.inr (mem_range_self _)) (congrArg Subtype.val (e.trans (hcorner k).symm))
  have hmem : ∀ k, lift (corner k) ∈ φ '' s → corner (π.symm k) ∈ s := by
    rintro k ⟨z, hz, e⟩
    exact hinj (hsub hs hz) e ▸ hz
  have hmem' : ∀ k, lift (corner k) ∈ φ '' (halfTwist '' s') →
      corner (Equiv.swap 0 2 (π.symm k)) ∈ s' := by
    rintro k ⟨_, ⟨z, hz, rfl⟩, e⟩
    have hz' : halfTwist z ∈ openHoledDisc 2 pantsHoles ∪ range corner := by
      rcases hsub hs' hz with h | ⟨l, rfl⟩
      · exact .inl (halfTwist_mem_iff.2 h)
      · exact .inr ⟨_, (halfTwist_corner l).symm⟩
    have h := hinj hz' e
    rw [← Equiv.swap_apply_self 0 2 (π.symm k), ← halfTwist_corner] at h
    exact halfTwistHomeo.injective h ▸ hz
  obtain ⟨a, b, F, hF, he⟩ := exists_exponents
    (f := fun z => ((φ z : ℂ) + 1) / ((φ z : ℂ) - 1))
    ((hc.add continuousOn_const).div (hc.sub continuousOn_const) fun z _ => (ne_centre _).2)
    fun z _ => div_ne_zero (ne_centre _).1 (ne_centre _).2
  obtain ⟨m, rfl⟩ := range_edge.symm.subset hs'
  have hm : m = Equiv.swap 0 2 (π.symm 1) := by
    have third : ∀ x y z m : Fin 3, x ≠ y → x ≠ z → y ≠ z → x ≠ m → y ≠ m → z = m := by decide
    have hne : ∀ {x y : Fin 3}, x ≠ y →
        Equiv.swap 0 2 (π.symm x) ≠ Equiv.swap 0 2 (π.symm y) := fun h =>
      (Equiv.injective _).ne (π.symm.injective.ne h)
    exact (third _ _ _ _ (hne (by decide : (0 : Fin 3) ≠ 2)) (hne (by decide)) (hne (by decide))
      (corner_mem_edge_iff.1 (hmem' 0 hn'.1)) (corner_mem_edge_iff.1 (hmem' 2 hn'.2.1))).symm
  have key := fun L => @turn_sub φ a b F hφc hF
    (fun z hz => (div_eq_iff (ne_centre _).2).1 (he z hz)) s _ hs hs' n n' hn hn' _ _ _ _
    (hmem 0 hn.1) (hmem 2 hn.2.1) (hmem' 0 hn'.1) (hmem' 2 hn'.2.1)
    (by rw [halfTwist_corner]; simp) (by rw [halfTwist_corner]; simp) (hcorner 0) (hcorner 2) L
  have hfin : 2 * Real.pi * ((n' : ℝ) - n) = 0 → n' = n := fun h => by
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by positivity))
  have hR : sphere (1 : ℂ) (1 / 2) ⊆ pants.carrier := by
    simpa [pants] using pants.sphere_subset_carrier 2
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hiff : φ outerPoint = lift outerPoint ↔ π.symm 1 = 1 := by
    refine ⟨fun e => π.symm_apply_eq.2 (corner_injective ((hπ 1).symm.trans ?_)).symm,
      fun e => by have := hcorner 1; rwa [e] at this⟩
    exact (congrArg Subtype.val e).trans (val_lift (vertices_subset (by simp [vertices_eq])).1)
  simp only [hiff]
  rcases h3 (π.symm 1) with hk | hk | hk
  · -- the left hole goes to the outer circle
    have hs₂ : ∀ z ∈ edge m, halfTwist z - 1 ∈ slitPlane := fun z hz => by
      refine (halfTwist_lower (im_neg_of_mem hs' hz)).2 ?_
      rw [hm, hk] at hz
      obtain ⟨x, y, hx, -, -, rfl⟩ := hz
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp [Equiv.swap_apply_left, corner, leftPoint, outerPoint]
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h := key (fun z => log (halfTwist z - 1)) ((halfTwistHomeo.continuous.continuousOn.sub
      continuousOn_const).clog hs₂) fun z hz => (exp_log (slitPlane_ne_zero (hs₂ z hz))).symm
    simp only [halfTwist_corner, Equiv.swap_apply_self] at h
    rw [sub_sub_cancel_left, neg_add_cancel, zero_im, mul_zero] at h
    rw [hk, if_neg (by decide), add_zero]
    exact hfin h.symm
  · -- the outer circle stays
    have hout : MapsTo (fun z => (φ z : ℂ)) (sphere 0 2) (sphere 0 2) :=
      mapsTo_circle hφ (k := 1) (j := 1) (by rw [hπ, ← hk, π.apply_symm_apply, hk])
    obtain ⟨L, hL, hL', hL''⟩ := exists_log_halfTwist
    have hedge : edge m = segment ℝ leftPoint rightPoint := by
      rw [hm, hk, segment_symm]
      rfl
    rw [← hedge] at hL hL'
    have h0 : (0 : ℂ) ∈ pants.inner := by
      rw [inner_eq, mem_openHoledDisc_pants]
      norm_num
    have h0c := pants.inner_subset_carrier h0
    have hlog := fun (c : ℂ) (hcc : c = 1 ∨ c = -1) hl hr =>
      hasLogOn_hole (g := fun z => (φ z : ℂ)) (c := c) hc ((mem_inner_iff hφ h0c).2 h0)
        (fun z hz hz0 e => hz0 (hi (.inl (inner_eq.subset ((mem_inner_iff hφ hz).1
          (e ▸ (mem_inner_iff hφ h0c).2 h0)))) (.inl (inner_eq.subset h0)) e))
        (hori 0 (inner_eq.subset h0)) hout hcc (fun z _ e => by
          obtain ⟨h1, h2⟩ := ne_centre (φ z)
          rcases hcc with rfl | rfl
          · exact h2 (sub_eq_zero.2 e)
          · exact h1 (by rw [e]; ring)) hl hr
    have h02 : ∀ σ : Equiv.Perm (Fin 3), σ 1 = 1 → σ 0 = 0 ∧ σ 2 = 2 ∨ σ 0 = 2 ∧ σ 2 = 0 := by
      decide
    have hne : ∀ z ∈ sphere (1 : ℂ) (1 / 2), z - 1 ≠ 0 := fun z hz => (ne_centre ⟨z, hR hz⟩).2
    have h := key L hL hL'
    rw [if_pos hk]
    suffices 2 * Real.pi * (n' - n : ℝ) = 2 * Real.pi by
      have := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (this.trans (mul_one _).symm)
      exact_mod_cast eq_add_of_sub_eq' this
    rw [← h]
    rcases h02 π.symm hk with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · have hr : MapsTo (fun z => (φ z : ℂ)) (sphere 1 (1 / 2)) (sphere 1 (1 / 2)) :=
        mapsTo_circle hφ (j := 2) (k := 2) (by rw [hπ, ← e2, π.apply_symm_apply, e2])
      have h1 := hlog 1 (.inl rfl) (mapsTo_circle hφ (j := 0) (k := 0) (by
        rw [hπ, ← e0, π.apply_symm_apply, e0])) hr
      have h2 : HasLogOn (fun z => (φ z : ℂ) + 1) (sphere 1 (1 / 2)) := by
        simpa using (hasLogOn_sub (c := 1) (w := -1) (r := 1 / 2) (by
          simp [dist_eq_norm]; norm_num)).comp (hc.mono hR)
            fun z hz => sphere_subset_closedBall (hr hz)
      have hb : b + 1 = 0 := exponent_right (a := a) (by
        refine ((h2.div h1).div (hasLogOn_exp (hF.mono hR))).congr fun z hz => ?_
        rw [zpow_add_one₀ (hne z hz), div_div_eq_mul_div, mul_div_right_comm, he z (hR hz)]
        field_simp)
      rw [e0, e2, show b = -1 by omega]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      change ((-1 : ℤ) : ℝ) * (L leftPoint - L rightPoint - log (rightPoint - 1) +
        log (leftPoint - 1)).im = _
      rw [hL'']
      push_cast
      ring
    · have hr : MapsTo (fun z => (φ z : ℂ)) (sphere 1 (1 / 2)) (sphere (-1) (1 / 2)) :=
        mapsTo_circle hφ (j := 2) (k := 0) (by rw [hπ, ← e0, π.apply_symm_apply])
      have h1 := hlog (-1) (.inr rfl) (by
        rw [neg_neg]
        exact mapsTo_circle hφ (j := 0) (k := 2) (by rw [hπ, ← e2, π.apply_symm_apply])) hr
      have h2 : HasLogOn (fun z => (φ z : ℂ) - 1) (sphere 1 (1 / 2)) :=
        (hasLogOn_sub (c := -1) (w := 1) (r := 1 / 2) (by
          simp [dist_eq_norm]; norm_num)).comp (hc.mono hR)
            fun z hz => sphere_subset_closedBall (hr hz)
      have hb : b - 1 = 0 := exponent_right (a := a) (by
        refine ((h1.div h2).div (hasLogOn_exp (hF.mono hR))).congr fun z hz => ?_
        rw [zpow_sub_one₀ (hne z hz), sub_neg_eq_add, div_right_comm _ (z - 1), he z (hR hz)]
        field_simp)
      rw [e0, e2, show b = 1 by omega]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      change ((1 : ℤ) : ℝ) * (L rightPoint - L leftPoint - log (leftPoint - 1) +
        log (rightPoint - 1)).im = _
      rw [show L rightPoint - L leftPoint - log (leftPoint - 1) + log (rightPoint - 1) =
        -(L leftPoint - L rightPoint - log (rightPoint - 1) + log (leftPoint - 1)) by ring, neg_im,
        hL'']
      simp
  · -- the right hole goes to the outer circle
    have hout : MapsTo (fun z => (φ z : ℂ)) (sphere 1 (1 / 2)) (sphere 0 2) :=
      mapsTo_circle hφ (k := 1) (j := 2) (by rw [hπ, ← hk, π.apply_symm_apply])
    have hb : b = 0 := exponent_right (a := a) (by
      have h := (hasLogOn_div_sphere (a := -1) (b := 1) (r := 2) (by simp) (by simp)).comp
        (hc.mono hR) hout
      refine (h.div (hasLogOn_exp (hF.mono hR))).congr fun z hz => ?_
      rw [sub_neg_eq_add, he z (hR hz), mul_div_cancel_right₀ _ (exp_ne_zero _)])
    obtain ⟨L, hL, hL'⟩ : HasLogOn (fun z => halfTwist z - 1) (edge m) := by
      refine hasLogOn_of_isCompact_convex ?_ (convex_segment _ _)
        (halfTwistHomeo.continuous.sub continuous_const).continuousOn fun z hz => (ne_centre
          ⟨halfTwist z, (seams_subset isPantsSeams_standardSeams.halfTwist
            (mem_image_of_mem _ hs')).1 (mem_image_of_mem _ hz)⟩).2
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have h := key L hL hL'
    rw [hb, Int.cast_zero, zero_mul] at h
    rw [hk, if_neg (by decide), add_zero]
    exact hfin h.symm

/-- The arc turns as often as before or once more. -/
theorem eq_or_eq_add_one
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) {s s' : Set ℂ}
    (hs : s ∈ standardSeams) (hs' : s' ∈ standardSeams) {n n' : ℤ} (hn : IsSeamTurn (φ '' s) n)
    (hn' : IsSeamTurn (φ '' (halfTwist '' s')) n') : n' = n ∨ n' = n + 1 := by
  have h := eq_add_ite hφ hs hs' hn hn'
  split_ifs at h <;> simp [h]

/-- A logarithm along the standard seam says how often its image under a homeomorphism turns. -/
theorem isSeamTurn_of_log {h : ℂ ≃ₜ ℂ} (hh : h '' segment ℝ leftPoint rightPoint ⊆ pants.carrier)
    {Λ : ℂ → ℂ} (hΛ : ContinuousOn Λ (segment ℝ leftPoint rightPoint))
    (he : ∀ z ∈ segment ℝ leftPoint rightPoint, h z + 1 = exp (Λ z) * (h z - 1)) {p q : ℂ}
    (hp : p ∈ segment ℝ leftPoint rightPoint) (hq : q ∈ segment ℝ leftPoint rightPoint)
    (hhp : h p = leftPoint) (hhq : h q = rightPoint) {n : ℤ}
    (hn : (Λ q - Λ p).im = 2 * Real.pi * n) :
    IsSeamTurn (lift '' (h '' segment ℝ leftPoint rightPoint)) n := by
  refine ⟨mem_image_of_mem _ ⟨p, hp, hhp⟩, mem_image_of_mem _ ⟨q, hq, hhq⟩,
    fun x => Λ (h.symm x), ?_, ?_, ?_⟩
  · refine hΛ.comp (h.symm.continuous.comp continuous_subtype_val).continuousOn ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    beta_reduce
    rwa [val_lift (hh (mem_image_of_mem h hz)), h.symm_apply_apply]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    beta_reduce
    rw [val_lift (hh (mem_image_of_mem h hz)), h.symm_apply_apply, he z hz]
  · beta_reduce
    rw [← hhp, ← hhq, val_lift (hh (mem_image_of_mem h hp)), val_lift (hh (mem_image_of_mem h hq)),
      h.symm_apply_apply, h.symm_apply_apply, hn]

/-- The lowest points of both holes see the centres of the holes under one angle. -/
theorem im_log_ends : (log (rightPoint + 1) - log (rightPoint - 1) -
    (log (leftPoint + 1) - log (leftPoint - 1))).im = 0 := by
  have h1 : rightPoint + 1 = starRingEnd ℂ (2 + I / 2) := by
    simp [rightPoint, map_ofNat]
    ring
  have h2 : arg (2 + I / 2) ≠ Real.pi := fun h => by
    have := (arg_eq_pi_iff.1 h).2
    simp at this
  have h3 : leftPoint + 1 = ((1 / 2 : ℝ) : ℂ) * -I := by
    rw [leftPoint]
    push_cast
    ring
  rw [show rightPoint - 1 = leftPoint + 1 by rw [rightPoint, leftPoint]; ring,
    show leftPoint - 1 = -(2 + I / 2) by rw [leftPoint]; ring, h1, h3, log_conj _ h2]
  simp only [sub_im, conj_im, log_im, arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 2), arg_neg_I,
    arg_neg_eq_arg_sub_pi_of_im_pos (x := 2 + I / 2) (by simp)]
  ring

/-- The standard seam between the holes does not turn. -/
theorem isSeamTurn_seam : IsSeamTurn (lift '' segment ℝ leftPoint rightPoint) 0 := by
  have hs : segment ℝ leftPoint rightPoint ∈ standardSeams := .inl rfl
  have hne := fun z hz => mem_slitPlane_of_mem (z := z) hs hz
  simpa using isSeamTurn_of_log (h := Homeomorph.refl ℂ) (n := 0)
    (Λ := fun z => log (z + 1) - log (z - 1))
    (by simpa using (seams_subset isPantsSeams_standardSeams hs).1)
    (((continuousOn_id.add continuousOn_const).clog fun z hz => (hne z hz).1).sub
      ((continuousOn_id.sub continuousOn_const).clog fun z hz => (hne z hz).2)) (fun z hz => by
        have h := slitPlane_ne_zero (hne z hz).2
        rw [exp_sub, exp_log (slitPlane_ne_zero (hne z hz).1), exp_log h]
        exact (div_mul_cancel₀ _ h).symm) (left_mem_segment _ _ _) (right_mem_segment _ _ _) rfl rfl
    (by simpa using im_log_ends)

/-- The image of the standard seam between the holes under the half twist turns once. -/
theorem isSeamTurn_halfTwist :
    IsSeamTurn (lift '' (halfTwist '' segment ℝ leftPoint rightPoint)) 1 := by
  have hs : segment ℝ leftPoint rightPoint ∈ standardSeams := .inl rfl
  obtain ⟨L, hL, he, hn⟩ := exists_log_halfTwist
  have hne := fun z hz => (halfTwist_lower (im_neg_of_mem (z := z) hs hz)).1
  refine isSeamTurn_of_log (h := halfTwistHomeo) (Λ := fun z => log (halfTwist z + 1) - L z)
    (seams_subset isPantsSeams_standardSeams.halfTwist (mem_image_of_mem _ hs)).1
    (((halfTwistHomeo.continuous.continuousOn.add continuousOn_const).clog hne).sub hL)
    (fun z hz => ?_) (right_mem_segment _ _ _) (left_mem_segment _ _ _) halfTwist_rightPoint
    halfTwist_leftPoint ?_
  · rw [coe_halfTwistHomeo, he z hz, exp_sub, exp_log (slitPlane_ne_zero (hne z hz)),
      div_mul_cancel₀ _ (exp_ne_zero _)]
  · have h := im_log_ends
    simp only [halfTwist_leftPoint, halfTwist_rightPoint, sub_im, add_im] at h hn ⊢
    push_cast
    linarith

end FurtherNotions.LegoGraph
