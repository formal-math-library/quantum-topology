/-
Discs swept out by movies of curves that end at a round circle.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Crossing
import Canon.Lemmas.Knot.AlexanderOne.Chain.ThickFamily
import Canon.Lemmas.Knot.AlexanderOne.FramedDisc

/-!
# Discs of movies

A movie that starts at a curve and ends at a round circle gives a disc: near the boundary circle
the radius is an affine time, at height affine in it, and a flat cap closes the circle.  At the
heights it shares with chains of the same base and slope the disc is the middle branch of the
movie, so its double points are the self-crossings of that branch.

## Main definitions

* `Knot.AlexanderOne.Chain.DiscMovie`, its `movie`, `track` and `map`.

## Main results

* `Knot.AlexanderOne.Chain.DiscMovie.map_polarPoint`: the disc along the movie.
* `Knot.AlexanderOne.Chain.DiscMovie.map_polarPoint_of_ge`: the collar.
* `Knot.AlexanderOne.Chain.DiscMovie.exists_cap`: the cap.
* `Knot.AlexanderOne.Chain.DiscMovie.exists_crossing`: double points are crossings.
* `Knot.AlexanderOne.Chain.DiscMovie.surjective_sub_fderiv`: regular crossings are transverse.
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- A thick movie from a curve to a round circle, a second field along the curve, and the height
at time zero and the slope of the height. -/
structure DiscMovie where
  /-- The curves. -/
  curve : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The fields. -/
  field : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The perturbation. -/
  perturb : Fin 3 → EuclideanSpace ℝ (Fin 3)
  /-- The centre of the circle. -/
  centre : EuclideanSpace ℝ (Fin 3)
  /-- The second field along the curve. -/
  second : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Its side. -/
  side : ℝ
  /-- The height at time zero. -/
  base : ℝ
  /-- The slope of the height. -/
  slope : ℝ
  /-- The slope is positive. -/
  slope_pos : 0 < slope
  /-- The heights stay positive. -/
  slope_le : slope ≤ base
  /-- The flat part of the cap is a disc. -/
  slope_lt_one : slope < 1
  /-- The family is thick. -/
  thick : IsThickFamily curve field
  /-- So is the perturbed family, without offset. -/
  cross_ne : ∀ c t, cross (deriv (branch curve field perturb 0 c) t) (field (moveTime c) t) ≠ 0
  /-- It ends at the circle. -/
  curve_one : curve 1 = axisCircle centre
  /-- with the vertical field. -/
  field_one : field 1 = fun _ => vert
  /-- The second field is smooth. -/
  contDiff_second : ContDiff ℝ ∞ second
  /-- It is periodic. -/
  periodic_second : Periodic second (2 * π)
  /-- The side is a sign. -/
  sq_side : side * side = 1
  /-- The second field is on that side. -/
  inner_side_pos : ∀ t, 0 < side * ⟪cross (deriv (curve 0) t) (field 0 t), second t⟫_ℝ

namespace DiscMovie

variable (D : DiscMovie)

/-- The middle branch of the movie. -/
def movie : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := branch D.curve D.field D.perturb 0

/-- The middle branch is smooth. -/
theorem contDiff_movie : ContDiff ℝ ∞ (uncurry D.movie) :=
  contDiff_branch D.thick.contDiff_curve D.thick.contDiff_field

/-- The middle branch has ended by `-3/8`. -/
theorem movie_of_le {c : ℝ} (hc : c ≤ -3 / 8) : D.movie c = axisCircle D.centre :=
    funext fun t => by
  simp [movie, branch_of_le hc, D.curve_one]

/-- The middle branch has not moved from `-1/8` on. -/
theorem movie_of_ge {c : ℝ} (hc : -1 / 8 ≤ c) : D.movie c = D.curve 0 := funext fun t => by
  simp [movie, branch_of_ge hc]

/-- The time at a radius. -/
def time (r : ℝ) : ℝ := (r - 1) / D.slope

/-- The radius at a time. -/
theorem one_add_slope_mul_time (r : ℝ) : 1 + D.slope * D.time r = r := by
  rw [time, mul_div_cancel₀ _ D.slope_pos.ne']
  ring

/-- Times of radii are compared like the radii. -/
theorem time_le_iff {r c : ℝ} : D.time r ≤ c ↔ r ≤ 1 + D.slope * c := by
  rw [time, div_le_iff₀ D.slope_pos]
  constructor <;> intro h <;> linarith

/-- Times of radii are compared like the radii. -/
theorem lt_time_iff {r c : ℝ} : c < D.time r ↔ 1 + D.slope * c < r := by
  rw [time, lt_div_iff₀ D.slope_pos]
  constructor <;> intro h <;> linarith

/-- The scale of the circles: the radius near the centre, one along the movie. -/
def scaleAt (r : ℝ) : ℝ :=
  r + ramp (1 - 15 / 32 * D.slope) (1 - 7 / 16 * D.slope) r * (1 - r)

/-- The height: constant near the centre, affine in the radius along the movie. -/
def heightAt (r : ℝ) : ℝ :=
  D.base - D.slope / 2 +
    ramp (1 - D.slope / 2) (1 - 15 / 32 * D.slope) r * (r - (1 - D.slope / 2))

/-- Along the movie the scale is one. -/
theorem scaleAt_of_ge {r : ℝ} (h : 1 - 7 / 16 * D.slope ≤ r) : D.scaleAt r = 1 := by
  rw [scaleAt, ramp_of_ge (by linarith [D.slope_pos]) h]
  ring

/-- Along the movie the height is affine. -/
theorem heightAt_of_ge {r : ℝ} (h : 1 - 15 / 32 * D.slope ≤ r) :
    D.heightAt r = D.base - 1 + r := by
  rw [heightAt, ramp_of_ge (by linarith [D.slope_pos]) h]
  ring

/-- Near the centre the scale is the radius. -/
theorem scaleAt_of_le {r : ℝ} (h : r ≤ 1 - 15 / 32 * D.slope) : D.scaleAt r = r := by
  rw [scaleAt, ramp_of_le (by linarith [D.slope_pos]) h]
  ring

/-- Near the centre the height is constant. -/
theorem heightAt_of_le {r : ℝ} (h : r ≤ 1 - D.slope / 2) :
    D.heightAt r = D.base - D.slope / 2 := by
  rw [heightAt, ramp_of_le (by linarith [D.slope_pos]) h]
  ring

/-- The height is at least its value at the centre. -/
theorem le_heightAt (r : ℝ) : D.base - D.slope / 2 ≤ D.heightAt r := by
  rcases le_total r (1 - D.slope / 2) with h | h
  · rw [D.heightAt_of_le h]
  · have := mul_nonneg
      (smoothTransition.nonneg
        ((r - (1 - D.slope / 2)) / (1 - 15 / 32 * D.slope - (1 - D.slope / 2))))
      (show 0 ≤ r - (1 - D.slope / 2) by linarith)
    simp only [heightAt, ramp]
    linarith

/-- The height is positive. -/
theorem heightAt_pos (r : ℝ) : 0 < D.heightAt r := by
  linarith [D.le_heightAt r, D.slope_le, D.slope_pos]

/-- The height grows, strictly above the flat part. -/
theorem heightAt_lt {r r' : ℝ} (h : r < r') (hr' : 1 - D.slope / 2 < r') :
    D.heightAt r < D.heightAt r' := by
  have hA := D.slope_pos
  have hαβ : 1 - D.slope / 2 < 1 - 15 / 32 * D.slope := by linarith
  have hpos := ramp_pos hαβ hr'
  rcases le_or_gt r (1 - D.slope / 2) with hr | hr
  · rw [D.heightAt_of_le hr]
    simp only [heightAt]
    have := mul_pos hpos (sub_pos.2 hr')
    linarith
  · simp only [heightAt]
    have h1 := monotone_ramp hαβ h.le
    have h2 : ramp (1 - D.slope / 2) (1 - 15 / 32 * D.slope) r * (r - (1 - D.slope / 2)) <
        ramp (1 - D.slope / 2) (1 - 15 / 32 * D.slope) r' * (r' - (1 - D.slope / 2)) :=
      mul_lt_mul' h1 (by linarith) (by linarith) hpos
    linarith

/-- The height grows. -/
theorem heightAt_mono {r r' : ℝ} (h : r ≤ r') : D.heightAt r ≤ D.heightAt r' := by
  rcases h.lt_or_eq with h | rfl
  · rcases le_or_gt r' (1 - D.slope / 2) with h' | h'
    · rw [D.heightAt_of_le h', D.heightAt_of_le (h.le.trans h')]
    · exact (D.heightAt_lt h h').le
  · rfl

/-- The scale is positive off the centre. -/
theorem scaleAt_pos {r : ℝ} (hr : 0 < r) : 0 < D.scaleAt r := by
  have h0 : 0 ≤ ramp (1 - 15 / 32 * D.slope) (1 - 7 / 16 * D.slope) r := smoothTransition.nonneg _
  have h1 : ramp (1 - 15 / 32 * D.slope) (1 - 7 / 16 * D.slope) r ≤ 1 := smoothTransition.le_one _
  simp only [scaleAt]
  rcases h1.eq_or_lt with h1 | h1
  · rw [h1]; linarith
  · nlinarith [mul_pos (sub_pos.2 h1) hr]

/-- Below the movie the scale grows. -/
theorem deriv_scaleAt_pos {r : ℝ} (hr : r < 1 - 7 / 16 * D.slope) : 0 < deriv D.scaleAt r := by
  have hA := D.slope_pos
  have hαβ : 1 - 15 / 32 * D.slope < 1 - 7 / 16 * D.slope := by linarith
  have hd : HasDerivAt D.scaleAt
      (1 + (deriv (ramp (1 - 15 / 32 * D.slope) (1 - 7 / 16 * D.slope)) r *
      (1 - r) + ramp (1 - 15 / 32 * D.slope) (1 - 7 / 16 * D.slope) r * (-1))) r :=
    (hasDerivAt_id r).add (((contDiff_ramp _ _).differentiable (by simp) r).hasDerivAt.mul
      ((hasDerivAt_id r).const_sub 1))
  rw [hd.deriv]
  have h1 := ramp_lt_one hαβ hr
  have h2 := mul_nonneg ((monotone_ramp hαβ).deriv_nonneg (x := r))
    (show 0 ≤ 1 - r by linarith)
  linarith

/-- The cap is immersed. -/
theorem cap_pos {r : ℝ} (hr : 0 < r) :
    0 < deriv D.scaleAt r ^ 2 + D.scaleAt r * deriv D.heightAt r := by
  rcases lt_or_ge r (1 - 7 / 16 * D.slope) with h | h
  · have h1 := D.deriv_scaleAt_pos h
    have h2 := mul_nonneg (D.scaleAt_pos hr).le
      (Monotone.deriv_nonneg (g := D.heightAt) (fun _ _ hab => D.heightAt_mono hab) (x := r))
    positivity
  · have he : D.heightAt =ᶠ[𝓝 r] fun x => D.base - 1 + x := by
      filter_upwards [Ioi_mem_nhds (show 1 - 15 / 32 * D.slope < r by linarith [D.slope_pos])]
        with x hx using D.heightAt_of_ge (le_of_lt hx)
    rw [he.deriv_eq, D.scaleAt_of_ge h]
    simp
    positivity

/-- The track of the disc about the centre of the circle. -/
def track : FramedTrack D.base where
  Γ s t := D.movie (-3 / 8 + s / 4) t - D.centre
  W s t := D.field (moveTime (-3 / 8 + s / 4)) t
  u := D.second
  σ := D.side
  a := D.scaleAt
  S := D.heightAt
  lam r := 4 * (D.time r + 3 / 8)
  mu := ramp (1 - D.slope / 8) (1 - D.slope / 16)
  ε := 1 - D.slope / 2
  r₂ := 1 - 7 / 16 * D.slope
  r₃ := 1 - 3 / 8 * D.slope
  family := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (-3 / 8 + p.1 / 4, p.2) := by fun_prop
    refine ⟨(D.contDiff_movie.comp hs).sub contDiff_const, ?_, fun s t => ?_, fun s t => ?_,
      fun s t => ?_⟩
    · exact D.thick.contDiff_field.comp
        (((contDiff_moveTime.comp (contDiff_fst.comp hs))).prodMk (contDiff_snd.comp hs))
    · show D.movie (-3 / 8 + s / 4) (t + 2 * π) - D.centre = _
      rw [show D.movie (-3 / 8 + s / 4) (t + 2 * π) = D.movie (-3 / 8 + s / 4) t from
        periodic_branch D.thick 0 _ t]
    · exact D.thick.periodic_field _ t
    · rw [deriv_sub_const]
      exact D.cross_ne _ t
  start s hs := by
    constructor
    · funext t
      rw [D.movie_of_le (by linarith)]
      simp [axisCircle]
    · rw [moveTime_of_le (by linarith), D.field_one]
  finish s hs := by
    constructor
    · funext t
      rw [D.movie_of_ge (by linarith), D.movie_of_ge (by norm_num)]
    · rw [moveTime_of_ge (by linarith), moveTime_of_ge (by norm_num)]
  contDiff_u := D.contDiff_second
  periodic_u := D.periodic_second
  sq_σ := D.sq_side
  side t := by
    rw [deriv_sub_const, D.movie_of_ge (by norm_num), moveTime_of_ge (by norm_num)]
    exact D.inner_side_pos t
  contDiff_a := contDiff_id.add ((contDiff_ramp _ _).mul (contDiff_const.sub contDiff_id))
  contDiff_S := contDiff_const.add ((contDiff_ramp _ _).mul (contDiff_id.sub contDiff_const))
  contDiff_lam := by
    show ContDiff ℝ ∞ fun r => 4 * ((r - 1) / D.slope + 3 / 8)
    fun_prop
  contDiff_mu := contDiff_ramp _ _
  ε_pos := by linarith [D.slope_lt_one]
  r₂_lt := by linarith [D.slope_pos]
  flat r hr := ⟨D.scaleAt_of_le (by linarith [D.slope_pos]), by
    rw [D.heightAt_of_le hr.le, D.heightAt_of_le (by linarith [D.slope_lt_one])]⟩
  S_pos := D.heightAt_pos
  a_pos r hr := D.scaleAt_pos hr
  round r hr := ⟨by linarith [(D.time_le_iff (c := -3 / 8)).2 (by linarith : r ≤ _)],
    ramp_of_le (by linarith [D.slope_pos]) (by linarith [D.slope_pos])⟩
  cap r hr _ := D.cap_pos hr
  radial r hr := ⟨D.scaleAt_of_ge hr.le, D.heightAt_of_ge (by linarith [D.slope_pos])⟩
  mu_mem r := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  mu_lam r hr := by
    have h : 1 - D.slope / 8 < r := not_le.1 fun h =>
      hr (ramp_of_le (by linarith [D.slope_pos]) h)
    linarith [(D.lt_time_iff (c := -1 / 8)).2 (show 1 + D.slope * (-1 / 8) < r by linarith)]


/-- The disc with its two fibre coordinates, as direction and height. -/
def map (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  D.track.plane q + (D.centre, 0)

/-- The disc is smooth. -/
theorem contDiff_map : ContDiff ℝ ∞ D.map := D.track.contDiff_plane.add contDiff_const

/-- On the core the differential of the disc is bijective. -/
theorem bijective_fderiv_map (p : EuclideanSpace ℝ (Fin 2)) :
    Bijective (fderiv ℝ D.map (p, 0)) := by
  rw [show D.map = fun q => D.track.plane q + (D.centre, (0 : ℝ)) from rfl, fderiv_add_const]
  exact D.track.bijective_fderiv_plane p

/-- The height of the core. -/
theorem map_zero_snd (p : EuclideanSpace ℝ (Fin 2)) : (D.map (p, 0)).2 = D.heightAt ‖p‖ := by
  show D.heightAt ‖p‖ - (0 : EuclideanSpace ℝ (Fin 2)) 0 * D.side * deriv D.scaleAt ‖p‖ + 0 = _
  simp

/-- The track of the disc above the flat part. -/
theorem track_polar_zero {r : ℝ} (hr : 1 - 7 / 16 * D.slope ≤ r) (t : ℝ) :
    D.track.polar (r, t, 0) = (D.movie (D.time r) t - D.centre, D.base - 1 + r) := by
  simp [FramedTrack.polar, track, D.scaleAt_of_ge hr,
    D.heightAt_of_ge (show 1 - 15 / 32 * D.slope ≤ r by linarith [D.slope_pos])]
  congr 2
  ring

/-- **Along the movie** the core is the middle branch at the time of its radius. -/
theorem map_polarPoint {r : ℝ} (hr : 1 - 7 / 16 * D.slope ≤ r) (t : ℝ) :
    D.map (polarPoint r t, 0) = (D.movie (D.time r) t, D.base + D.slope * D.time r) := by
  have hr0 : 0 < r := by linarith [D.slope_lt_one]
  rw [map, show D.track.plane (polarPoint r t, 0) = D.track.polar (r, t, 0) from
    polarMap_polarPoint D.track.periodic_polar hr0 t 0, D.track_polar_zero hr, Prod.mk_add_mk,
    sub_add_cancel, add_zero]
  have := D.one_add_slope_mul_time r
  exact Prod.ext rfl (by simp only; linarith)

/-- **The collar.** Near the circle the disc is radial over the curve with the two fields. -/
theorem map_polarPoint_of_ge {r : ℝ} (hr : 1 - D.slope / 16 ≤ r) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    D.map (polarPoint r t, v) =
      (D.curve 0 t + v 0 • D.second t + v 1 • D.field 0 t, D.base - 1 + r) := by
  have hA := D.slope_pos
  have hr0 : 0 < r := by linarith [D.slope_lt_one]
  have hc : -1 / 8 ≤ D.time r := by
    by_contra! h
    linarith [(D.time_le_iff).1 h.le]
  have hda : deriv D.scaleAt r = 0 := by
    have : D.scaleAt =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (show 1 - 7 / 16 * D.slope < r by linarith)] with x hx
        using D.scaleAt_of_ge (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
  have hmu : ramp (1 - D.slope / 8) (1 - D.slope / 16) r = 1 := ramp_of_ge (by linarith) hr
  rw [map, show D.track.plane (polarPoint r t, v) = D.track.polar (r, t, v) from
    polarMap_polarPoint D.track.periodic_polar hr0 t v]
  simp [FramedTrack.polar, FramedTrack.normal, track, hda, hmu,
    D.scaleAt_of_ge (show 1 - 7 / 16 * D.slope ≤ r by linarith),
    D.heightAt_of_ge (show 1 - 15 / 32 * D.slope ≤ r by linarith),
    show -3 / 8 + (D.time r + 3 / 8) = D.time r by ring, D.movie_of_ge hc,
    moveTime_of_ge hc]
  abel

/-- **The cap**: up to time `-7/16` the core is in a horizontal disc about the centre of the
circle, below the height of that time. -/
theorem exists_cap {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1 - 7 / 16 * D.slope) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∃ t,
      D.map (p, 0) = (D.centre + a • circleCurve 1 t, D.heightAt ‖p‖) ∧
      D.heightAt ‖p‖ ≤ D.base - 7 / 16 * D.slope := by
  have hA := D.slope_pos
  refine ⟨D.scaleAt ‖p‖, ?_, ?_, (toComplex p).arg, ?_, ?_⟩
  · rcases (norm_nonneg p).eq_or_lt with h | h
    · rw [← h, D.scaleAt_of_le (by linarith [D.slope_lt_one])]
    · exact (D.scaleAt_pos h).le
  · simp only [scaleAt]
    have := mul_le_mul_of_nonneg_right
      (smoothTransition.le_one ((‖p‖ - (1 - 15 / 32 * D.slope)) /
        (1 - 7 / 16 * D.slope - (1 - 15 / 32 * D.slope))))
      (show 0 ≤ 1 - ‖p‖ by linarith)
    simp only [ramp]
    linarith
  · have hlt : ‖p‖ < D.track.r₃ := by
      show ‖p‖ < 1 - 3 / 8 * D.slope
      linarith
    show D.track.polar (‖p‖, (toComplex p).arg, 0) + (D.centre, 0) = _
    rw [D.track.polar_of_lt hlt]
    refine Prod.ext ?_ (by simp [track])
    ext i
    fin_cases i <;> simp [track, circleCurve] <;> ring
  · have h := D.heightAt_mono hp
    rw [D.heightAt_of_ge (show 1 - 15 / 32 * D.slope ≤ 1 - 7 / 16 * D.slope by linarith)] at h
    linarith

/-- The height stays below the base inside the circle. -/
theorem heightAt_lt_base {r : ℝ} (hr : r < 1) : D.heightAt r < D.base := by
  have h := D.heightAt_lt hr (by linarith [D.slope_pos])
  rwa [D.heightAt_of_ge (show 1 - 15 / 32 * D.slope ≤ 1 by linarith [D.slope_pos]),
    sub_add_cancel] at h

/-- **Double points are crossings**: two points of the core with one image are at one time,
while the middle branch moves, and at two different angles, where it crosses itself. -/
theorem exists_crossing (hinj : ∀ s t, D.curve 0 s = D.curve 0 t → (s : Real.Angle) = t)
    {p q : EuclideanSpace ℝ (Fin 2)} (hne : p ≠ q) (he : D.map (p, 0) = D.map (q, 0)) :
    ∃ c s t : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) ∧ (s : Real.Angle) ≠ t ∧
      p = polarPoint (1 + D.slope * c) s ∧ q = polarPoint (1 + D.slope * c) t ∧
      D.movie c s = D.movie c t := by
  have hA := D.slope_pos
  have hh : D.heightAt ‖p‖ = D.heightAt ‖q‖ := by
    rw [← D.map_zero_snd, ← D.map_zero_snd, he]
  have hcirc : ∀ s t : ℝ, circleCurve 1 s = circleCurve 1 t → (s : Real.Angle) = t := by
    intro s t h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    simp [circleCurve] at h0 h1
    exact Real.Angle.cos_sin_inj h0 h1
  have hpol : ∀ {r : ℝ} {s t : ℝ}, (s : Real.Angle) = t → polarPoint r s = polarPoint r t := by
    intro r s t h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    rw [show s = t + k * (2 * π) by linarith]
    ext i
    fin_cases i <;> simp [polarPoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  -- inside the flat part the core is injective
  rcases le_or_gt ‖p‖ (1 - D.slope / 2) with hp | hp
  · rcases le_or_gt ‖q‖ (1 - D.slope / 2) with hq | hq
    · exfalso
      refine hne ?_
      have hflat : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 - D.slope / 2 →
          (D.map (x, 0)).1 = D.centre + (!₂[x 0, x 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
        intro x hx
        show (D.track.polar (‖x‖, (toComplex x).arg, 0) + (D.centre, 0)).1 = _
        rw [D.track.polar_of_lt (show ‖x‖ < 1 - 3 / 8 * D.slope by linarith)]
        have hs : D.track.a ‖x‖ = ‖x‖ := D.scaleAt_of_le (by linarith)
        have hx2 := polarPoint_norm_arg x
        have hx0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hx2
        have hx1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) hx2
        simp [polarPoint] at hx0 hx1
        ext i
        fin_cases i <;> simp [hs, hx0, hx1, add_comm]
      have h := (hflat p hp).symm.trans ((congrArg Prod.fst he).trans (hflat q hq))
      rw [add_right_inj] at h
      ext i
      fin_cases i
      · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    · exact absurd hh (D.heightAt_lt (hp.trans_lt hq) hq).ne
  · obtain hr : ‖p‖ = ‖q‖ := by
      rcases lt_trichotomy ‖p‖ ‖q‖ with h | h | h
      · exact absurd hh (D.heightAt_lt h (hp.trans h)).ne
      · exact h
      · exact absurd hh (D.heightAt_lt h hp).ne'
    obtain ⟨s, hs⟩ : ∃ s, p = polarPoint ‖p‖ s := ⟨_, (polarPoint_norm_arg p).symm⟩
    obtain ⟨t, ht⟩ : ∃ t, q = polarPoint ‖p‖ t := ⟨_, hr ▸ (polarPoint_norm_arg q).symm⟩
    have hang : (s : Real.Angle) ≠ t := fun h => hne (by rw [hs, ht, hpol h])
    have hr0 : 0 < ‖p‖ := by linarith [D.slope_lt_one]
    rcases le_or_gt ‖p‖ (1 - 3 / 8 * D.slope) with hlow | hlow
    · -- on the circles
      exfalso
      refine hang ?_
      have key : ∀ {u : ℝ}, (D.map (polarPoint ‖p‖ u, 0)).1 =
          D.centre + D.scaleAt ‖p‖ • circleCurve 1 u := by
        intro u
        rw [map, show D.track.plane (polarPoint ‖p‖ u, 0) = D.track.polar (‖p‖, u, 0) from
          polarMap_polarPoint D.track.periodic_polar hr0 u 0]
        rcases hlow.lt_or_eq with h | h
        · rw [D.track.polar_of_lt h]
          ext i
          fin_cases i <;> simp [track, circleCurve] <;> ring
        · rw [D.track_polar_zero (by linarith),
            D.movie_of_le (show D.time ‖p‖ ≤ -3 / 8 by rw [D.time_le_iff]; linarith),
            D.scaleAt_of_ge (by linarith)]
          simp [axisCircle, add_comm]
      have h := congrArg Prod.fst he
      rw [hs, ht, key, key, add_right_inj] at h
      exact hcirc s t (smul_right_injective _ (D.scaleAt_pos hr0).ne' h)
    · have hmov : D.movie (D.time ‖p‖) s = D.movie (D.time ‖p‖) t := by
        have h := congrArg Prod.fst he
        rwa [hs, ht, D.map_polarPoint (by linarith), D.map_polarPoint (by linarith)] at h
      rcases le_or_gt (-1 / 8) (D.time ‖p‖) with h | h
      · rw [D.movie_of_ge h] at hmov
        exact absurd (hinj s t hmov) hang
      exact ⟨D.time ‖p‖, s, t, ⟨D.lt_time_iff.2 (by linarith), h⟩, hang,
        by rwa [D.one_add_slope_mul_time], by rwa [D.one_add_slope_mul_time], hmov⟩

/-- **Regular crossings are transverse double points.** -/
theorem surjective_sub_fderiv {c s t : ℝ} (hc : -7 / 16 < c)
    (hdet : crossingDet D.movie D.movie (c, s, t) ≠ 0) :
    Surjective fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      fderiv ℝ (fun p => D.map (p, 0)) (polarPoint (1 + D.slope * c) s) w.1 -
        fderiv ℝ (fun p => D.map (p, 0)) (polarPoint (1 + D.slope * c) t) w.2 := by
  have hA := D.slope_pos
  set r := 1 + D.slope * c with hr_def
  have hr : 1 - 7 / 16 * D.slope < r := by
    have := mul_lt_mul_of_pos_left hc hA
    linarith
  have hr0 : 0 < r := by linarith [D.slope_lt_one]
  have htime : D.time r = c := by
    rw [time, hr_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hA.ne']
  have hcore : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => D.map (p, 0) :=
    D.contDiff_map.comp (contDiff_id.prodMk contDiff_const)
  -- the angular and radial velocities
  have hvel : ∀ u, ∃ a b : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun p => D.map (p, 0)) (polarPoint r u) a = (deriv (D.movie c) u, 0) ∧
      fderiv ℝ (fun p => D.map (p, 0)) (polarPoint r u) b =
        ((D.slope)⁻¹ • deriv (fun x => D.movie x u) c, 1) := by
    intro u
    have hF := (hcore.differentiable (by simp) (polarPoint r u)).hasFDerivAt
    have hvec : ∀ {f g : ℝ → ℝ} {f' g' x : ℝ}, HasDerivAt f f' x → HasDerivAt g g' x →
        HasDerivAt (fun y => (!₂[f y, g y] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] x := by
      intro f g f' g' x hf hg
      have h := (hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (hg.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · ext i
        fin_cases i <;> simp
      · ext i
        fin_cases i <;> simp
    refine ⟨_, _, (hF.comp_hasDerivAt u (f := fun y => polarPoint r y)
      (hvec ((hasDerivAt_cos u).const_mul r) ((hasDerivAt_sin u).const_mul r))).unique ?_,
      (hF.comp_hasDerivAt r (f := fun y => polarPoint y u)
        (hvec ((hasDerivAt_id r).mul_const (cos u)) ((hasDerivAt_id r).mul_const (sin u)))).unique
        ?_⟩
    · have hd : HasDerivAt (D.movie c) (deriv (D.movie c) u) u :=
        ((D.contDiff_movie.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          u).hasDerivAt
      refine (hd.prodMk (hasDerivAt_const u (D.base + D.slope * c))).congr_of_eventuallyEq ?_
      filter_upwards with y
      rw [Function.comp_apply, D.map_polarPoint hr.le, htime]
    · have hd : HasDerivAt (fun x => D.movie x u) (deriv (fun x => D.movie x u) c) c :=
        ((D.contDiff_movie.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
          c).hasDerivAt
      have ht' : HasDerivAt D.time D.slope⁻¹ r := by
        show HasDerivAt (fun y => (y - 1) / D.slope) _ r
        simpa using ((hasDerivAt_id r).sub_const 1).div_const D.slope
      have h1 : HasDerivAt (fun y => D.movie (D.time y) u)
          (D.slope⁻¹ • deriv (fun x => D.movie x u) c) r :=
        HasDerivAt.scomp (g₁ := fun x => D.movie x u) r (by rwa [htime]) ht'
      have h2 : HasDerivAt (fun y => D.base + D.slope * D.time y) 1 r :=
        ((ht'.const_mul D.slope).const_add D.base).congr_deriv (mul_inv_cancel₀ hA.ne')
      refine (h1.prodMk h2).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with y hy
      rw [Function.comp_apply, D.map_polarPoint (le_of_lt hy)]
  obtain ⟨a, b, ha, hb⟩ := hvel s
  obtain ⟨a', b', ha', hb'⟩ := hvel t
  set x := deriv (D.movie c) s
  set y := deriv (D.movie c) t
  set z := deriv (fun x => D.movie x s) c - deriv (fun x => D.movie x t) c
  -- the three directions in space span
  let L : ℝ × ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearMap.toSpanSingleton ℝ _ x).coprod
      ((LinearMap.toSpanSingleton ℝ _ y).coprod (LinearMap.toSpanSingleton ℝ _ z))
  have hL : Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      ((injective_iff_map_eq_zero L).2 fun w hw => ?_)
    obtain ⟨h1, h2, h3⟩ := eq_zero_of_tripleProduct_ne_zero hdet
      (a := w.1) (b := w.2.1) (c := w.2.2) (by simpa [L, add_assoc] using hw)
    exact Prod.ext h1 (Prod.ext h2 h3)
  intro v
  obtain ⟨⟨i, j, k⟩, hijk⟩ := hL (v.1 - (v.2 * D.slope⁻¹) • deriv (fun x => D.movie x s) c)
  simp [L] at hijk
  refine ⟨(i • a + (v.2 + k * D.slope) • b, -j • a' + (k * D.slope) • b'), ?_⟩
  simp only [map_add, map_smul, ha, hb, ha', hb']
  refine Prod.ext ?_ (by simp)
  have e : v.1 = i • x + (j • y + k • z) + (v.2 * D.slope⁻¹) • deriv (fun x => D.movie x s) c :=
    eq_add_of_sub_eq hijk.symm
  simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, e, z]
  have hs' : D.slope * D.slope⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
  match_scalars <;> first
    | linear_combination k * hs'
    | linear_combination -k * hs'
    | linear_combination (0 : ℝ) * hs'

end DiscMovie


end Knot.AlexanderOne.Chain
