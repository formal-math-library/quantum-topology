/-
A first Reidemeister move of a smooth knot, drawn.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves
import Canon.Lemmas.FoamCategories.Lasagna.KinkFamily
import Canon.Lemmas.FoamCategories.Lasagna.PlaneBends
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurlMap
import Canon.Lemmas.FoamCategories.SweepMeridian
import Canon.Lemmas.Knot.Cobordism.Trace

/-!
# A first move of a knot

The standard curl and the standard strand are placed on the figure-eight and on the oval of the
family of kinks.  The two placements agree outside the disc of the move, the knots of the family
move only over that disc, and the projection is irregular at one time only.

* `FoamCat.FirstMove.source`, `FoamCat.FirstMove.target`: the two drawn knots.
* `FoamCat.FirstMove.kinkMovie`: the cobordism of the family.
* `FoamCat.FirstMove.cusp_not_regular`: at the stage of the cusp no parametrisation is regular.
-/

open Real Set GlFoam GlFoam.Witness Knot
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.FirstMove

open DrawnCurves PlaneBends KinkFamily

theorem one_le_eightFactor (x : ℝ) : 1 ≤ eightFactor x := by
  have hm : max 0 (min |x| (1 - |x|)) ≤ 1 / 2 := by
    refine max_le (by norm_num) ?_
    rcases le_total |x| (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  set m := max 0 (min |x| (1 - |x|))
  have h0 : 0 ≤ π * m := mul_nonneg pi_pos.le (le_max_left _ _)
  have hs : 2 / π ≤ sinc (π * m) := by
    rcases h0.eq_or_lt with e | e
    · rw [← e, sinc_zero, div_le_one pi_pos]
      exact two_le_pi
    · rw [sinc_of_ne_zero e.ne', le_div_iff₀ e]
      exact mul_le_sin e.le (by nlinarith [pi_pos])
  calc (1 : ℝ) = π / 2 * (2 / π) := by field_simp
    _ ≤ eightFactor x := mul_le_mul_of_nonneg_left hs (by positivity)

/-! ### The two placements -/

/-- The abscissa of the strand at a height. -/
def strandAbscissa (y : ℝ) : ℝ := min 4 (max 3 (max (4 - y) y))

/-- The abscissa of the wedge with tip `(-2, 2)` at a height. -/
def wedgeAbscissa (y : ℝ) : ℝ := min 4 (3 * |y - 2| - 2)

/-- The bend of the horizontal lines that takes the strand to the wedge. -/
def strandTrack : Track (-8 / 3) 4 where
  p := strandAbscissa
  q := wedgeAbscissa
  continuous_p := by unfold strandAbscissa; fun_prop
  continuous_q := by unfold wedgeAbscissa; fun_prop
  mem y := by
    rcases le_or_gt 2 |y - 2| with h | h
    · left
      have e1 : wedgeAbscissa y = 4 := min_eq_left (by linarith)
      have e2 : strandAbscissa y = 4 := min_eq_left (le_max_of_le_right <| le_max_iff.2 <| by
        rcases le_abs.1 h with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
      rw [e1, e2]
    · right
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      refine ⟨⟨lt_min (by norm_num) ((show (-8 : ℝ) / 3 < 3 by norm_num).trans_le (le_max_left _ _)),
        (min_le_right _ _).trans_lt (max_lt (by norm_num) (max_lt (by linarith) (by linarith)))⟩,
        lt_min (by norm_num) (by linarith [abs_nonneg (y - 2)]),
        (min_le_right _ _).trans_lt (by linarith)⟩

/-- The half width of the wedge over an abscissa. -/
def wedgeHeight (x : ℝ) : ℝ := max 0 (min 2 ((x + 2) / 3))

/-- An abscissa brought into the range of the wedge and rescaled. -/
def squeezed (x : ℝ) : ℝ := max (-1) (min (1 / 2) ((x - 2) / 4))

/-- The half width of the preimage of the oval over an abscissa. -/
def ovalHeight (x : ℝ) : ℝ :=
  4 * (cos (π / 2 * squeezed x) * gain 1 (sin (π / 2 * squeezed x))) / eightFactor (squeezed x)

theorem continuous_ovalHeight : Continuous ovalHeight := by
  have hu : Continuous squeezed := by unfold squeezed; fun_prop
  have hg : Continuous (gain 1) := (contDiff_gain_apply 1).continuous
  exact (continuous_const.mul ((continuous_cos.comp (continuous_const.mul hu)).mul
    (hg.comp (continuous_sin.comp (continuous_const.mul hu))))).div
      (continuous_eightFactor.comp hu) fun x => (eightFactor_pos _).ne'

theorem half_le_sin {θ : ℝ} (h₁ : π / 4 ≤ θ) (h₂ : θ ≤ 3 * π / 4) : 1 / 2 ≤ sin θ := by
  have key : ∀ a : ℝ, π / 4 ≤ a → a ≤ π / 2 → 1 / 2 ≤ sin a := fun a h h' => by
    have := sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (by linarith [pi_pos])
      h' (by linarith [pi_pos])
    rwa [sin_pi_div_six] at this
  rcases le_total θ (π / 2) with h | h
  · exact key θ h₁ h
  · rw [← sin_pi_sub]
    exact key _ (by linarith) (by linarith)

theorem ovalHeight_of_le {x : ℝ} (h : x ≤ -2) : ovalHeight x = 0 := by
  have e : squeezed x = -1 := max_eq_left ((min_le_right _ _).trans (by linarith))
  simp [ovalHeight, e]

theorem ovalHeight_of_ge {x : ℝ} (h : 4 ≤ x) : ovalHeight x = 2 := by
  have e : squeezed x = 1 / 2 := by
    rw [squeezed, min_eq_left (by linarith)]
    norm_num
  have hs : 1 / 2 ≤ sin (π / 2 * (1 / 2)) :=
    half_le_sin (by linarith) (by linarith [pi_pos])
  have hef := eightFactor_mul_inner (x := 1 / 2) (by norm_num [abs_of_pos])
  rw [ovalHeight, e, gain_of_ge _ hs, div_eq_iff (eightFactor_pos _).ne',
    show π / 2 * (1 / 2) = π / 4 by ring, cos_pi_div_four, sin_pi_div_four]
  rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at hef
  linarith [show √2 / 2 * (√2 / 2) = 1 / 2 by
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]]

theorem ovalHeight_mem {x : ℝ} (h₁ : -2 < x) (h₂ : x < 4) : ovalHeight x ∈ Ioo (0 : ℝ) 2 := by
  have e : squeezed x = (x - 2) / 4 := by
    rw [squeezed, min_eq_right (by linarith), max_eq_right (by linarith)]
  set u := (x - 2) / 4 with hu
  have hc : 0 < cos (π / 2 * u) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  set c := cos (π / 2 * u)
  have hs2 : sin (π / 2 * u) * c < 1 / 2 := by
    have h2 : sin (π * u) < 1 := by
      rcases le_total u 0 with h | h
      · refine lt_of_le_of_lt ?_ one_pos
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      · rw [← sin_pi_div_two]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos]) le_rfl
          (by nlinarith [pi_pos])
    rw [show π * u = 2 * (π / 2 * u) by ring, sin_two_mul] at h2
    linarith
  set s := sin (π / 2 * u)
  have hg : c * gain 1 s < 1 / 2 ∧ 0 < gain 1 s := by
    obtain ⟨a, ha, eg⟩ := gain_mem_segment (s := 1) ⟨zero_le_one, le_rfl⟩ s
    have hs1 := neg_one_le_sin (π / 2 * u)
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (1 / 2) s with h | h
      · rw [gain_of_ge _ h]
        linarith
      · have : gain 1 s < 1 / 2 := by
          rw [eg]
          rcases ha.1.eq_or_lt with rfl | h0
          · linarith
          · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (by linarith : (0 : ℝ) ≤ 1 / 2 - s),
              mul_pos h0 (by linarith : (0 : ℝ) < 1 / 2 - (s / 8 + 1 / 4))]
        nlinarith [cos_le_one (π / 2 * u)]
    · rcases le_or_gt s 0 with h | h
      · rw [gain_of_nonpos _ h]
        linarith
      · exact gain_pos ⟨zero_le_one, le_rfl⟩ h
  have hef := one_le_eightFactor u
  rw [ovalHeight, e]
  exact ⟨div_pos (by nlinarith [hg.2]) (eightFactor_pos u),
    (div_lt_iff₀ (eightFactor_pos u)).2 (by nlinarith [hg.1])⟩

theorem wedgeHeight_or (x : ℝ) : wedgeHeight x = ovalHeight x ∨
    wedgeHeight x ∈ Ioo (0 : ℝ) 2 ∧ ovalHeight x ∈ Ioo (0 : ℝ) 2 := by
  rcases le_or_gt x (-2) with h | h
  · left
    rw [ovalHeight_of_le h, wedgeHeight, max_eq_left ((min_le_right _ _).trans (by linarith))]
  rcases le_or_gt 4 x with h' | h'
  · left
    rw [ovalHeight_of_ge h', wedgeHeight, min_eq_left (by linarith), max_eq_right zero_le_two]
  · right
    refine ⟨?_, ovalHeight_mem h h'⟩
    rw [wedgeHeight, min_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith

/-- The bend of the vertical lines above the axis. -/
def upperTrack : Track 2 4 where
  p x := 2 + wedgeHeight x
  q x := 2 + ovalHeight x
  continuous_p := by unfold wedgeHeight; fun_prop
  continuous_q := continuous_const.add continuous_ovalHeight
  mem x := (wedgeHeight_or x).imp (fun h => by rw [h]) fun h =>
    ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- The bend of the vertical lines below the axis. -/
def lowerTrack : Track 0 2 where
  p x := 2 - wedgeHeight x
  q x := 2 - ovalHeight x
  continuous_p := by unfold wedgeHeight; fun_prop
  continuous_q := continuous_const.sub continuous_ovalHeight
  mem x := (wedgeHeight_or x).imp (fun h => by rw [h]) fun h =>
    ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, by linarith [h.2.2], by linarith [h.2.1]⟩

/-- The bends that move the strand onto the preimage of the oval. -/
def bends : PlaneIsotopy :=
  transIsotopy (swapIsotopy strandTrack.isotopy)
    (transIsotopy upperTrack.isotopy lowerTrack.isotopy)

theorem bends_fixed {w : ℝ × ℝ}
    (h : w ∉ Ioo (-8 / 3 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 4) : bends.toFun 1 w = w := by
  have hor : w.1 ≤ -8 / 3 ∨ 4 ≤ w.1 ∨ w.2 ≤ 0 ∨ 4 ≤ w.2 := by
    by_contra hn
    push Not at hn
    exact h ⟨⟨hn.1, hn.2.1⟩, hn.2.2.1, hn.2.2.2⟩
  have h1 : (swapIsotopy strandTrack.isotopy).toFun 1 w = w := by
    rw [swapIsotopy_one, strandTrack.isotopy_one_fixed ?_, Prod.swap_swap]
    rcases hor with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    all_goals
      refine Or.inl ((strandTrack.mem w.2).resolve_right fun hm => ?_)
      have := hm.1.2
      simp only [strandTrack, strandAbscissa, min_lt_iff, lt_irrefl, false_or, max_lt_iff] at this
      linarith
  have h2 : upperTrack.isotopy.toFun 1 w = w := upperTrack.isotopy_one_fixed <| by
    rcases hor with h | h | h | h
    · exact Or.inl (congrArg (2 + ·) (show wedgeHeight w.1 = ovalHeight w.1 by
        rw [ovalHeight_of_le (by linarith), wedgeHeight,
          max_eq_left ((min_le_right _ _).trans (by linarith))]))
    · exact Or.inl (congrArg (2 + ·) (show wedgeHeight w.1 = ovalHeight w.1 by
        rw [ovalHeight_of_ge h, wedgeHeight, min_eq_left (by linarith),
          max_eq_right zero_le_two]))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr h)
  have h3 : lowerTrack.isotopy.toFun 1 w = w := lowerTrack.isotopy_one_fixed <| by
    rcases hor with h | h | h | h
    · exact Or.inl (congrArg (2 - ·) (show wedgeHeight w.1 = ovalHeight w.1 by
        rw [ovalHeight_of_le (by linarith), wedgeHeight,
          max_eq_left ((min_le_right _ _).trans (by linarith))]))
    · exact Or.inl (congrArg (2 - ·) (show wedgeHeight w.1 = ovalHeight w.1 by
        rw [ovalHeight_of_ge h, wedgeHeight, min_eq_left (by linarith),
          max_eq_right zero_le_two]))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))
  show (transIsotopy upperTrack.isotopy lowerTrack.isotopy).toFun 1
    ((swapIsotopy strandTrack.isotopy).toFun 1 w) = w
  rw [h1, transIsotopy_one, h2, h3]

/-- The rescaled shear that carries the stretched hexagon onto the figure-eight. -/
def eightShear : PlaneIsotopy :=
  shearIsotopy eightFactor continuous_eightFactor eightFactor_pos 2 4 four_pos

/-- The isotopy that places the curl. -/
def curlPlacement : PlaneIsotopy := transIsotopy stretchIsotopy eightShear

/-- The isotopy that places the strand. -/
def strandPlacement : PlaneIsotopy :=
  transIsotopy stretchIsotopy (transIsotopy bends eightShear)

theorem curlPlacement_one (z : ℝ × ℝ) : curlPlacement.toFun 1 z =
    (widen 1 ((z.1 + min z.1 0 - 2) / 4),
      eightFactor ((z.1 + min z.1 0 - 2) / 4) * ((z.2 - 2) / 4)) := by
  rw [curlPlacement, transIsotopy_one, stretchIsotopy_one, eightShear, shearIsotopy_one]

theorem placements_eq {z : ℝ × ℝ} (h : z ∉ Ioo (-4 / 3 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 4) :
    strandPlacement.toFun 1 z = curlPlacement.toFun 1 z := by
  rw [strandPlacement, curlPlacement, transIsotopy_one, transIsotopy_one, transIsotopy_one,
    bends_fixed ?_]
  rw [stretchIsotopy_one]
  rintro ⟨⟨h1, h2⟩, h3⟩
  refine h ⟨?_, h3⟩
  simp only at h1 h2
  rcases le_total z.1 0 with hz | hz
  · rw [min_eq_left hz] at h1 h2
    constructor <;> linarith
  · rw [min_eq_right hz] at h1 h2
    constructor <;> linarith

theorem placements_eqOn :
    EqOn (strandPlacement.toFun 1) (curlPlacement.toFun 1) (interior StandardCurl.disc)ᶜ :=
  fun z hz => placements_eq fun ⟨⟨h1, h2⟩, h3, h4⟩ => hz (lt_mem_interior (by
    nlinarith [mul_pos (show 0 < z.1 + 4 / 3 by linarith) (show 0 < 4 - z.1 by linarith),
      mul_pos (show 0 < z.2 by linarith) (show 0 < 4 - z.2 by linarith)]))

/-- The left part of the strand lies over the left part of the oval. -/
theorem strandPlacement_left {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 4) {θ : ℝ}
    (hθ : θ = π / 2 * (3 + 3 * ((y - 2) / 4))) :
    strandPlacement.toFun 1 (strandAbscissa y, y) = (sin θ, cos θ * gain 1 (sin θ)) := by
  have habs : |y - 2| ≤ 2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hq : strandTrack.q y = 3 * |y - 2| - 2 := min_eq_right (by linarith)
  have h0 : 0 ≤ strandAbscissa y := le_min (by norm_num) (le_max_of_le_left (by norm_num))
  set x := 3 * |y - 2| - 2 with hx
  have hw : wedgeHeight x = |y - 2| := by
    rw [wedgeHeight, show (x + 2) / 3 = |y - 2| by rw [hx]; ring, min_eq_right habs,
      max_eq_right (abs_nonneg _)]
  have hu : squeezed x = (x - 2) / 4 := by
    rw [squeezed, min_eq_right (by linarith), max_eq_right (by linarith [abs_nonneg (y - 2)])]
  have hK : (swapIsotopy strandTrack.isotopy).toFun 1 (strandAbscissa y, y) = (x, y) := by
    rw [swapIsotopy_one, ← hq]
    show (strandTrack.isotopy.toFun 1 (y, strandTrack.p y)).swap = _
    rw [strandTrack.isotopy_one_p]
    rfl
  have hu' : |(x - 2) / 4| ≤ 1 := abs_le.2
    ⟨by linarith [abs_nonneg (y - 2)], by linarith⟩
  set u := (x - 2) / 4 with hudef
  have hsel : ∀ w : ℝ, widen 1 u = sin (π / 2 * u) ∧
      eightFactor u * ((2 + w * ovalHeight x - 2) / 4) =
        w * (cos (π / 2 * u) * gain 1 (sin (π / 2 * u))) := fun w => by
    refine ⟨widen_one hu', ?_⟩
    rw [ovalHeight, hu]
    field_simp [(eightFactor_pos u).ne']
    ring
  rw [strandPlacement, transIsotopy_one, stretchIsotopy_one,
    show ((strandAbscissa y, y).1 + min (strandAbscissa y, y).1 0, (strandAbscissa y, y).2) =
      (strandAbscissa y, y) by simp [min_eq_right h0],
    transIsotopy_one, bends, transIsotopy_one, hK, transIsotopy_one]
  rcases le_total 2 y with h | h
  · have hup : upperTrack.isotopy.toFun 1 (x, y) = (x, 2 + ovalHeight x) := by
      have := upperTrack.isotopy_one_p x
      rwa [show upperTrack.p x = y by
        show 2 + wedgeHeight x = y
        rw [hw, abs_of_nonneg (by linarith)]; ring] at this
    rw [hup, lowerTrack.isotopy_one_fixed (Or.inr (Or.inr ?_)), eightShear, shearIsotopy_one]
    · obtain ⟨e1, e2⟩ := hsel 1
      rw [one_mul, one_mul] at e2
      have hθu : θ = π / 2 * u + 2 * π := by
        rw [hθ, hudef, hx, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - 2)]
        ring
      rw [hθu, sin_add_two_pi, cos_add_two_pi]
      exact Prod.ext e1 e2
    · show 2 ≤ 2 + ovalHeight x
      rcases wedgeHeight_or x with e | e
      · rw [← e, hw]; linarith [abs_nonneg (y - 2)]
      · linarith [e.2.1]
  · rw [upperTrack.isotopy_one_fixed (Or.inr (Or.inl h))]
    have hdn : lowerTrack.isotopy.toFun 1 (x, y) = (x, 2 - ovalHeight x) := by
      have := lowerTrack.isotopy_one_p x
      rwa [show lowerTrack.p x = y by
        show 2 - wedgeHeight x = y
        rw [hw, abs_of_nonpos (by linarith)]; ring] at this
    rw [hdn, eightShear, shearIsotopy_one]
    obtain ⟨e1, e2⟩ := hsel (-1)
    have hθu : θ = π - π / 2 * u := by
      rw [hθ, hudef, hx, abs_of_nonpos (by linarith : y - 2 ≤ (0 : ℝ))]
      ring
    rw [hθu, sin_pi_sub, cos_pi_sub, ← e1, ← hudef,
      show eightFactor u * ((2 - ovalHeight x - 2) / 4) =
        eightFactor u * ((2 + -1 * ovalHeight x - 2) / 4) by ring, e2, e1]
    simp

/-! ### The parameters -/

/-- Where a segment of the curl starts, in quarter turns. -/
def curlFrom : Fin 6 → ℝ := ![3 / 2, 5 / 2, 3, -1 / 2, 1 / 2, 1]

/-- How far a segment of the curl runs. -/
def curlFor : Fin 6 → ℝ := ![1, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2]

/-- Where a segment of the strand starts, in quarter turns. -/
def strandFrom : Fin 5 → ℝ := ![3 / 2, 9 / 4, 15 / 4, 1 / 2, 1]

/-- How far a segment of the strand runs. -/
def strandFor : Fin 5 → ℝ := ![3 / 4, 3 / 2, 3 / 4, 1 / 2, 1 / 2]

/-- The parameter on the knot of a point of a segment. -/
def param {m : ℕ} (a b : Fin m → ℝ) (e : Fin m) (s : ℝ) : ℝ := π / 2 * (a e + s * b e)

theorem param_continuousOn {m : ℕ} (a b : Fin m → ℝ) (e : Fin m) :
    ContinuousOn (param a b e) (Icc 0 1) := by
  unfold param
  fun_prop

theorem param_strictMonoOn {m : ℕ} (a b : Fin m → ℝ) {e : Fin m} (hb : 0 < b e) :
    StrictMonoOn (param a b e) (Icc 0 1) := fun s _ t _ h => by
  unfold param
  gcongr

theorem sin_mul_cos_gain (t : ℝ) : sin (2 * t) / 2 = cos t * gain 0 (sin t) := by
  rw [gain_zero, sin_two_mul]
  ring

/-- The curl is placed on the figure-eight. -/
theorem curl_point (pos : Bool) (e : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curlPlacement.toFun 1
        (AffineMap.lineMap ((StandardCurl.curl pos).tail e) ((StandardCurl.curl pos).head e) s) =
      (sin (param curlFrom curlFor e s),
        cos (param curlFrom curlFor e s) * gain 0 (sin (param curlFrom curlFor e s))) := by
  obtain ⟨h0, h1⟩ := hs
  rw [AffineMap.lineMap_apply_module', curlPlacement_one, ← sin_mul_cos_gain]
  unfold param
  fin_cases e <;>
    simp [intPoint, StandardCurl.curlPoints, curlFrom, curlFor]
  · rw [min_eq_right (by linarith)]
    exact Prod.mk.inj (eight_backwards (Or.inl ⟨⟨by linarith, by linarith⟩, by ring⟩) (by ring))
  · rw [min_eq_left (by linarith)]
    exact Prod.mk.inj (eight_backwards
      (Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, by ring⟩)) (by ring))
  · rw [min_eq_left (by linarith)]
    exact Prod.mk.inj (eight_forwards
      (Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, by ring⟩)) (Or.inr (by ring)))
  · rw [min_eq_right (by linarith)]
    exact Prod.mk.inj (eight_forwards (Or.inl ⟨⟨by linarith, by linarith⟩, by ring⟩) (Or.inl (by ring)))
  · rw [min_eq_right (by linarith)]
    exact Prod.mk.inj (eight_forwards
      (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by ring⟩)) (Or.inl (by ring)))
  · rw [min_eq_right (by linarith)]
    exact Prod.mk.inj (eight_backwards
      (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by ring⟩)) (by ring))

/-- The strand is placed on the oval. -/
theorem strand_point (e : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    strandPlacement.toFun 1
        (AffineMap.lineMap (StandardCurl.strand.tail e) (StandardCurl.strand.head e) s) =
      (sin (param strandFrom strandFor e s),
        cos (param strandFrom strandFor e s) * gain 1 (sin (param strandFrom strandFor e s))) := by
  obtain ⟨h0, h1⟩ := hs
  have right : ∀ (j : Fin 6),
      j = 4 ∨ j = 5 → e.val + 1 = j.val →
      strandPlacement.toFun 1
          (AffineMap.lineMap (StandardCurl.strand.tail e) (StandardCurl.strand.head e) s) =
        (sin (param strandFrom strandFor e s),
          cos (param strandFrom strandFor e s) *
            gain 1 (sin (param strandFrom strandFor e s))) := by
    intro j hj he
    have hseg : AffineMap.lineMap (StandardCurl.strand.tail e) (StandardCurl.strand.head e) s =
        AffineMap.lineMap ((StandardCurl.curl true).tail j) ((StandardCurl.curl true).head j) s ∧
        param strandFrom strandFor e s = param curlFrom curlFor j s ∧
        π / 4 ≤ param curlFrom curlFor j s ∧ param curlFrom curlFor j s ≤ 3 * π / 4 := by
      have hp : 0 ≤ π * s := mul_nonneg pi_pos.le h0
      have hp' : π * s ≤ π := mul_le_of_le_one_right pi_pos.le h1
      rcases hj with rfl | rfl <;> fin_cases e <;>
        simp [intPoint, StandardCurl.curlPoints, StandardCurl.strandPoints, param, curlFrom,
          curlFor, strandFrom, strandFor] at he ⊢ <;>
        constructor <;> linarith
    obtain ⟨el, ep, hlo, hhi⟩ := hseg
    rw [el, ep, placements_eq ?_, curl_point true j ⟨h0, h1⟩, gain_of_ge _ (half_le_sin hlo hhi),
      gain_of_ge _ (half_le_sin hlo hhi)]
    rintro ⟨⟨-, h⟩, -⟩
    rw [AffineMap.lineMap_apply_module'] at h
    rcases hj with rfl | rfl <;> simp [intPoint, StandardCurl.curlPoints] at h <;> linarith
  fin_cases e
  · rw [AffineMap.lineMap_apply_module']
    refine Eq.trans (congrArg _ ?_) (strandPlacement_left (y := s) ⟨h0, by linarith⟩ ?_)
    · simp [intPoint, StandardCurl.strandPoints, strandAbscissa]
      rw [max_eq_left (by linarith : s ≤ 4 - s), max_eq_right (by linarith), min_eq_right
        (by linarith)]
      ring
    · simp [param, strandFrom, strandFor]
      ring
  · rw [AffineMap.lineMap_apply_module']
    refine Eq.trans (congrArg _ ?_)
      (strandPlacement_left (y := 1 + 2 * s) ⟨by linarith, by linarith⟩ ?_)
    · simp [intPoint, StandardCurl.strandPoints, strandAbscissa]
      refine ⟨?_, by ring⟩
      rw [max_eq_left (max_le (by linarith) (by linarith)), min_eq_right (by norm_num)]
    · simp [param, strandFrom, strandFor]
      ring
  · rw [AffineMap.lineMap_apply_module']
    refine Eq.trans (congrArg _ ?_)
      (strandPlacement_left (y := 3 + s) ⟨by linarith, by linarith⟩ ?_)
    · simp [intPoint, StandardCurl.strandPoints, strandAbscissa]
      refine ⟨?_, by ring⟩
      rw [max_eq_right (by linarith : 4 - (3 + s) ≤ 3 + s), max_eq_right (by linarith),
        min_eq_right (by linarith)]
      ring
    · simp [param, strandFrom, strandFor]
      ring
  · exact right 4 (Or.inl rfl) rfl
  · exact right 5 (Or.inr rfl) rfl

/-! ### The drawn knots -/

/-- The knot of the stage `s` is covered by segments whose parameters follow each other round. -/
theorem exists_param {m : ℕ} (a b : Fin m → ℝ) (hb : ∀ e, 0 < b e) (lo : ℝ) (v : ℝ)
    (hcov : ∀ q, lo ≤ q → q ≤ lo + 4 → ∃ e, a e ≤ q ∧ q ≤ a e + b e ∨
      a e + 4 ≤ q ∧ q ≤ a e + 4 + b e) (i : Fin 1) (θ : ℝ) :
    ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, knot v i θ = knot v (0 : Fin 1) (param a b e s) := by
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := (periodic_curve v).exists_mem_Ico two_pi_pos θ (π / 2 * lo)
  have hq0 : lo ≤ 2 * t / π := (le_div_iff₀ pi_pos).2 (by linarith)
  have hq1 : 2 * t / π ≤ lo + 4 := (div_le_iff₀ pi_pos).2 (by linarith)
  obtain ⟨e, he⟩ := hcov _ hq0 hq1
  have hpi : π / 2 * (2 * t / π) = t := by field_simp
  rcases he with ⟨l, r⟩ | ⟨l, r⟩
  · obtain ⟨s, hs, hst⟩ := exists_affine_eq (hb e) l r
    refine ⟨e, s, hs, ?_⟩
    show curve v θ = curve v (π / 2 * (a e + s * b e))
    rw [hst, hpi, ht]
  · obtain ⟨s, hs, hst⟩ := exists_affine_eq (hb e) l r
    refine ⟨e, s, hs, ?_⟩
    show curve v θ = curve v (π / 2 * (a e + s * b e))
    rw [ht, ← periodic_curve v (π / 2 * (a e + s * b e))]
    congr 1
    rw [show π / 2 * (a e + s * b e) + 2 * π = π / 2 * (a e + 4 + s * b e) by ring, hst, hpi]

/-- The stage at the time `τ`: the oval first, the figure-eight at the end. -/
def stage (τ : ℝ) : ℝ := smoothTransition (2 - 3 * τ)

theorem stage_mem (τ : ℝ) : stage τ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem stage_of_le {τ : ℝ} (h : τ ≤ 1 / 3) : stage τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem stage_of_ge {τ : ℝ} (h : 2 / 3 ≤ τ) : stage τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem draws_strand :
    Draws StandardCurl.strand (knot (stage 0)) (strandPlacement.toFun 1) := by
  rw [stage_of_le (by norm_num)]
  refine ⟨⟨_, fun _ => rfl⟩,
    ⟨_, plane_isProjectionOf (s := 1) ⟨zero_le_one, le_rfl⟩ (by norm_num)⟩,
    fun _ => (0 : Fin 1), param strandFrom strandFor,
    fun e => ⟨param_continuousOn _ _ e,
      param_strictMonoOn _ _ (by fin_cases e <;> norm_num [strandFor]),
      fun s hs => (strand_point e hs).symm⟩,
    fun e e' h => ?_, fun i θ => ?_, fun c => c.elim0⟩
  · show curve 1 _ = curve 1 _
    fin_cases e <;> fin_cases e' <;>
      first
        | (exfalso; simp [intPoint, StandardCurl.strandPoints] at h; done)
        | (congr 1; simp [param, strandFrom, strandFor]; norm_num; done)
        | (rw [← periodic_curve 1 (param strandFrom strandFor _ 0)]
           congr 1
           simp [param, strandFrom, strandFor]
           ring)
  · refine exists_param _ _ (fun e => by fin_cases e <;> norm_num [strandFor]) (1 / 2) 1
      (fun q h₀ h₄ => ?_) i θ
    rcases le_or_gt q 1 with h | h
    · exact ⟨3, Or.inl (by simp [strandFrom, strandFor]; constructor <;> linarith)⟩
    rcases le_or_gt q (3 / 2) with h | h
    · exact ⟨4, Or.inl (by simp [strandFrom, strandFor]; constructor <;> linarith)⟩
    rcases le_or_gt q (9 / 4) with h | h
    · exact ⟨0, Or.inl (by simp [strandFrom, strandFor]; constructor <;> linarith)⟩
    rcases le_or_gt q (15 / 4) with h | h
    · exact ⟨1, Or.inl (by simp [strandFrom, strandFor]; constructor <;> linarith)⟩
    · exact ⟨2, Or.inl (by simp [strandFrom, strandFor]; constructor <;> linarith)⟩

theorem draws_curl :
    Draws (StandardCurl.curl true) (knot (stage 1)) (curlPlacement.toFun 1) := by
  rw [stage_of_ge (by norm_num)]
  refine ⟨⟨_, fun _ => rfl⟩,
    ⟨_, plane_isProjectionOf (s := 0) ⟨le_rfl, zero_le_one⟩ (by norm_num)⟩,
    fun _ => (0 : Fin 1), param curlFrom curlFor,
    fun e => ⟨param_continuousOn _ _ e,
      param_strictMonoOn _ _ (by fin_cases e <;> norm_num [curlFor]),
      fun s hs => (curl_point true e hs).symm⟩,
    fun e e' h => ?_, fun i θ => ?_, fun c s hs s' hs' h => ?_⟩
  · show curve 0 _ = curve 0 _
    fin_cases e <;> fin_cases e' <;>
      first
        | (exfalso; simp [intPoint, StandardCurl.curlPoints, Prod.ext_iff] at h <;> norm_num at h <;> done)
        | (congr 1; simp [param, curlFrom, curlFor]; norm_num; done)
        | (rw [← periodic_curve 0 (param curlFrom curlFor _ 0)]
           congr 1
           simp [param, curlFrom, curlFor]
           ring)
  · refine exists_param _ _ (fun e => by fin_cases e <;> norm_num [curlFor]) (1 / 2) 0
      (fun q h₀ h₄ => ?_) i θ
    rcases le_or_gt q 1 with h | h
    · exact ⟨4, Or.inl (by simp [curlFrom, curlFor]; constructor <;> linarith)⟩
    rcases le_or_gt q (3 / 2) with h | h
    · exact ⟨5, Or.inl (by simp [curlFrom, curlFor]; constructor <;> linarith)⟩
    rcases le_or_gt q (5 / 2) with h | h
    · exact ⟨0, Or.inl (by simp [curlFrom, curlFor]; constructor <;> linarith)⟩
    rcases le_or_gt q 3 with h | h
    · exact ⟨1, Or.inl (by simp [curlFrom, curlFor]; constructor <;> linarith)⟩
    rcases le_or_gt q (7 / 2) with h | h
    · exact ⟨2, Or.inl (by simp [curlFrom, curlFor]; constructor <;> linarith)⟩
    · exact ⟨3, Or.inr (by simp [curlFrom, curlFor]; constructor <;> linarith)⟩
  · simp [AffineMap.lineMap_apply_module', intPoint, StandardCurl.curlPoints, Prod.ext_iff] at h
    obtain ⟨rfl, rfl⟩ : s = 1 / 2 ∧ s' = 1 / 2 := ⟨by linarith, by linarith⟩
    show cos (param curlFrom curlFor (0 : Fin 6) (1 / 2)) <
      cos (param curlFrom curlFor (3 : Fin 6) (1 / 2))
    rw [show param curlFrom curlFor (0 : Fin 6) (1 / 2) = π by
        simp [param, curlFrom, curlFor]; ring,
      show param curlFrom curlFor (3 : Fin 6) (1 / 2) = 0 by
        simp [param, curlFrom, curlFor]; ring, cos_pi, cos_zero]
    norm_num

/-- The oval, drawn by the standard strand. -/
def source : DrawnLink where
  diagram := StandardCurl.strand
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := knot (stage 0)
  chart := strandPlacement.toFun 1
  draws := draws_strand

/-- The figure-eight, drawn by the standard positive curl. -/
def target : DrawnLink where
  diagram := StandardCurl.curl true
  uncoloured _ := rfl
  apart e e' h := by
    simp only [DrawnDiagram.IsPlain]
    fin_cases e <;> fin_cases e' <;>
      simp [intPoint_injective.eq_iff, StandardCurl.curlPoints] at h ⊢
  numComponents := 1
  link := knot (stage 1)
  chart := curlPlacement.toFun 1
  draws := draws_curl

/-! ### The event -/

theorem contDiff_family (i : Fin 1) : ContDiff ℝ ∞ fun p : ℝ × ℝ => knot (stage p.1) i p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (stage p.1, p.2) :=
    (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_fst))).prodMk contDiff_snd
  exact contDiff_curve.comp h

/-- The cobordism of the family. -/
def kinkMovie : LinkCobordism source.link target.link :=
  LinkCobordism.ofFamily (fun τ => knot (stage τ)) contDiff_family (ε := 1 / 3) (by norm_num)
    (fun τ hτ => by simp only [stage_of_le hτ.le, stage_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)])
    fun τ hτ => by
      simp only [stage_of_ge (show (2 : ℝ) / 3 ≤ τ by linarith),
        stage_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]

theorem stage_unique {a b : ℝ} (ha : stage a = 8 / 9) (hb : stage b = 8 / 9) : a = b := by
  have mem : ∀ c, stage c = 8 / 9 → 2 - 3 * c ∈ Icc (0 : ℝ) 1 := fun c hc => by
    constructor <;> by_contra h <;> push Not at h
    · rw [stage, smoothTransition.zero_of_nonpos h.le] at hc
      norm_num at hc
    · rw [stage, smoothTransition.one_of_one_le h.le] at hc
      norm_num at hc
  have := SweepAround.Witnesses.smoothTransition_strictMonoOn.injOn (mem a ha) (mem b hb)
    (ha.trans hb.symm)
  linarith

/-- The points that move lie over the disc. -/
theorem moving_mem_disc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : sin θ ≤ 1 / 2) :
    planeProj (curve v θ) ∈ source.chart '' StandardCurl.disc := by
  set u := 2 / π * arcsin (sin θ) with hu
  have hx := neg_one_le_sin θ
  have hsin : sin (π / 2 * u) = sin θ := by
    rw [hu, show π / 2 * (2 / π * arcsin (sin θ)) = arcsin (sin θ) by field_simp]
    exact sin_arcsin hx (sin_le_one θ)
  have hu1 : -1 ≤ u := by
    rw [hu]
    have := neg_pi_div_two_le_arcsin (sin θ)
    have h2 : 0 < 2 / π := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h2.le, div_mul_cancel₀ (2 : ℝ) pi_ne_zero]
  have hu2 : u ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have : sin θ ≤ sin (π / 6) := by rwa [sin_pi_div_six]
    rw [← hsin] at this
    have h' := sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := π / 2 * u)
      (by linarith [pi_pos]) (by
        rw [hu, show π / 2 * (2 / π * arcsin (sin θ)) = arcsin (sin θ) by field_simp]
        exact arcsin_le_pi_div_two _) (by nlinarith [pi_pos])
    linarith
  set w : ℝ := cos θ * gain v (sin θ) / eightFactor u with hw
  have habs : |w| ≤ 1 / 2 := by
    rw [hw, abs_div, abs_of_pos (eightFactor_pos u), div_le_iff₀ (eightFactor_pos u)]
    nlinarith [abs_height_le hv hθ, one_le_eightFactor u]
  obtain ⟨hw1, hw2⟩ := abs_le.1 habs
  let z := (bends.toFun 1).symm (2 + 4 * u, 2 + 4 * w)
  have hz : bends.toFun 1 z = (2 + 4 * u, 2 + 4 * w) := (bends.toFun 1).apply_symm_apply _
  have hzR : z ∈ Icc (-8 / 3 : ℝ) 4 ×ˢ Icc (0 : ℝ) 4 := by
    by_cases h : z ∈ Ioo (-8 / 3 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 4
    · exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    · rw [show z = (2 + 4 * u, 2 + 4 * w) from (bends_fixed h).symm.trans hz]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let p := (stretchIsotopy.toFun 1).symm z
  have hp : stretchIsotopy.toFun 1 p = z := (stretchIsotopy.toFun 1).apply_symm_apply _
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hzR
    rw [← hp, stretchIsotopy_one] at a1 a2 a3 a4
    have hb : -4 / 3 ≤ p.1 ∧ p.1 ≤ 4 := by
      rcases le_total p.1 0 with h | h
      · rw [min_eq_left h] at a1 a2
        constructor <;> linarith
      · rw [min_eq_right h] at a1 a2
        constructor <;> linarith
    show (p.1 - 4 / 3) ^ 2 + (p.2 - 2) ^ 2 ≤ (10 / 3) ^ 2
    nlinarith [mul_nonneg (show 0 ≤ p.1 + 4 / 3 by linarith) (show 0 ≤ 4 - p.1 by linarith),
      mul_nonneg a3 (sub_nonneg.2 a4)]
  · show strandPlacement.toFun 1 p = _
    rw [strandPlacement, transIsotopy_one, hp, transIsotopy_one, hz, eightShear, shearIsotopy_one]
    have e1 : (2 + 4 * u - 2) / 4 = u := by ring
    have e2 : (2 + 4 * w - 2) / 4 = w := by ring
    simp only [e1, e2]
    rw [widen_one (abs_le.2 ⟨hu1, by linarith⟩), hsin]
    refine Prod.ext rfl ?_
    show eightFactor u * w = cos θ * gain v (sin θ)
    rw [hw, mul_div_cancel₀ _ (eightFactor_pos u).ne']

/-- Away from the cylinder over the disc nothing moves. -/
theorem kinkMovie_static (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : planeProj x ∉ source.chart '' StandardCurl.disc) :
    (x, τ) ∈ kinkMovie.carrier ↔ x ∈ source.link.carrier := by
  have key : ∀ v w, v ∈ Icc (0 : ℝ) 1 → x ∈ (knot v).carrier → x ∈ (knot w).carrier := by
    intro v w hv h
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 h
    have hθ : 1 / 2 ≤ sin θ := le_of_not_ge fun h' => hx (moving_mem_disc hv h')
    exact Set.mem_iUnion.2 ⟨i, θ, by rw [knot_apply, knot_apply, curve_of_ge w hθ,
      curve_of_ge v hθ]⟩
  exact ⟨key _ _ (stage_mem τ), key _ _ (stage_mem 0)⟩

/-- The family reaches the cusp at some time. -/
theorem exists_cusp : ∃ τ ∈ Icc (0 : ℝ) 1, stage τ = 8 / 9 :=
  intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    (show ContinuousOn stage (Icc 0 1) from
      (smoothTransition.continuous.comp (by fun_prop)).continuousOn)
    (show (8 / 9 : ℝ) ∈ Icc (stage 1) (stage 0) by
      rw [stage_of_ge (by norm_num), stage_of_le (by norm_num)]
      constructor <;> norm_num)

/-- No link with the points of the cusp has a regular projection: at the tip a parametrisation
runs vertically. -/
theorem cusp_not_regular (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : L.carrier = (knot (8 / 9)).carrier) (P : Diagram.PlaneDiagram 1) :
    ¬ P.IsProjectionOf L := by
  rintro ⟨hP, -⟩
  have hpt : ∀ θ, ∃ φ, L (0 : Fin 1) θ = curve (8 / 9) φ := fun θ => by
    obtain ⟨i, φ, hφ⟩ := Set.mem_iUnion.1 (hL.le (Set.mem_iUnion.2 ⟨0, θ, rfl⟩))
    exact ⟨φ, hφ.symm⟩
  obtain ⟨j, θ₀, hθ₀⟩ := Set.mem_iUnion.1 (hL.ge
    (Set.mem_iUnion.2 ⟨(0 : Fin 1), -(π / 2), rfl⟩))
  obtain rfl := Subsingleton.elim j 0
  have hval : ∀ k, L (0 : Fin 1) θ₀ k = curve (8 / 9) (-(π / 2)) k := fun k =>
    congrFun (congrArg WithLp.ofLp hθ₀) k
  let X := fun θ => L (0 : Fin 1) θ 0
  let Z := fun θ => L (0 : Fin 1) θ 2
  have hX0 : X θ₀ = -1 := (hval 0).trans (by simp [curve])
  have hZ0 : Z θ₀ = 0 := (hval 2).trans (by simp [curve])
  have hY : (fun θ => L (0 : Fin 1) θ 1) = fun θ => Z θ * gain (8 / 9) (X θ) := funext fun θ => by
    obtain ⟨φ, hφ⟩ := hpt θ
    simp [X, Z, hφ, curve]
  have hmin : IsLocalMin X θ₀ := Filter.Eventually.of_forall fun θ => by
    obtain ⟨φ, hφ⟩ := hpt θ
    rw [hX0]
    simpa [X, hφ, curve] using neg_one_le_sin φ
  have hd : ∀ k, DifferentiableAt ℝ (fun θ => L (0 : Fin 1) θ k) θ₀ := fun k =>
    ((contDiff_euclidean.1 (L.contDiff 0) k).differentiable (by simp)) θ₀
  have hg : DifferentiableAt ℝ (fun θ => gain (8 / 9) (X θ)) θ₀ :=
    ((contDiff_gain_apply (8 / 9)).differentiable (by simp) _).comp θ₀ (hd 0)
  have hdy : deriv (fun θ => L (0 : Fin 1) θ 1) θ₀ = 0 := by
    rw [hY, deriv_fun_mul (hd 2) hg, show L (0 : Fin 1) θ₀ 2 = 0 from hZ0, hX0,
      gain_of_nonpos _ (by norm_num)]
    norm_num
  refine P.deriv_ne_zero 0 θ₀ ?_
  have e : P (0 : Fin 1) = fun θ => !₂[X θ, L (0 : Fin 1) θ 1] := funext fun θ => hP 0 θ
  have hv : HasDerivAt (fun θ => (!₂[X θ, L (0 : Fin 1) θ 1] : EuclideanSpace ℝ (Fin 2)))
      (!₂[deriv X θ₀, deriv (fun θ => L (0 : Fin 1) θ 1) θ₀] : EuclideanSpace ℝ (Fin 2)) θ₀ := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · exact (hd 0).hasDerivAt
    · exact (hd 1).hasDerivAt
  rw [e, hv.deriv, hdy, hmin.deriv_eq_zero]
  ext k
  fin_cases k <;> rfl

end FoamCat.FirstMove

end
