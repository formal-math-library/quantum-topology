/-
The two plumbed bands in the coordinates of the cut standard torus.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TorusPoint
import Canon.Lemmas.FurtherTheory.RhoInvariant.CircleTurn
import Canon.Lemmas.Knot.CassonGordon.TwistBands

/-!
# Coordinates of the two plumbed bands

With `(a, s)` the coordinates of the standard torus, `α = a + π / 2`, let `u` be the turn of `α`
that sends the two ends of the cut on the axis of symmetry to the ends of the hole of the bands
and `π / 2` to `π`, and let `v` be the turn of `s` by `tan (v / 2) = K (α) tan (s / 2)`.  For
`K² = (1575 / 96) (189 - 65 cos α) / e (α)` the part beyond the cut goes exactly onto the hole.
The oval `a = 0` goes onto `u = π` and the rim `s = π` onto `v = π`, the cores of the bands.

Route: the identity `FurtherTheory.Rho.hole_mul_eq` of the two defining inequalities.

## Main definitions

* `FurtherTheory.Rho.bandCoord`: the map of the coordinates.
* `FurtherTheory.Rho.bandPoint`: the point of the torus of the bands.

## Main results

* `FurtherTheory.Rho.bandPoint_mem_surface_iff`: the bands are the cut torus.
* `FurtherTheory.Rho.exists_bandHomeomorph`: the homeomorphism.
* `FurtherTheory.Rho.injective_fderiv_bandPoint`: it is an immersion in the coordinates.
-/

open Real Set Function Metric Topology
open Knot Knot.TwistModel
open FarTopology.Rank.Base (torusPoint torusPoint_mem axisDist)
open Surface (StandardCut.carrier standard)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Rho

/-- The turn of the coordinate about the axis. -/
def longTurn (x : ℝ) : ℝ := turn (-79 / 2) (-9 / 8) (81 / 2) (-1 / 8) x

/-- The squared modulus of the correction of `longTurn`. -/
def longModulus (x : ℝ) : ℝ :=
  turnRe (-79 / 2) (-9 / 8) (81 / 2) x ^ 2 + turnIm (-79 / 2) (-9 / 8) (-1 / 8) x ^ 2

/-- The factor `K` by which the half angle of the oval is stretched. -/
def slope (x : ℝ) : ℝ := √(1575 / 96 * (189 - 65 * cos x) / longModulus x)

/-- The two angles on the torus of the bands of the point with coordinates `(a, s)`. -/
def bandCoord (p : ℝ × ℝ) : ℝ × ℝ :=
  (longTurn (p.1 + π / 2), turn ((1 - slope (p.1 + π / 2)) / 2) 0
    ((1 + slope (p.1 + π / 2)) / 2) 0 p.2)

/-- The point of the torus of the bands with given real angles. -/
def torusAngle (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  anglePoint (Circle.exp q.1, Circle.exp q.2)

/-- The point of the torus of the bands with coordinates `(a, s)`. -/
def bandPoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := torusAngle (bandCoord p)

/-- The constants of the first turn are admissible. -/
theorem long_admissible :
    (0 : ℝ) < 81 / 2 ∧ ((-79 / 2 : ℝ) ^ 2 + (-9 / 8) ^ 2 < (81 / 2) ^ 2) := by
  norm_num

/-- The modulus is positive. -/
theorem longModulus_pos (x : ℝ) : 0 < longModulus x := by
  have := turnRe_pos long_admissible.1 long_admissible.2 x
  unfold longModulus
  positivity

/-- The factor is positive. -/
theorem slope_pos (x : ℝ) : 0 < slope x :=
  sqrt_pos.2 (div_pos (by linarith [cos_le_one x]) (longModulus_pos x))

/-- The constants of the second turn are admissible. -/
theorem oval_admissible (x : ℝ) : 0 < (1 + slope x) / 2 ∧
    ((1 - slope x) / 2) ^ 2 + (0 : ℝ) ^ 2 < ((1 + slope x) / 2) ^ 2 := by
  have := slope_pos x
  exact ⟨by linarith, by nlinarith⟩

/-- The square of the factor. -/
theorem sq_slope_mul (x : ℝ) : slope x ^ 2 * longModulus x = 1575 / 96 * (189 - 65 * cos x) := by
  rw [slope, sq_sqrt (div_nonneg (by linarith [cos_le_one x]) (longModulus_pos x).le),
    div_mul_cancel₀ _ (longModulus_pos x).ne']

/-- The modulus is linear in the cosine and the sine. -/
theorem longModulus_eq (x : ℝ) :
    longModulus x = 101 * (1 - sin x) + 1575 / 32 * (63 - 65 * cos x) := by
  simp only [longModulus, turnRe, turnIm]
  linear_combination ((-79 / 2 : ℝ) ^ 2 + (-9 / 8) ^ 2) * sin_sq_add_cos_sq x

/-- **The hole and the cut.** -/
theorem hole_mul_eq (p : ℝ × ℝ) :
    ∃ e > 0, (4 / 101 - (1 + cos (bandCoord p).1) * (1 + cos (bandCoord p).2)) * e =
      Surface.StandardCut.level 1 - torusPoint p 0 := by
  obtain ⟨a, s⟩ := p
  set x := a + π / 2
  set K := slope x
  have h1 := one_add_cos_turn (d := (-1 / 8 : ℝ)) long_admissible.1 long_admissible.2 x
  have h2 := one_add_cos_turn (d := (0 : ℝ)) (oval_admissible x).1 (oval_admissible x).2 s
  have hC : cos s = cos (s / 2) ^ 2 - sin (s / 2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ s two_ne_zero]
  have hS : sin s = 2 * sin (s / 2) * cos (s / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ s two_ne_zero]
  have hx : sin x = 1 - (cos (x / 2) - sin (x / 2)) ^ 2 := by
    rw [show sin x = 2 * sin (x / 2) * cos (x / 2) by
      rw [← sin_two_mul, mul_div_cancel₀ x two_ne_zero]]
    linear_combination sin_sq_add_cos_sq (x / 2)
  set g := turnRe ((1 - K) / 2) 0 ((1 + K) / 2) s ^ 2 + turnIm ((1 - K) / 2) 0 0 s ^ 2 with hg
  have hge : g = cos (s / 2) ^ 2 + K ^ 2 * sin (s / 2) ^ 2 := by
    simp only [hg, turnRe, turnIm]
    rw [hC, hS]
    have hu := sin_sq_add_cos_sq (s / 2)
    have hrw : (1 + K) / 2 + (1 - K) / 2 * (cos (s / 2) ^ 2 - sin (s / 2) ^ 2) +
        0 * (2 * sin (s / 2) * cos (s / 2)) = cos (s / 2) ^ 2 + K * sin (s / 2) ^ 2 := by
      linear_combination (-(1 + K) / 2) * hu
    rw [hrw]
    linear_combination (cos (s / 2) ^ 2 + K ^ 2 * sin (s / 2) ^ 2) * hu
  have hgpos : 0 < g := by
    have := turnRe_pos (oval_admissible x).1 (oval_admissible x).2 s
    positivity
  refine ⟨101 * longModulus x * g * 96 / (4 * 1575 * 195), by
    have := longModulus_pos x; positivity, ?_⟩
  have hL : Surface.StandardCut.level 1 = 63 / 65 := by
    norm_num [Surface.StandardCut.level, Surface.StandardCut.param]
  have hsin : sin a = -cos x := by rw [cos_add_pi_div_two, neg_neg]
  rw [hL, show torusPoint (a, s) 0 = -(axisDist s * sin a) from rfl, hsin, axisDist, hC]
  show (4 / 101 - (1 + cos (longTurn x)) * (1 + cos (turn ((1 - K) / 2) 0 ((1 + K) / 2) 0 s)))
      * _ = _
  have hprod : (1 + cos (longTurn x)) * longModulus x = 2 * (1 - sin x) := by
    rw [hx]
    simp only [longTurn, longModulus]
    rw [h1]
    ring
  have hprod' : (1 + cos (turn ((1 - K) / 2) 0 ((1 + K) / 2) 0 s)) * g =
      2 * cos (s / 2) ^ 2 := by
    rw [hg, h2]
    ring
  linear_combination
    (-(101 * 96) * (1 + cos (turn ((1 - K) / 2) 0 ((1 + K) / 2) 0 s)) * g / (4 * 1575 * 195)) *
        hprod +
    (-(101 * 96) * 2 * (1 - sin x) / (4 * 1575 * 195)) * hprod' +
    (4 / 101 * (101 * 96) * longModulus x / (4 * 1575 * 195)) * hge +
    (4 / 101 * (101 * 96) * sin (s / 2) ^ 2 / (4 * 1575 * 195)) * sq_slope_mul x +
    (4 / 101 * (101 * 96) * cos (s / 2) ^ 2 / (4 * 1575 * 195)) * longModulus_eq x +
    (63 / 65 - cos x * (2 / 3)) * sin_sq_add_cos_sq (s / 2)

/-- The coordinates of the point. -/
theorem torusAngle_apply (q : ℝ × ℝ) :
    torusAngle q = !₂[-((2 - sin q.2) * cos q.1), -((2 - sin q.2) * sin q.1), cos q.2] := by
  ext i
  fin_cases i <;> simp [torusAngle, anglePoint] <;> ring

/-- The value of the hole function. -/
theorem holeFun_bandPoint (p : ℝ × ℝ) : holeFun (bandPoint p) = (2 - sin (bandCoord p).2) *
    (4 / 101 - (1 + cos (bandCoord p).1) * (1 + cos (bandCoord p).2)) := by
  rw [bandPoint, torusAngle, holeFun_anglePoint]
  simp

/-- **The cut torus goes onto the bands.** -/
theorem bandPoint_mem_surface_iff (p : ℝ × ℝ) :
    bandPoint p ∈ surface ↔ torusPoint p 0 ≤ Surface.StandardCut.level 1 := by
  obtain ⟨e, he, h⟩ := hole_mul_eq p
  rw [← sub_nonneg (a := Surface.StandardCut.level 1), ← h, mul_nonneg_iff_of_pos_right he,
    bandPoint, torusAngle, anglePoint_mem_surface_iff, sub_nonneg]
  simp [angleSet]

/-- **The section goes onto the edge.** -/
theorem bandPoint_mem_edge_iff (p : ℝ × ℝ) :
    bandPoint p ∈ edgeKnot.carrier ↔ torusPoint p 0 = Surface.StandardCut.level 1 := by
  obtain ⟨e, he, h⟩ := hole_mul_eq p
  have h2 : (2 : ℝ) - sin (bandCoord p).2 ≠ 0 := by linarith [sin_le_one (bandCoord p).2]
  rw [carrier_edgeKnot, mem_ofPred_eq, bandPoint, torusAngle, levelFun_anglePoint,
    ← torusAngle, ← bandPoint, holeFun_bandPoint, eq_comm (a := torusPoint p 0),
    ← sub_eq_zero (a := Surface.StandardCut.level 1), ← h]
  simp [h2, he.ne']

/-- The coordinates are smooth. -/
theorem contDiff_bandCoord : ContDiff ℝ ∞ bandCoord := by
  have hlm : ContDiff ℝ ∞ longModulus := by
    unfold longModulus turnRe turnIm
    fun_prop
  have hK : ContDiff ℝ ∞ slope := by
    unfold slope
    exact ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_cos))).div hlm
      fun x => (longModulus_pos x).ne').sqrt fun x =>
        (div_pos (by linarith [cos_le_one x]) (longModulus_pos x)).ne'
  have hL : ContDiff ℝ ∞ longTurn := by
    unfold longTurn turn
    refine contDiff_id.add (contDiff_const.mul (contDiff_arctan.comp ?_))
    refine ContDiff.div ?_ ?_ fun x => (turnRe_pos long_admissible.1 long_admissible.2 x).ne'
    · unfold turnIm; fun_prop
    · unfold turnRe; fun_prop
  have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 + π / 2 := contDiff_fst.add contDiff_const
  have hK' : ContDiff ℝ ∞ fun p : ℝ × ℝ => slope (p.1 + π / 2) := hK.comp hα
  refine (hL.comp hα).prodMk (contDiff_snd.add (contDiff_const.mul (contDiff_arctan.comp ?_)))
  refine ContDiff.div ?_ ?_ fun p => (turnRe_pos (oval_admissible _).1 (oval_admissible _).2 _).ne'
  · unfold turnIm; fun_prop
  · unfold turnRe; fun_prop

/-- The point depends smoothly on the coordinates. -/
theorem contDiff_bandPoint : ContDiff ℝ ∞ bandPoint := by
  have h : ContDiff ℝ ∞ torusAngle := by
    rw [funext torusAngle_apply, contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact h.comp contDiff_bandCoord

/-- **The point and the coordinates of the standard torus determine one another.** -/
theorem bandPoint_eq_iff (p q : ℝ × ℝ) : bandPoint p = bandPoint q ↔
    torusPoint p = torusPoint q := by
  obtain ⟨a, s⟩ := p
  obtain ⟨a', s'⟩ := q
  have hshift : ∀ (a s : ℝ) (m l : ℤ), bandPoint (a + m * (2 * π), s + l * (2 * π)) =
      bandPoint (a, s) := fun a s m l => by
    have hk : slope (a + π / 2 + m * (2 * π)) = slope (a + π / 2) := by
      simp only [slope, longModulus, turnRe, turnIm, cos_add_int_mul_two_pi,
        sin_add_int_mul_two_pi]
    simp only [bandPoint, bandCoord, torusAngle, add_right_comm a _ (π / 2), hk, turn_add_int,
      longTurn]
    congr 2 <;> exact Circle.exp_eq_exp.2 ⟨_, rfl⟩
  constructor
  · intro h
    have h1 := Prod.ext_iff.1 (anglePoint_injective h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.1
    obtain rfl : a = a' + m * (2 * π) := by
      have := (strictMono_turn (d := (-1 / 8 : ℝ)) long_admissible.1 long_admissible.2).injective
        (a₁ := a + π / 2) (a₂ := a' + π / 2 + m * (2 * π)) (by rw [turn_add_int]; exact hm)
      linarith
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h1.2
    have hk : slope (a' + m * (2 * π) + π / 2) = slope (a' + π / 2) := by
      simp only [slope, longModulus, turnRe, turnIm, add_right_comm a' _ (π / 2),
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    simp only [bandCoord, hk] at hl
    obtain rfl : s = s' + l * (2 * π) :=
      (strictMono_turn (d := (0 : ℝ)) (oval_admissible _).1 (oval_admissible _).2).injective
        (by rw [turn_add_int]; exact hl)
    simp [torusPoint, FarTopology.Rank.Base.axisHeight, axisDist, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  · intro h
    obtain ⟨⟨m, hm⟩, l, hl⟩ := FarTopology.Rank.Base.eq_of_torusPoint_eq h
    rw [show a = a' + m * (2 * π) by linarith, show s = s' + l * (2 * π) by linarith, hshift]

/-- Every point of the torus of the bands is the point of some coordinates. -/
theorem exists_bandPoint_eq (p : Circle × Circle) : ∃ q, bandPoint q = anglePoint p := by
  obtain ⟨x, hx⟩ := turn_surjective (d := (-1 / 8 : ℝ)) long_admissible.1 long_admissible.2
    (Complex.arg p.1)
  obtain ⟨s, hs⟩ := turn_surjective (d := (0 : ℝ)) (oval_admissible x).1 (oval_admissible x).2
    (Complex.arg p.2)
  refine ⟨(x - π / 2, s), ?_⟩
  simp only [bandPoint, torusAngle, bandCoord, sub_add_cancel, longTurn, hx, hs, Circle.exp_arg]

/-- Every point of the standard torus has coordinates in a square of side `2π`. -/
theorem exists_torusPoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standard 1) :
    ∃ p ∈ Icc (-π) π ×ˢ Icc (-π) π, torusPoint p = x := by
  rw [Surface.mem_standard_iff, Fin.prod_univ_one] at hx
  have hh : Surface.holeCentre 1 (0 : Fin 1) = 0 ∧ Surface.holeRadius 1 = 1 / 3 := by
    constructor <;> norm_num [Surface.holeCentre, Surface.holeRadius]
  rw [hh.1, hh.2, sub_zero] at hx
  set d := √(x 0 ^ 2 + x 1 ^ 2)
  have hd2 : d ^ 2 = x 0 ^ 2 + x 1 ^ 2 := sq_sqrt (by positivity)
  rw [show 1 - x 0 ^ 2 - x 1 ^ 2 = 1 - d ^ 2 by linarith, ← hd2] at hx
  have hd : 0 < d := by
    refine (sqrt_nonneg _).lt_of_ne' fun h0 => ?_
    change d = 0 at h0
    rw [h0] at hx
    nlinarith [sq_nonneg (x 2)]
  have hf : 0 < (1 + d) * (d + 1 / 3) := by positivity
  have ha : (x 1 / d) ^ 2 + (-(x 0 / d)) ^ 2 = 1 := by
    field_simp
    linarith
  set r := √((1 + d) * (d + 1 / 3))
  have hr : 0 < r := sqrt_pos.2 hf
  have hs : (3 * d - 2) ^ 2 + (3 * x 2 / r) ^ 2 = 1 := by
    rw [div_pow, sq_sqrt hf.le]
    field_simp
    linear_combination 27 * hx
  obtain ⟨A, hA1, hA2⟩ := exists_circle ha
  obtain ⟨B, hB1, hB2⟩ := exists_circle hs
  have hcs : ∀ z : Circle, cos (Complex.arg z) = (z : ℂ).re ∧ sin (Complex.arg z) = (z : ℂ).im :=
    fun z => by rw [← Circle.re_exp, ← Circle.im_exp, Circle.exp_arg]; simp
  refine ⟨(Complex.arg A, Complex.arg B), ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
    (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  have hax : axisDist (Complex.arg B) = d := by
    rw [axisDist, (hcs B).1, hB1]
    ring
  ext i
  fin_cases i
  · simp [torusPoint, hax, (hcs A).2, hA2]
    field_simp
  · simp [torusPoint, hax, (hcs A).1, hA1]
    field_simp
  · show sin (Complex.arg B) / 3 * √((1 + axisDist (Complex.arg B)) *
      (axisDist (Complex.arg B) + 1 / 3)) = x 2
    rw [hax, (hcs B).2, hB2, show √((1 + d) * (d + 1 / 3)) = r from rfl]
    field_simp

/-- **The cut torus is the two bands.** -/
theorem exists_bandHomeomorph :
    ∃ e : StandardCut.carrier 1 ≃ₜ surface,
      ∀ p (h : torusPoint p 0 ≤ Surface.StandardCut.level 1),
        (e ⟨torusPoint p, torusPoint_mem p, h⟩ : EuclideanSpace ℝ (Fin 3)) = bandPoint p := by
  set P : Set (ℝ × ℝ) := (Icc (-π) π ×ˢ Icc (-π) π) ∩
    {p | torusPoint p 0 ≤ Surface.StandardCut.level 1}
  have hc0 : Continuous fun p => torusPoint p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      FarTopology.Rank.Base.contDiff_torusPoint.continuous
  have : CompactSpace P := isCompact_iff_compactSpace.1
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hc0 continuous_const))
  let f : C(P, StandardCut.carrier 1) := ⟨fun p => ⟨torusPoint p, torusPoint_mem _, p.2.2⟩,
    (FarTopology.Rank.Base.contDiff_torusPoint.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfs : Surjective f := fun x => by
    obtain ⟨p, hp, hpx⟩ := exists_torusPoint_eq x.2.1
    exact ⟨⟨p, hp, show torusPoint p 0 ≤ _ by rw [hpx]; exact x.2.2⟩, Subtype.ext hpx⟩
  have hq : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous hfs
  let g : C(P, surface) := ⟨fun p => ⟨bandPoint p, (bandPoint_mem_surface_iff _).2 p.2.2⟩,
    (contDiff_bandPoint.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfac : FactorsThrough g f := fun p q h =>
    Subtype.ext ((bandPoint_eq_iff _ _).2 (congrArg Subtype.val h))
  let E := hq.lift g hfac
  have hE : ∀ p, E (f p) = g p := DFunLike.congr_fun (hq.lift_comp g hfac)
  have hEp : ∀ p (h : torusPoint p 0 ≤ Surface.StandardCut.level 1),
      (E ⟨torusPoint p, torusPoint_mem p, h⟩ : EuclideanSpace ℝ (Fin 3)) = bandPoint p :=
    fun p h => by
      obtain ⟨q, hq'⟩ := hfs ⟨torusPoint p, torusPoint_mem p, h⟩
      rw [← hq', hE]
      exact (bandPoint_eq_iff _ _).2 (congrArg Subtype.val hq')
  have hEi : Injective E := fun x y h => by
    obtain ⟨p, rfl⟩ := hfs x
    obtain ⟨q, rfl⟩ := hfs y
    rw [hE, hE] at h
    exact Subtype.ext ((bandPoint_eq_iff _ _).1 (congrArg Subtype.val h))
  have hEs : Surjective E := fun y => by
    obtain ⟨w, -, hw⟩ := image_anglePoint.superset y.2
    obtain ⟨p, hp⟩ := exists_bandPoint_eq w
    have hp' : bandPoint p = y := hp.trans hw
    have hl := (bandPoint_mem_surface_iff p).1 (hp' ▸ y.2)
    exact ⟨⟨torusPoint p, torusPoint_mem p, hl⟩, Subtype.ext ((hEp p hl).trans hp')⟩
  have : CompactSpace (StandardCut.carrier 1) :=
    (Surface.StandardCut.isOfType_carrier 1).compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E ⟨hEi, hEs⟩)
    E.continuous, hEp⟩

/-- **The coordinates are an immersion.** -/
theorem injective_fderiv_bandPoint (p : ℝ × ℝ) : Injective (fderiv ℝ bandPoint p) := by
  obtain ⟨a, s⟩ := p
  set L := fderiv ℝ bandPoint (a, s)
  have hL : HasFDerivAt bandPoint L (a, s) :=
    (contDiff_bandPoint.differentiable (by simp) _).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hl : HasDerivAt (fun r : ℝ => (a + r * v.1, s + r * v.2)) v 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add a
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add s
    simpa using h1.prodMk h2
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun r : ℝ => bandCoord (a + r * v.1, s + r * v.2)) w 0 :=
    ⟨_, ((contDiff_bandCoord.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hl⟩
  have key : ∀ i, HasDerivAt
      (fun r : ℝ => torusAngle (bandCoord (a + r * v.1, s + r * v.2)) i) 0 0 := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      ((show HasFDerivAt bandPoint L ((fun r : ℝ => (a + r * v.1, s + r * v.2)) 0) by
        simpa using hL).comp_hasDerivAt 0 hl)
    rw [hv] at this
    exact this.congr_deriv (map_zero _)
  simp only [torusAngle_apply] at key
  set U := fun r : ℝ => (bandCoord (a + r * v.1, s + r * v.2)).1
  set V := fun r : ℝ => (bandCoord (a + r * v.1, s + r * v.2)).2
  have hU : HasDerivAt U w.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hw
  have hV : HasDerivAt V w.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hw
  have e0 := (((hV.sin).const_sub 2).mul hU.cos).neg.unique (key 0)
  have e1 := (((hV.sin).const_sub 2).mul hU.sin).neg.unique (key 1)
  have e2 := hV.cos.unique (key 2)
  have hw1 : (2 - sin (V 0)) * w.1 = 0 := by
    linear_combination sin (U 0) * e0 - cos (U 0) * e1 -
      (2 - sin (V 0)) * w.1 * sin_sq_add_cos_sq (U 0)
  have hw1' : w.1 = 0 :=
    (mul_eq_zero.1 hw1).resolve_left (by linarith [sin_le_one (V 0)])
  rw [hw1'] at e0 e1
  have hcv : cos (V 0) * w.2 = 0 := by
    linear_combination cos (U 0) * e0 + sin (U 0) * e1 -
      cos (V 0) * w.2 * sin_sq_add_cos_sq (U 0)
  have hw2 : w.2 = 0 := by
    linear_combination cos (V 0) * hcv - sin (V 0) * e2 - w.2 * sin_sq_add_cos_sq (V 0)
  have hv1 : v.1 = 0 := by
    have h1 : HasDerivAt (fun r : ℝ => a + r * v.1 + π / 2) v.1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add a).add_const (π / 2)
    have h2 := (hasDerivAt_turn (d := (-1 / 8 : ℝ)) long_admissible.1 long_admissible.2
      (a + 0 * v.1 + π / 2)).comp (0 : ℝ) h1
    have h3 := h2.unique (hw1' ▸ hU)
    exact (mul_eq_zero.1 h3).resolve_left (turn_deriv_pos long_admissible.1 long_admissible.2 _).ne'
  refine Prod.ext hv1 ?_
  have h1 : HasDerivAt (fun r : ℝ => s + r * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add s
  have h2 := (hasDerivAt_turn (d := (0 : ℝ)) (oval_admissible (a + π / 2)).1
    (oval_admissible (a + π / 2)).2 (s + 0 * v.2)).comp (0 : ℝ) h1
  have hV' : HasDerivAt (turn ((1 - slope (a + π / 2)) / 2) 0 ((1 + slope (a + π / 2)) / 2) 0 ∘
      fun r : ℝ => s + r * v.2) 0 0 := by
    refine (hw2 ▸ hV).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp [V, bandCoord, hv1]
  exact (mul_eq_zero.1 (h2.unique hV')).resolve_left
    (turn_deriv_pos (oval_admissible _).1 (oval_admissible _).2 _).ne'

/-- **The oval goes onto the core in the plane `y = 0`.** -/
theorem bandPoint_oval (t : ℝ) :
    bandPoint (0, t) = sideCircle ((bandCoord (0, t)).2 - π) := by
  have hu : (bandCoord (0, t)).1 = π := by
    simp only [bandCoord, longTurn, turn, turnRe, turnIm, zero_add, cos_pi_div_two, sin_pi_div_two]
    norm_num [arctan_one]
    ring
  rw [bandPoint, torusAngle_apply, hu]
  ext i
  fin_cases i <;> simp [sideCircle]
  ring

/-- The second angle on the rim is `π`. -/
theorem bandCoord_rim (x : ℝ) : (bandCoord (x, π)).2 = π := by
  simp [bandCoord, turn, turnIm]

/-- **The rim goes onto the core at height `-1`.** -/
theorem bandPoint_rim (t : ℝ) :
    bandPoint (t - π / 2, π) = bottomCircle (longTurn t - π) := by
  rw [bandPoint, torusAngle_apply, bandCoord_rim]
  ext i
  fin_cases i <;> simp [bottomCircle, bandCoord]

end FurtherTheory.Rho

end
