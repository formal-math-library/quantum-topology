/-
Explicit charts that carry small drawn diagrams onto smooth curves.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.KinkKnot
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Small drawn diagrams on smooth knots

A shear `(x, y) ↦ (p x, c x * y)`, with `p` increasing and `c` positive, is isotopic to the
identity through shears of the same kind.  With suitable `p` and `c` it carries the diamond onto
the round circle and, after an affine map, the hexagonal curl onto the figure-eight curve
`(sin t, sin t cos t)`, which is the projection of the knot `(sin t, sin t cos t, cos t)`.

## Main results

* `FoamCat.DrawnCurves.shearIsotopy`: the isotopy.
* `FoamCat.DrawnCurves.diamond`: the diamond, run either way.
* `FoamCat.DrawnCurves.circleChart_lineMap`, `FoamCat.DrawnCurves.curlChart_lineMap`: the charts
  on the segments.
* `FoamCat.DrawnCurves.kinkPlane_isProjectionOf`: the figure-eight lies under the kinked unknot.
-/

open scoped Manifold ContDiff
open Real GlFoam

noncomputable section

namespace FoamCat.DrawnCurves

/-- A number moved into `[-1, 1]`. -/
def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clamp_of_mem {x : ℝ} (h : |x| ≤ 1) : clamp x = x := by
  rw [abs_le] at h
  simp [clamp, min_eq_right h.2, max_eq_right h.1]

theorem abs_clamp_le (x : ℝ) : |clamp x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- A number moved into `[0, 1]`. -/
def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clampUnit_mem (t : ℝ) : 0 ≤ clampUnit t ∧ clampUnit t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampUnit_zero : clampUnit 0 = 0 := by simp [clampUnit]

theorem clampUnit_one : clampUnit 1 = 1 := by simp [clampUnit]

/-- The horizontal part of the shear at time `s`: from the identity to `sin (π x / 2)` on
`[-1, 1]`, continued by translations. -/
def widen (s x : ℝ) : ℝ := x + s * (sin (π / 2 * clamp x) - clamp x)

theorem continuous_widen : Continuous fun p : ℝ × ℝ => widen p.1 p.2 :=
  continuous_snd.add (continuous_fst.mul
    ((Real.continuous_sin.comp (continuous_const.mul (continuous_clamp.comp continuous_snd))).sub
      (continuous_clamp.comp continuous_snd)))

theorem widen_one {x : ℝ} (h : |x| ≤ 1) : widen 1 x = sin (π / 2 * x) := by
  simp [widen, clamp_of_mem h]

theorem strictMono_widen {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : StrictMono (widen s) := by
  intro x y hxy
  have hsin : StrictMonoOn (fun u => sin (π / 2 * u)) (Set.Icc (-1) 1) := fun a ha b hb hab =>
    Real.strictMonoOn_sin ⟨by nlinarith [Real.pi_pos, ha.1], by nlinarith [Real.pi_pos, ha.2]⟩
      ⟨by nlinarith [Real.pi_pos, hb.1], by nlinarith [Real.pi_pos, hb.2]⟩
      (by nlinarith [Real.pi_pos])
  have hx := abs_le.1 (abs_clamp_le x)
  have hy := abs_le.1 (abs_clamp_le y)
  have hc : clamp x ≤ clamp y := max_le_max le_rfl (min_le_min le_rfl hxy.le)
  have hrest : x - clamp x ≤ y - clamp y := by
    simp only [clamp, max_def, min_def]
    split_ifs <;> linarith
  unfold widen
  rcases hc.eq_or_lt with e | l
  · rw [e]
    linarith
  · have hs : sin (π / 2 * clamp x) < sin (π / 2 * clamp y) := hsin hx hy l
    rcases h1.eq_or_lt with rfl | hlt
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hs.le h0]

theorem surjective_widen {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Function.Surjective (widen s) := by
  have hb : ∀ x, |widen s x - x| ≤ 2 := fun x => by
    have h := abs_le.1 (Real.abs_sin_le_one (π / 2 * clamp x))
    have h' := abs_le.1 (abs_clamp_le x)
    rw [widen, add_sub_cancel_left, abs_le]
    constructor <;> nlinarith
  refine (continuous_widen.comp (continuous_const.prodMk continuous_id)).surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono (fun x => ?_)
      (Filter.tendsto_atTop_add_const_right _ (-2 : ℝ) Filter.tendsto_id)
    have := (abs_le.1 (hb x)).1
    simp
    linarith
  · refine Filter.tendsto_atBot_mono (fun x => ?_)
      (Filter.tendsto_atBot_add_const_right _ (2 : ℝ) Filter.tendsto_id)
    have := (abs_le.1 (hb x)).2
    simp
    linarith

section Shear

variable (c : ℝ → ℝ) (hc : Continuous c) (hpos : ∀ x, 0 < c x)

/-- The vertical factor of the shear at time `s`. -/
def factor (s x : ℝ) : ℝ := 1 + s * (c x - 1)

include hpos in
theorem factor_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : ℝ) : 0 < factor c s x := by
  rcases h1.eq_or_lt with rfl | h
  · simpa [factor] using hpos x
  · unfold factor
    nlinarith [hpos x]

/-- The shear at time `t`, a homeomorphism of the plane. -/
def shear (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (widen (clampUnit t) z.1, factor c (clampUnit t) z.1 * z.2)
  invFun z :=
    let x := ((strictMono_widen (clampUnit_mem t).1 (clampUnit_mem t).2).orderIsoOfSurjective _
      (surjective_widen (clampUnit_mem t).1 (clampUnit_mem t).2)).symm z.1
    (x, z.2 / factor c (clampUnit t) x)
  left_inv z := by
    have e := ((strictMono_widen (clampUnit_mem t).1 (clampUnit_mem t).2).orderIsoOfSurjective _
      (surjective_widen (clampUnit_mem t).1 (clampUnit_mem t).2)).symm_apply_apply z.1
    simp only [StrictMono.coe_orderIsoOfSurjective] at e
    refine Prod.ext e ?_
    simp only [e]
    exact mul_div_cancel_left₀ _ (factor_pos c hpos (clampUnit_mem t).1 (clampUnit_mem t).2 _).ne'
  right_inv z := by
    refine Prod.ext (((strictMono_widen (clampUnit_mem t).1
      (clampUnit_mem t).2).orderIsoOfSurjective _
      (surjective_widen (clampUnit_mem t).1 (clampUnit_mem t).2)).apply_symm_apply z.1) ?_
    exact mul_div_cancel₀ _ (factor_pos c hpos (clampUnit_mem t).1 (clampUnit_mem t).2 _).ne'
  continuous_toFun :=
    ((continuous_widen.comp (continuous_const.prodMk continuous_id)).comp continuous_fst).prodMk
      ((continuous_const.add (continuous_const.mul
        ((hc.comp continuous_fst).sub continuous_const))).mul continuous_snd)
  continuous_invFun := by
    set e := ((strictMono_widen (clampUnit_mem t).1 (clampUnit_mem t).2).orderIsoOfSurjective _
      (surjective_widen (clampUnit_mem t).1 (clampUnit_mem t).2)).symm
    refine (e.continuous.comp continuous_fst).prodMk (continuous_snd.div
      (continuous_const.add (continuous_const.mul
        ((hc.comp (e.continuous.comp continuous_fst)).sub continuous_const))) fun z => ?_)
    exact (factor_pos c hpos (clampUnit_mem t).1 (clampUnit_mem t).2 _).ne'

theorem shear_apply (t : ℝ) (z : ℝ × ℝ) :
    shear c hc hpos t z = (widen (clampUnit t) z.1, factor c (clampUnit t) z.1 * z.2) := rfl

/-- An affine change of the plane at time `t`, from the identity to `z ↦ (z - a (1, 1)) / b`. -/
def rescale (a b : ℝ) (hb : 0 < b) (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := ((z.1 - clampUnit t * a) / (1 + clampUnit t * (b - 1)),
    (z.2 - clampUnit t * a) / (1 + clampUnit t * (b - 1)))
  invFun z := (z.1 * (1 + clampUnit t * (b - 1)) + clampUnit t * a,
    z.2 * (1 + clampUnit t * (b - 1)) + clampUnit t * a)
  left_inv z := by
    have h : (1 + clampUnit t * (b - 1)) ≠ 0 :=
      (factor_pos (fun _ => b) (fun _ => hb) (clampUnit_mem t).1 (clampUnit_mem t).2 0).ne'
    ext <;> simp [h]
  right_inv z := by
    have h : (1 + clampUnit t * (b - 1)) ≠ 0 :=
      (factor_pos (fun _ => b) (fun _ => hb) (clampUnit_mem t).1 (clampUnit_mem t).2 0).ne'
    ext <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An affine change followed by a shear, joined to the identity. -/
def shearIsotopy (a b : ℝ) (hb : 0 < b) : PlaneIsotopy :=
  ⟨fun t => (rescale a b hb t).trans (shear c hc hpos t), by
    have hr : Continuous fun p : ℝ × (ℝ × ℝ) => rescale a b hb p.1 p.2 := by
      show Continuous fun p : ℝ × (ℝ × ℝ) =>
        ((p.2.1 - clampUnit p.1 * a) / (1 + clampUnit p.1 * (b - 1)),
          (p.2.2 - clampUnit p.1 * a) / (1 + clampUnit p.1 * (b - 1)))
      have hne : ∀ p : ℝ × (ℝ × ℝ), (1 + clampUnit p.1 * (b - 1)) ≠ 0 := fun p =>
        (factor_pos (fun _ => b) (fun _ => hb) (clampUnit_mem p.1).1 (clampUnit_mem p.1).2 0).ne'
      have hu := continuous_clampUnit
      fun_prop (disch := exact hne)
    have hu : Continuous fun p : ℝ × (ℝ × ℝ) => clampUnit p.1 :=
      continuous_clampUnit.comp continuous_fst
    have hs : Continuous fun p : ℝ × (ℝ × ℝ) => shear c hc hpos p.1 p.2 :=
      (continuous_widen.comp (hu.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_const.add (hu.mul ((hc.comp (continuous_fst.comp continuous_snd)).sub
          continuous_const))).mul (continuous_snd.comp continuous_snd))
    exact hs.comp (continuous_fst.prodMk hr), fun z => by
    show shear c hc hpos 0 (rescale a b hb 0 z) = z
    simp [shear_apply, rescale, widen, factor, clampUnit_zero]⟩

/-- The end of the isotopy. -/
theorem shearIsotopy_one (a b : ℝ) (hb : 0 < b) (z : ℝ × ℝ) :
    (shearIsotopy c hc hpos a b hb).toFun 1 z =
      (widen 1 ((z.1 - a) / b), c ((z.1 - a) / b) * ((z.2 - a) / b)) := by
  show shear c hc hpos 1 (rescale a b hb 1 z) = _
  simp [shear_apply, rescale, factor, clampUnit_one]

end Shear

/-! ### The two factors -/

theorem sinc_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π) : 0 < sinc x := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  · rw [sinc_of_ne_zero h.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi h h1) h

theorem sinc_mul_self (x : ℝ) : sinc x * x = sin x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [sinc_of_ne_zero h, div_mul_cancel₀ _ h]

/-- The vertical factor for the circle: `cos (π x / 2) / (1 - |x|)` on `(-1, 1)`. -/
def circleFactor (x : ℝ) : ℝ := π / 2 * sinc (π / 2 * (1 - min 1 |x|))

theorem continuous_circleFactor : Continuous circleFactor :=
  continuous_const.mul (continuous_sinc.comp (by fun_prop))

theorem circleFactor_pos (x : ℝ) : 0 < circleFactor x := by
  refine mul_pos (by positivity) (sinc_pos ?_ ?_)
  · have : min 1 |x| ≤ 1 := min_le_left _ _
    exact mul_nonneg (by positivity) (by linarith)
  · have : 0 ≤ min 1 |x| := le_min zero_le_one (abs_nonneg x)
    nlinarith [Real.pi_pos]

theorem circleFactor_mul {x : ℝ} (h : |x| ≤ 1) :
    circleFactor x * (1 - |x|) = cos (π / 2 * x) := by
  rw [circleFactor, min_eq_right h,
    show π / 2 * sinc (π / 2 * (1 - |x|)) * (1 - |x|) =
      sinc (π / 2 * (1 - |x|)) * (π / 2 * (1 - |x|)) by ring,
    sinc_mul_self, show π / 2 * (1 - |x|) = π / 2 - π / 2 * |x| by ring, sin_pi_div_two_sub]
  rcases abs_choice x with e | e <;> rw [e]
  rw [mul_neg, cos_neg]

/-- The vertical factor for the figure-eight: `sin (π |x|) / (2 g)`, `g` the lesser of `|x|` and
`1 - |x|`, on `[-1, 1]`. -/
def eightFactor (x : ℝ) : ℝ := π / 2 * sinc (π * max 0 (min |x| (1 - |x|)))

theorem continuous_eightFactor : Continuous eightFactor :=
  continuous_const.mul (continuous_sinc.comp (by fun_prop))

theorem eightFactor_pos (x : ℝ) : 0 < eightFactor x := by
  refine mul_pos (by positivity) (sinc_pos (by positivity) ?_)
  have : max 0 (min |x| (1 - |x|)) ≤ 1 / 2 := by
    refine max_le (by norm_num) ?_
    rcases le_total |x| (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  nlinarith [Real.pi_pos]

theorem eightFactor_mul_inner {x : ℝ} (h : |x| ≤ 1 / 2) :
    eightFactor x * x = sin (π * x) / 2 := by
  rw [eightFactor, min_eq_left (by linarith), max_eq_right (abs_nonneg x),
    show sinc (π * |x|) = sinc (π * x) by
      rcases abs_choice x with e | e <;> rw [e]
      rw [mul_neg, sinc_neg],
    show π / 2 * sinc (π * x) * x = sinc (π * x) * (π * x) / 2 by ring, sinc_mul_self]

theorem eightFactor_mul_outer {x : ℝ} (h : 1 / 2 ≤ |x|) (h' : |x| ≤ 1) :
    eightFactor x * (1 - |x|) = sin (π * |x|) / 2 := by
  rw [eightFactor, min_eq_right (by linarith), max_eq_right (by linarith),
    show π / 2 * sinc (π * (1 - |x|)) * (1 - |x|) =
      sinc (π * (1 - |x|)) * (π * (1 - |x|)) / 2 by ring,
    sinc_mul_self, show π * (1 - |x|) = π - π * |x| by ring, sin_pi_sub]

/-! ### The diamond -/

/-- The corners of the diamond, anticlockwise from `(1, 0)`. -/
def corner : Fin 4 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The diamond, run anticlockwise if `ccw` is true and clockwise otherwise. -/
abbrev diamond (ccw : Bool) (k : ℕ) (hk : 0 < k) : DrawnDiagram where
  numEdges := 4
  tail e := if ccw then corner e else corner (e + 1)
  head e := if ccw then corner (e + 1) else corner e
  colour _ := k
  colour_pos _ := hk
  tail_ne_head e := by cases ccw <;> fin_cases e <;> simp [corner]
  existsUnique_next e := by
    cases ccw <;> fin_cases e <;>
      simp [ExistsUnique, corner, Fin.exists_fin_succ, Fin.forall_fin_succ, Prod.ext_iff] <;>
      norm_num
  existsUnique_prev e := by
    cases ccw <;> fin_cases e <;>
      simp [ExistsUnique, corner, Fin.exists_fin_succ, Fin.forall_fin_succ, Prod.ext_iff] <;>
      norm_num
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective x := x.elim (fun c => c.elim0) fun c => c.elim0
  crosses c := c.elim0
  meet e e' h _ := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    cases ccw <;> fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff, corner] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The chart of the diamond. -/
def circleChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (shearIsotopy circleFactor continuous_circleFactor circleFactor_pos 0 1 one_pos).toFun 1

theorem circleChart_apply (z : ℝ × ℝ) :
    circleChart z = (widen 1 z.1, circleFactor z.1 * z.2) := by
  rw [circleChart, shearIsotopy_one]
  simp

/-- On the `e`-th side of the anticlockwise diamond the chart is the arc of the circle from
`e π / 2` to `(e + 1) π / 2`. -/
theorem circleChart_lineMap (e : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    circleChart (AffineMap.lineMap (corner e) (corner (e + 1)) s) =
      (cos (π / 2 * ((e : ℕ) + s)), sin (π / 2 * ((e : ℕ) + s))) := by
  obtain ⟨h0, h1⟩ := hs
  rw [AffineMap.lineMap_apply_module', circleChart_apply]
  fin_cases e <;> simp [corner]
  · have hx : |-s + 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hm := circleFactor_mul hx
    rw [abs_of_nonneg (by linarith : 0 ≤ -s + 1)] at hm
    rw [widen_one hx, show π / 2 * (-s + 1) = π / 2 - π / 2 * s by ring, sin_pi_div_two_sub]
    refine ⟨rfl, ?_⟩
    rw [show 1 - (-s + 1) = s by ring] at hm
    rw [hm, show π / 2 * (-s + 1) = π / 2 - π / 2 * s by ring, cos_pi_div_two_sub]
  · have hx : |-s| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
    have hm := circleFactor_mul hx
    rw [abs_neg, abs_of_nonneg h0] at hm
    rw [widen_one hx, show π / 2 * (1 + s) = π / 2 * s + π / 2 by ring, cos_add_pi_div_two,
      sin_add_pi_div_two, mul_neg, sin_neg]
    refine ⟨rfl, ?_⟩
    rw [show -s + 1 = 1 - s by ring, hm, mul_neg, cos_neg]
  · have hx : |s + -1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hm := circleFactor_mul hx
    rw [abs_of_nonpos (by linarith : s + -1 ≤ 0)] at hm
    rw [widen_one hx, show π / 2 * (2 + s) = π / 2 * s + π by ring, cos_add_pi, sin_add_pi,
      show π / 2 * (s + -1) = -(π / 2 - π / 2 * s) by ring, sin_neg, sin_pi_div_two_sub]
    refine ⟨rfl, ?_⟩
    rw [show circleFactor (s + -1) * s = circleFactor (s + -1) * (1 - -(s + -1)) by ring, hm,
      show π / 2 * (s + -1) = -(π / 2 - π / 2 * s) by ring, cos_neg, cos_pi_div_two_sub]
  · have hx : |s| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
    have hm := circleFactor_mul hx
    rw [abs_of_nonneg h0] at hm
    rw [widen_one hx, show π / 2 * (3 + s) = π / 2 * s + π / 2 + π by ring, cos_add_pi,
      sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two, neg_neg]
    refine ⟨rfl, ?_⟩
    rw [show circleFactor s * (s + -1) = -(circleFactor s * (1 - s)) by ring, hm]

/-! ### The curl -/

/-- The chart of the hexagonal curl. -/
def curlChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (shearIsotopy eightFactor continuous_eightFactor eightFactor_pos 1 2 two_pos).toFun 1

theorem curlChart_apply (z : ℝ × ℝ) :
    curlChart z = (widen 1 ((z.1 - 1) / 2), eightFactor ((z.1 - 1) / 2) * ((z.2 - 1) / 2)) :=
  shearIsotopy_one _ _ _ _ _ _ _

/-- Where a segment of the curl starts on the figure-eight, in quarter turns. -/
def curlStart : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 1, 3 / 2, 5 / 2, 3]

/-- How far a segment of the curl runs on the figure-eight, in quarter turns. -/
def curlLength : Fin 6 → ℝ := ![1, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2]

/-- The parameter on the figure-eight of a point of a segment of the curl. -/
def curlParam (e : Fin 6) (s : ℝ) : ℝ := π / 2 * (curlStart e + s * curlLength e)

theorem strictMono_curlParam (e : Fin 6) : StrictMono (curlParam e) := fun a b h => by
  have hl : 0 < curlLength e := by fin_cases e <;> norm_num [curlLength]
  unfold curlParam
  gcongr

/-- The figure-eight is `(sin (π x / 2), ± sin (π x) / 2)`. -/
theorem sin_mul_cos_eq (t : ℝ) : sin t * cos t = sin (2 * t) / 2 := by
  rw [sin_two_mul]
  ring

/-- The figure-eight above a point of `[-1, 1]`, before the shear. -/
theorem eightFactor_mul {x y : ℝ}
    (h : (-(1 / 2) ≤ x ∧ x ≤ 1 / 2) ∧ y = x ∨ (1 / 2 ≤ x ∧ x ≤ 1) ∧ y = 1 - x ∨
      (-1 ≤ x ∧ x ≤ -(1 / 2)) ∧ y = -1 - x) :
    |x| ≤ 1 ∧ eightFactor x * y = sin (π * x) / 2 := by
  rcases h with ⟨⟨h₁, h₂⟩, rfl⟩ | ⟨⟨h₁, h₂⟩, rfl⟩ | ⟨⟨h₁, h₂⟩, rfl⟩
  · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, eightFactor_mul_inner (abs_le.2 ⟨h₁, h₂⟩)⟩
  · have e : |x| = x := abs_of_nonneg (by linarith)
    refine ⟨by rw [e]; exact h₂, ?_⟩
    have := eightFactor_mul_outer (x := x) (by rw [e]; exact h₁) (by rw [e]; exact h₂)
    rwa [e] at this
  · have e : |x| = -x := abs_of_nonpos (by linarith)
    refine ⟨by rw [e]; linarith, ?_⟩
    have := eightFactor_mul_outer (x := x) (by rw [e]; linarith) (by rw [e]; linarith)
    rw [e, mul_neg, sin_neg] at this
    rw [show (-1 : ℝ) - x = -(1 - -x) by ring, mul_neg, this]
    ring

/-- A point of the figure-eight, run forwards. -/
theorem eight_forwards {x y q : ℝ}
    (h : (-(1 / 2) ≤ x ∧ x ≤ 1 / 2) ∧ y = x ∨ (1 / 2 ≤ x ∧ x ≤ 1) ∧ y = 1 - x ∨
      (-1 ≤ x ∧ x ≤ -(1 / 2)) ∧ y = -1 - x)
    (hq : q = x ∨ q = x + 4) :
    (widen 1 x, eightFactor x * y) = (sin (π / 2 * q), sin (2 * (π / 2 * q)) / 2) := by
  obtain ⟨hx, hy⟩ := eightFactor_mul h
  rw [widen_one hx, hy]
  rcases hq with rfl | rfl
  · rw [show 2 * (π / 2 * q) = π * q by ring]
  · rw [show π / 2 * (x + 4) = π / 2 * x + 2 * π by ring, sin_add_two_pi,
      show 2 * (π / 2 * x + 2 * π) = π * x + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi]

/-- A point of the figure-eight, run backwards. -/
theorem eight_backwards {x y q : ℝ}
    (h : (-(1 / 2) ≤ x ∧ x ≤ 1 / 2) ∧ -y = x ∨ (1 / 2 ≤ x ∧ x ≤ 1) ∧ -y = 1 - x ∨
      (-1 ≤ x ∧ x ≤ -(1 / 2)) ∧ -y = -1 - x)
    (hq : q = 2 - x) :
    (widen 1 x, eightFactor x * y) = (sin (π / 2 * q), sin (2 * (π / 2 * q)) / 2) := by
  obtain ⟨hx, hy⟩ := eightFactor_mul h
  rw [widen_one hx, hq, show π / 2 * (2 - x) = π - π / 2 * x by ring, sin_pi_sub,
    show 2 * (π - π / 2 * x) = 2 * π - π * x by ring, sin_two_pi_sub,
    show eightFactor x * y = -(eightFactor x * -y) by ring, hy, neg_div]

/-- On each segment of the curl the chart is an arc of the figure-eight. -/
theorem curlChart_lineMap (b : Bool) (e : Fin 6) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    curlChart (AffineMap.lineMap ((Witness.curl b 1 one_pos).tail e)
        ((Witness.curl b 1 one_pos).head e) s) =
      (sin (curlParam e s), sin (curlParam e s) * cos (curlParam e s)) := by
  obtain ⟨h0, h1⟩ := hs
  rw [AffineMap.lineMap_apply_module', curlChart_apply, sin_mul_cos_eq]
  fin_cases e
  · exact eight_forwards (Or.inl (by simp; constructor <;> linarith))
      (Or.inl (by simp [curlStart, curlLength]; linarith))
  · exact eight_forwards
      (Or.inr (Or.inl (by simp; constructor <;> (try constructor) <;> linarith)))
      (Or.inl (by simp [curlStart, curlLength]; linarith))
  · exact eight_backwards
      (Or.inr (Or.inl (by simp; constructor <;> (try constructor) <;> linarith)))
      (by simp [curlStart, curlLength]; linarith)
  · exact eight_backwards (Or.inl (by simp; constructor <;> (try constructor) <;> linarith))
      (by simp [curlStart, curlLength]; linarith)
  · exact eight_backwards
      (Or.inr (Or.inr (by simp; constructor <;> (try constructor) <;> linarith)))
      (by simp [curlStart, curlLength]; linarith)
  · exact eight_forwards
      (Or.inr (Or.inr (by simp; constructor <;> (try constructor) <;> linarith)))
      (Or.inr (by simp [curlStart, curlLength]; linarith))

/-- The figure-eight diagram, the branch at the parameter `0` above, lies over the knot
`(sin t, sin t cos t, cos t + c)`. -/
theorem kinkPlane_isProjectionOf (c : ℝ) :
    Diagram.Example.kinkPlane.IsProjectionOf (Knot.kinkKnot c) := by
  refine ⟨fun i t => by ext k; fin_cases k <;> rfl, fun i j u v h hne => ?_⟩
  obtain ⟨-, -, hc, hu⟩ := Diagram.kinkCurve_double_point h
    fun hk => hne ⟨Subsingleton.elim i j, hk⟩
  rw [Diagram.Example.kinkPlane_isOver_iff, Knot.kinkKnot_apply_two, Knot.kinkKnot_apply_two]
  rcases hu with e | e <;> rw [e] at hc ⊢ <;> constructor <;> intro <;> linarith

/-! ### The parameters on the knots -/

/-- An affine parameter takes each value between its values at the ends. -/
theorem exists_affine_eq {a b t : ℝ} (hb : 0 < b) (h₁ : a ≤ t) (h₂ : t ≤ a + b) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, a + s * b = t :=
  ⟨(t - a) / b, ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).2 (by linarith)⟩, by
    rw [div_mul_cancel₀ _ hb.ne', add_sub_cancel]⟩

/-- The parameter on the round circle of a point of a side of the diamond. -/
def circleParam (e : Fin 4) (s : ℝ) : ℝ := π / 2 * ((e : ℕ) + s)

theorem strictMono_circleParam (e : Fin 4) : StrictMono (circleParam e) := fun a b h => by
  unfold circleParam
  gcongr

theorem continuous_circleParam (e : Fin 4) : Continuous (circleParam e) := by
  unfold circleParam
  fun_prop

/-- The unknot lies over the chart of the anticlockwise diamond. -/
theorem unknot_circleParam (k : ℕ) (hk : 0 < k) (i : Fin 1) (e : Fin 4) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Knot.unknot i (circleParam e s) 0, Knot.unknot i (circleParam e s) 1) =
      circleChart (AffineMap.lineMap ((diamond true k hk).tail e) ((diamond true k hk).head e)
        s) :=
  (circleChart_lineMap e hs).symm

theorem unknot_circleParam_next (k : ℕ) (hk : 0 < k) (i j : Fin 1) (e e' : Fin 4)
    (h : (diamond true k hk).tail e' = (diamond true k hk).head e) :
    Knot.unknot j (circleParam e' 0) = Knot.unknot i (circleParam e 1) := by
  obtain rfl := Subsingleton.elim i j
  fin_cases e <;> fin_cases e' <;>
    first
      | (exfalso; simp [corner] at h <;> norm_num at h <;> done)
      | (simp [circleParam] <;> norm_num <;> done)
      | (simp [circleParam]
         rw [show π / 2 * (3 + 1) = 0 + 2 * π by ring, Knot.unknot.periodic i 0])

theorem exists_unknot_circleParam (i j : Fin 1) (θ : ℝ) :
    ∃ e, ∃ s ∈ Set.Icc (0 : ℝ) 1, Knot.unknot i θ = Knot.unknot j (circleParam e s) := by
  obtain rfl := Subsingleton.elim i j
  obtain ⟨h0, h4⟩ := toIcoMod_mem_Ico two_pi_pos 0 θ
  have hθ : Knot.unknot i θ = Knot.unknot i (toIcoMod two_pi_pos 0 θ) := by
    rw [← self_sub_toIcoDiv_zsmul, (Knot.unknot.periodic i).sub_zsmul_eq]
  have key : ∀ e : Fin 4, π / 2 * (e : ℕ) ≤ toIcoMod two_pi_pos 0 θ →
      toIcoMod two_pi_pos 0 θ ≤ π / 2 * (e : ℕ) + π / 2 →
      ∃ e, ∃ s ∈ Set.Icc (0 : ℝ) 1, Knot.unknot i θ = Knot.unknot i (circleParam e s) := by
    intro e h₁ h₂
    obtain ⟨s, hs, h⟩ := exists_affine_eq (by positivity) h₁ h₂
    exact ⟨e, s, hs, hθ.trans (congrArg _ (by rw [← h, circleParam]; ring))⟩
  rcases le_or_gt (toIcoMod two_pi_pos 0 θ) (π / 2) with a | a
  · exact key 0 (by simp; linarith) (by simp; linarith)
  rcases le_or_gt (toIcoMod two_pi_pos 0 θ) π with b | b
  · exact key 1 (by simp; linarith) (by simp; linarith)
  rcases le_or_gt (toIcoMod two_pi_pos 0 θ) (π + π / 2) with c | c
  · exact key 2 (by simp; linarith) (by simp; linarith)
  · exact key 3 (by simp; linarith) (by simp; linarith)

theorem continuous_curlParam (e : Fin 6) : Continuous (curlParam e) := by
  unfold curlParam
  fun_prop

/-- The kinked unknot lies over the chart of the curl. -/
theorem kinkKnot_curlParam (c : ℝ) (b : Bool) (i : Fin 1) (e : Fin 6) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Knot.kinkKnot c i (curlParam e s) 0, Knot.kinkKnot c i (curlParam e s) 1) =
      curlChart (AffineMap.lineMap ((Witness.curl b 1 one_pos).tail e)
        ((Witness.curl b 1 one_pos).head e) s) :=
  (curlChart_lineMap b e hs).symm

theorem kinkKnot_curlParam_next (c : ℝ) (b : Bool) (i j : Fin 1) (e e' : Fin 6)
    (h : (Witness.curl b 1 one_pos).tail e' = (Witness.curl b 1 one_pos).head e) :
    Knot.kinkKnot c j (curlParam e' 0) = Knot.kinkKnot c i (curlParam e 1) := by
  obtain rfl := Subsingleton.elim i j
  fin_cases e <;> fin_cases e' <;>
    first
      | (exfalso; simp at h <;> norm_num at h <;> done)
      | (simp [curlParam, curlStart, curlLength]; norm_num; done)
      | (simp [curlParam, curlStart, curlLength]
         rw [show π / 2 * (3 + 2⁻¹) = π / 2 * (-1 / 2) + 2 * π by ring,
           (Knot.kinkKnot c).periodic i _])

theorem exists_kinkKnot_curlParam (c : ℝ) (i j : Fin 1) (θ : ℝ) :
    ∃ e, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      Knot.kinkKnot c i θ = Knot.kinkKnot c j (curlParam e s) := by
  obtain rfl := Subsingleton.elim i j
  obtain ⟨h0, h4⟩ := toIcoMod_mem_Ico two_pi_pos (π / 2 * (-1 / 2)) θ
  have hθ : Knot.kinkKnot c i θ =
      Knot.kinkKnot c i (toIcoMod two_pi_pos (π / 2 * (-1 / 2)) θ) := by
    rw [← self_sub_toIcoDiv_zsmul, ((Knot.kinkKnot c).periodic i).sub_zsmul_eq]
  set t := toIcoMod two_pi_pos (π / 2 * (-1 / 2)) θ
  have key : ∀ e : Fin 6, curlParam e 0 ≤ t → t ≤ curlParam e 1 →
      ∃ e, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        Knot.kinkKnot c i θ = Knot.kinkKnot c i (curlParam e s) := by
    intro e h₁ h₂
    have hl : curlParam e 0 < curlParam e 1 := strictMono_curlParam e one_pos
    obtain ⟨s, hs, h⟩ := exists_affine_eq (b := curlParam e 1 - curlParam e 0)
      (sub_pos.2 hl) h₁ (by linarith)
    exact ⟨e, s, hs, hθ.trans (congrArg _ (by rw [← h]; unfold curlParam; ring))⟩
  rcases le_or_gt t (π / 4) with a | a
  · exact key 0 (by simp [curlParam, curlStart]; linarith)
      (by simp [curlParam, curlStart, curlLength]; linarith)
  rcases le_or_gt t (π / 2) with b | b
  · exact key 1 (by simp [curlParam, curlStart]; linarith)
      (by simp [curlParam, curlStart, curlLength]; linarith)
  rcases le_or_gt t (3 * π / 4) with g | g
  · exact key 2 (by simp [curlParam, curlStart]; linarith)
      (by simp [curlParam, curlStart, curlLength]; linarith)
  rcases le_or_gt t (5 * π / 4) with d | d
  · exact key 3 (by simp [curlParam, curlStart]; linarith)
      (by simp [curlParam, curlStart, curlLength]; linarith)
  rcases le_or_gt t (3 * π / 2) with f | f
  · exact key 4 (by simp [curlParam, curlStart]; linarith)
      (by simp [curlParam, curlStart, curlLength]; linarith)
  · exact key 5 (by simp [curlParam, curlStart]; linarith)
      (by simp [curlParam, curlStart, curlLength]; linarith)

/-- The two segments of the curl that form the crossing meet in their middles only. -/
theorem curl_crossing (b : Bool) {s s' : ℝ}
    (h : AffineMap.lineMap ((Witness.curl b 1 one_pos).tail (0 : Fin 6))
          ((Witness.curl b 1 one_pos).head (0 : Fin 6)) s =
        AffineMap.lineMap ((Witness.curl b 1 one_pos).tail (3 : Fin 6))
          ((Witness.curl b 1 one_pos).head (3 : Fin 6)) s') :
    s = 1 / 2 ∧ s' = 1 / 2 := by
  simp [AffineMap.lineMap_apply_module', Prod.ext_iff] at h
  constructor <;> linarith

/-- At the crossing the segment from `(0, 0)` runs through the higher branch. -/
theorem kinkKnot_crossing (c : ℝ) (i j : Fin 1) :
    Knot.kinkKnot c j (curlParam 3 (1 / 2)) 2 < Knot.kinkKnot c i (curlParam 0 (1 / 2)) 2 := by
  rw [Knot.kinkKnot_apply_two, Knot.kinkKnot_apply_two,
    show curlParam 3 (1 / 2) = π by simp [curlParam, curlStart, curlLength]; ring,
    show curlParam 0 (1 / 2) = 0 by simp [curlParam, curlStart, curlLength]; ring, cos_pi, cos_zero]
  norm_num

end FoamCat.DrawnCurves

end
