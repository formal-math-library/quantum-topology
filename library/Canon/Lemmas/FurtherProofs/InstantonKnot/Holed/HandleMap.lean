/-
A smooth map of a torus to the circle which is constant near a disc.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A map of a torus to the circle which is constant near a disc

The second angle of a torus is changed near zero, so that the map to the circle is constant there.
It keeps its degree along the second circle.

## Main definitions

* `FurtherProofs.InstantonKnot.staircase`: a smooth function which is constant near the integers
  and grows by one along each interval between them.
* `FurtherProofs.InstantonKnot.handleMap`: the map of the torus.

## Main results

* `FurtherProofs.InstantonKnot.contMDiff_handleMap`
* `FurtherProofs.InstantonKnot.handleMap_torusMap`: the map in the coordinates of the plane.
* `FurtherProofs.InstantonKnot.isLocalDiffeomorph_torusMap`: the plane covers the torus.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold Metric HeegaardFloer FurtherProofs.PropertyP
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function which is constant near the integers and grows by one between them. -/
def staircase (y : ℝ) : ℝ := ⌊y⌋ + Real.smoothTransition (3 * Int.fract y - 1)

theorem staircase_add_intCast (y : ℝ) (n : ℤ) : staircase (y + n) = staircase y + n := by
  rw [staircase, staircase, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

theorem staircase_add_one (y : ℝ) : staircase (y + 1) = staircase y + 1 := by
  simpa using staircase_add_intCast y 1

private theorem staircase_eq {n : ℤ} {y : ℝ} (h : n - 1 / 3 < y) (h' : y < n + 1) :
    staircase y = n + Real.smoothTransition (3 * (y - n) - 1) := by
  rcases le_or_gt (n : ℝ) y with h1 | h1
  · have h2 : ⌊y⌋ = n := Int.floor_eq_iff.2 ⟨h1, h'⟩
    rw [staircase, Int.fract, h2]
  · have h2 : ⌊y⌋ = n - 1 := Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)
    rw [staircase, Int.fract, h2, Real.smoothTransition.one_of_one_le (by push_cast; linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    push_cast
    ring

/-- The function is constant near zero. -/
theorem staircase_eq_zero {y : ℝ} (h : |y| < 1 / 3) : staircase y = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [staircase_eq (n := 0) (by push_cast; linarith) (by push_cast; linarith), Int.cast_zero,
    zero_add, Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- The function takes the value `1 / 2` modulo one only in the middle between integers. -/
theorem staircase_eq_half_iff {y : ℝ} {n : ℤ} : staircase y = n + 1 / 2 ↔ y = n + 1 / 2 := by
  have h1 := Real.smoothTransition.nonneg (3 * Int.fract y - 1)
  have h2 := Real.smoothTransition.le_one (3 * Int.fract y - 1)
  constructor
  · intro h
    rw [staircase] at h
    have h3 : (⌊y⌋ : ℝ) < n + 1 := by linarith
    have h4 : (n : ℝ) < ⌊y⌋ + 1 := by linarith
    obtain rfl : ⌊y⌋ = n := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h3))
      (Int.lt_add_one_iff.1 (by exact_mod_cast h4))
    have h5 := Real.smoothTransition_eq_half_iff.1 (add_left_cancel h)
    rw [Int.fract] at h5
    linarith
  · rintro rfl
    rw [staircase_eq (n := n) (by linarith) (by linarith), add_sub_cancel_left,
      show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half]

theorem hasDerivAt_staircase_half : HasDerivAt staircase 6 (1 / 2) := by
  have h1 : HasDerivAt (fun y : ℝ => 3 * y - 1) 3 (1 / 2) :=
    (((hasDerivAt_id _).const_mul 3).sub_const 1).congr_deriv (mul_one _)
  have h2 : HasDerivAt Real.smoothTransition 2 (3 * (1 / 2) - 1) := by
    convert Real.smoothTransition_hasDerivAt_half using 1
    norm_num
  refine ((h2.comp (1 / 2 : ℝ) h1).congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with y hy
  rw [staircase_eq (n := 0) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2])]
  simp

theorem contDiff_staircase : ContDiff ℝ ∞ staircase := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have h1 : ContDiff ℝ ∞ fun z : ℝ => ⌊y⌋ + Real.smoothTransition (3 * (z - ⌊y⌋) - 1) :=
    contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (⌊y⌋ : ℝ) - 1 / 3 < y by linarith [Int.floor_le y])
    (Int.lt_floor_add_one y)] with z hz using staircase_eq hz.1 hz.2

theorem torusMap_surjective : Function.Surjective torusMap := fun p => by
  refine ⟨⟨(p.1 : ℂ).arg / (2 * π), (p.2 : ℂ).arg / (2 * π)⟩, ?_⟩
  have h (u : Circle) : 2 * π * ((u : ℂ).arg / (2 * π)) = (u : ℂ).arg := by field_simp
  rw [torusMap, AngleTorus.proj, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h, h,
    Circle.exp_arg, Circle.exp_arg]
  rfl

/-- The plane covers the torus. -/
theorem isLocalDiffeomorph_torusMap : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ torusMap := fun z =>
  isLocalDiffeomorphAt_symm_torusMap (L := .refl AngleTorus) (fun p => by
    rw [OpenPartialHomeomorph.refl_trans]
    exact chart_mem_atlas ℂ p) (mem_univ (torusMap z))

/-- A map of the torus to the circle which has degree one along the second circle and is constant
near the origin. -/
def handleMap (p : AngleTorus) : FlatTorus 1 :=
  FlatTorus.proj (WithLp.toLp 2 fun _ => staircase ((p.2 : ℂ).arg / (2 * π)))

/-- The map in the coordinates of the plane. -/
theorem handleMap_torusMap (z : ℂ) :
    handleMap (torusMap z) = FlatTorus.proj (WithLp.toLp 2 fun _ => staircase z.im) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * z.im)))
  have h1 : (torusMap z).2 = Circle.exp (2 * π * z.im) := by
    show Circle.exp (((2 * π : ℝ) : ℂ) * z).im = _
    rw [Complex.im_ofReal_mul]
  have h2 : ((torusMap z).2 : ℂ).arg / (2 * π) = z.im + m := by
    rw [h1, hm]
    field_simp
  rw [handleMap, h2, staircase_add_intCast]
  exact FlatTorus.proj_eq_proj_iff.2 fun _ => ⟨-m, by simp⟩

theorem contMDiff_handleMap : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ handleMap := by
  refine (isLocalDiffeomorph_torusMap.contMDiff_comp_iff torusMap_surjective).1 ?_
  rw [show handleMap ∘ torusMap = _ from funext handleMap_torusMap]
  refine (FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff ?_)
  exact (PiLp.contDiff_toLp (n := ∞)).comp (contDiff_pi.2 fun _ =>
    contDiff_staircase.comp Complex.imCLM.contDiff)

end FurtherProofs.InstantonKnot
