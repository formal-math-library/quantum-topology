/-
The bent height profile of a slide of an arc and the level function of the bent new curve.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Steps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The bent profile of a slide of an arc

In the model annulus the slid arc is the line at the height `2 + h` and the new one the profile
raised by `h`.  The new coordinate `X = -(v + (x ^ 2 + v ^ 2 - 1) / 10)` keeps the unit circle
round and bends both to graphs over `x ^ 2`, decreasing ones.  So both are level curves: the line
of a function linear in `X`, the profile of the inverse of its bending.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.bentHeight`: the profile as a function of the square.
* `FloerTheory.BorderedUniqueness.Lower.arcRoot`, `arcLeft`: the bent line.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_arcLevel`: the level function of the bent profile.
-/

open Set Filter Function Topology
open FloerTheory.BorderedMoves (slideProfile)
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The raised profile over `x`, as a function of `x ^ 2`. -/
def bentHeight (h u : ℝ) : ℝ :=
  2 + h - 5 * Real.smoothTransition (3 - √u)

/-- The bent coordinate of a point at the height `v` over the square `u`. -/
def bentAxis (u v : ℝ) : ℝ :=
  -(v + (u + v ^ 2 - 1) / 10)

/-- Where the bent line crosses the axis. -/
def arcRoot (h : ℝ) : ℝ :=
  bentAxis 0 (2 + h)

/-- The level function of the bent line. -/
def arcLeft (h X : ℝ) : ℝ :=
  10 * (arcRoot h - X)

/-- The profile is that function of the square. -/
theorem bentHeight_sq (h x : ℝ) : bentHeight h (x ^ 2) = slideProfile x + h := by
  rw [bentHeight, Real.sqrt_sq_eq_abs, slideProfile]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, Real.smoothTransition.one_of_one_le (x := x + 3) (by linarith), one_mul]
    ring
  · rw [abs_of_nonpos hx, Real.smoothTransition.one_of_one_le (x := 3 - x) (by linarith), mul_one,
      sub_neg_eq_add, add_comm 3 x]
    ring

/-- The profile is between `h - 3` and `h + 2`. -/
theorem bentHeight_mem (h u : ℝ) : bentHeight h u ∈ Icc (h - 3) (h + 2) := by
  have h1 := Real.smoothTransition.le_one (3 - √u)
  have h2 := Real.smoothTransition.nonneg (3 - √u)
  constructor <;> · rw [bentHeight]; linarith

/-- Over the middle the profile is lowest. -/
theorem bentHeight_of_le {h u : ℝ} (hu : u ≤ 4) : bentHeight h u = h - 3 := by
  have : √u ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hu
  rw [bentHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- At the ends it is the line. -/
theorem bentHeight_of_ge {h u : ℝ} (hu : 9 ≤ u) : bentHeight h u = 2 + h := by
  have : 3 ≤ √u := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]]
    exact Real.sqrt_le_sqrt hu
  rw [bentHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The profile is smooth. -/
theorem contDiff_bentHeight (h : ℝ) : ContDiff ℝ ∞ (bentHeight h) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u 4 with hu | hu
  · refine (contDiffAt_const (c := h - 3)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact bentHeight_of_le (le_of_lt hv)
  · exact contDiffAt_const.sub (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp
      u (contDiffAt_const.sub (Real.contDiffAt_sqrt (by linarith)))))

/-- The profile grows. -/
theorem monotone_bentHeight (h : ℝ) : Monotone (bentHeight h) := fun u v huv => by
  have := Real.smoothTransition.monotone
    (show 3 - √v ≤ 3 - √u by linarith [Real.sqrt_le_sqrt huv])
  simp only [bentHeight]
  linarith

/-- At most heights the bent coordinate is decreasing in the height. -/
theorem bentAxis_le_iff {u v w : ℝ} (hv : -5 < v) (hw : -5 < w) :
    bentAxis u v ≤ bentAxis u w ↔ w ≤ v := by
  simp only [bentAxis]
  constructor <;> intro h <;> nlinarith

/-- At most heights the bent coordinate determines the height. -/
theorem bentAxis_eq_iff {u v w : ℝ} (hv : -5 < v) (hw : -5 < w) :
    bentAxis u v = bentAxis u w ↔ v = w := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  exact le_antisymm ((bentAxis_le_iff hw hv).1 h.ge) ((bentAxis_le_iff hv hw).1 h.le)

/-- The bent line. -/
theorem bentAxis_line (h u : ℝ) : bentAxis u (2 + h) = arcRoot h - u / 10 := by
  simp only [bentAxis, arcRoot]
  ring

variable {h : ℝ}

/-- The level function of the bent line takes the square at the bent coordinate of the line. -/
theorem arcLeft_eq_iff {u X : ℝ} : u = arcLeft h X ↔ X = bentAxis u (2 + h) := by
  rw [bentAxis_line, arcLeft]
  constructor <;> intro e <;> linarith

/-- **The level function of the bent profile**: smooth, decreasing, with the bending as
inverse. -/
theorem exists_arcLevel (hh : h ∈ Icc (0 : ℝ) 1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ StrictAnti q ∧ (∀ X, deriv q X < 0) ∧
      (∀ u, q (bentAxis u (bentHeight h u)) = u) ∧
      ∀ X, bentAxis (q X) (bentHeight h (q X)) = X := by
  set ρ : ℝ → ℝ := fun u => -bentAxis u (bentHeight h u) with hρ
  have hρs : ContDiff ℝ ∞ ρ := by
    simp only [hρ, bentAxis, neg_neg]
    exact (contDiff_bentHeight h).add
      (((contDiff_id.add ((contDiff_bentHeight h).pow 2)).sub contDiff_const).div_const _)
  have hd : ∀ u, HasDerivAt ρ (deriv (bentHeight h) u * (1 + bentHeight h u / 5) + 1 / 10) u := by
    intro u
    have hp := ((contDiff_bentHeight h).differentiable (by simp) u).hasDerivAt
    have h1 : ρ = fun u => bentHeight h u + (u + bentHeight h u ^ 2 - 1) / 10 := by
      simp only [hρ, bentAxis, neg_neg]
    rw [h1]
    refine (hp.add ((((hasDerivAt_id u).add (hp.pow 2)).sub_const 1).div_const 10)).congr_deriv ?_
    push_cast
    ring
  have hpos : ∀ u, 0 < deriv (bentHeight h) u * (1 + bentHeight h u / 5) + 1 / 10 := fun u => by
    have h1 : 0 ≤ deriv (bentHeight h) u := (monotone_bentHeight h).deriv_nonneg
    have h2 : 0 ≤ 1 + bentHeight h u / 5 := by linarith [(bentHeight_mem h u).1, hh.1]
    positivity
  have hmono : StrictMono ρ := strictMono_of_deriv_pos fun u => by rw [(hd u).deriv]; exact hpos u
  have hbound : ∀ u, u / 10 - 4 ≤ ρ u ∧ ρ u ≤ u / 10 + 5 := fun u => by
    obtain ⟨h1, h2⟩ := bentHeight_mem h u
    simp only [hρ, bentAxis, neg_neg]
    constructor <;> nlinarith [hh.1, hh.2]
  have hsurj : Surjective ρ := hρs.continuous.surjective
    (tendsto_atTop.2 fun b => (eventually_ge_atTop (10 * (b + 4))).mono fun u hu => by
      linarith [(hbound u).1])
    (tendsto_atBot.2 fun b => (eventually_le_atBot (10 * (b - 5))).mono fun u hu => by
      linarith [(hbound u).2])
  set e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective ρ hsurj).toHomeomorph
  have he : ∀ u, e u = ρ u := fun u => rfl
  have hes : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv (fun u => (hpos u).ne') (fun u => hd u) hρs
  have hinv : ∀ u, e.symm (-bentAxis u (bentHeight h u)) = u := fun u => e.symm_apply_apply u
  have hinv' : ∀ X, bentAxis (e.symm (-X)) (bentHeight h (e.symm (-X))) = X := fun X => by
    have h1 : ρ (e.symm (-X)) = -X := e.apply_symm_apply (-X)
    simp only [hρ] at h1
    linarith
  have hanti : StrictAnti fun X => e.symm (-X) := fun X Y hXY =>
    (hmono.orderIsoOfSurjective ρ hsurj).symm.strictMono (by linarith : -Y < -X)
  refine ⟨fun X => e.symm (-X), hes.comp contDiff_neg, hanti, fun X => ?_, hinv, hinv'⟩
  have h1 : HasDerivAt e.symm (deriv (bentHeight h) (e.symm (-X)) *
      (1 + bentHeight h (e.symm (-X)) / 5) + 1 / 10)⁻¹ (-X) :=
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd _) (hpos _).ne'
      (Eventually.of_forall fun Y => e.apply_symm_apply Y)
  have h2 : HasDerivAt (fun X => e.symm (-X)) _ X := h1.comp X (hasDerivAt_neg X)
  rw [h2.deriv]
  nlinarith [inv_pos.2 (hpos (e.symm (-X)))]

end FloerTheory.BorderedUniqueness.Lower

end
