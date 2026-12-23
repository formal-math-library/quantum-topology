/-
The profile of the model zigzag: a cubic glued to the identity.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The profile of the model zigzag

A smooth function of the line that is the identity off `(-1, 1)` and has exactly two critical
points in between, a nondegenerate maximum with the value `1` followed by a nondegenerate minimum
with the value `-1`.  Inserting its graph into a straight piece of a knot gives birth to a zigzag
(a pair of critical points of the height) without changing the knot elsewhere.

## Main results

* `Kontsevich.Invariance.exists_zigzagProfile`: such a function exists.
* `Kontsevich.Invariance.nonempty_zigzagProfile`: there is a zigzag profile
  (`Kontsevich.Invariance.ZigzagProfile`).

The profile of the proof is the cubic `32 x ^ 3 - 6 x` (critical points `-1 / 4` and `1 / 4`
with the values `1` and `-1`) for `|x| ≤ 3 / 10`, the identity for `9 / 20 ≤ |x|`, and between
them the two are glued by a cut-off that is a smooth transition in `x ^ 2`; there the derivative
of the cut-off only adds to the positive derivative, since the cubic lies on the side of the
identity towards which the cut-off moves.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

namespace ZigzagModel

variable {p : ℝ → ℝ}

/-- The candidate profile is smooth. -/
theorem contDiff_of_forall_eq
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x))) :
    ContDiff ℝ ∞ p := by
  have hfun : p = fun x => 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)) :=
    funext hp
  rw [hfun]
  have h1 : ContDiff ℝ ∞ fun x : ℝ => (x ^ 2 - 9 / 100) * (80 / 9) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) :=
    Real.smoothTransition.contDiff.comp h1
  fun_prop

/-- The derivative of the candidate profile. -/
theorem hasDerivAt_of_forall_eq
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    (x : ℝ) :
    HasDerivAt p
      ((1 - Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9))) * (96 * x ^ 2 - 6) +
        Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) +
        deriv Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) *
          (160 / 9 * x ^ 2 * (7 - 32 * x ^ 2))) x := by
  have hu : HasDerivAt (fun y : ℝ => (y ^ 2 - 9 / 100) * (80 / 9)) (2 * x * (80 / 9)) x := by
    have := ((hasDerivAt_pow 2 x).sub_const (9 / 100)).mul_const (80 / 9)
    simpa using this
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)))
      ((x ^ 2 - 9 / 100) * (80 / 9)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hχ := hT.comp x hu
  have hC : HasDerivAt (fun y : ℝ => 32 * y ^ 3 - 6 * y) (96 * x ^ 2 - 6) x := by
    have h := ((hasDerivAt_pow 3 x).const_mul 32).sub ((hasDerivAt_id' x).const_mul 6)
    exact h.congr_deriv (by norm_num; ring)
  have hD : HasDerivAt (fun y : ℝ => y - (32 * y ^ 3 - 6 * y)) (1 - (96 * x ^ 2 - 6)) x :=
    (hasDerivAt_id' x).sub hC
  have hfun : p = fun y => 32 * y ^ 3 - 6 * y +
      Real.smoothTransition ((y ^ 2 - 9 / 100) * (80 / 9)) * (y - (32 * y ^ 3 - 6 * y)) :=
    funext hp
  rw [hfun]
  exact (hC.add (hχ.mul hD)).congr_deriv (by simp only [Function.comp_apply]; ring)

/-- On the inner disc the candidate profile is the cubic. -/
theorem eq_cubic_of_sq_le
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    {x : ℝ} (hx : x ^ 2 ≤ 9 / 100) : p x = 32 * x ^ 3 - 6 * x := by
  rw [hp, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul, add_zero]

/-- Off the outer disc the candidate profile is the identity. -/
theorem eq_self_of_le_sq
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    {x : ℝ} (hx : 81 / 400 ≤ x ^ 2) : p x = x := by
  rw [hp, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]
  ring

/-- Inside the inner disc the derivative of the candidate profile is that of the cubic. -/
theorem deriv_eq_of_sq_lt
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    {x : ℝ} (hx : x ^ 2 < 9 / 100) : deriv p x = 96 * x ^ 2 - 6 := by
  have hev : p =ᶠ[𝓝 x] fun y => 32 * y ^ 3 - 6 * y := by
    have hopen : IsOpen {y : ℝ | y ^ 2 < 9 / 100} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact eq_cubic_of_sq_le hp (le_of_lt hy)
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_pow 3 x).const_mul 32).sub ((hasDerivAt_id' x).const_mul 6)
  exact (h.congr_deriv (by norm_num; ring)).deriv

/-- Inside the inner disc the second derivative of the candidate profile is that of the
cubic. -/
theorem deriv_deriv_eq_of_sq_lt
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    {x : ℝ} (hx : x ^ 2 < 9 / 100) : deriv (deriv p) x = 192 * x := by
  have hev : deriv p =ᶠ[𝓝 x] fun y => 96 * y ^ 2 - 6 := by
    have hopen : IsOpen {y : ℝ | y ^ 2 < 9 / 100} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact deriv_eq_of_sq_lt hp hy
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_pow 2 x).const_mul 96).sub_const 6
  exact (h.congr_deriv (by norm_num; ring)).deriv

/-- Off the outer disc the derivative of the candidate profile is `1`. -/
theorem deriv_eq_one_of_lt_sq
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    {x : ℝ} (hx : 81 / 400 < x ^ 2) : deriv p x = 1 := by
  have hev : p =ᶠ[𝓝 x] fun y => y := by
    have hopen : IsOpen {y : ℝ | 81 / 400 < y ^ 2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact eq_self_of_le_sq hp (le_of_lt hy)
  rw [hev.deriv_eq]
  exact (hasDerivAt_id' x).deriv

/-- On the ring where the cut-off acts the derivative of the candidate profile is positive. -/
theorem deriv_pos_of_le_sq
    (hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)))
    {x : ℝ} (h1 : 9 / 100 ≤ x ^ 2) (h2 : x ^ 2 ≤ 7 / 32) : 0 < deriv p x := by
  rw [(hasDerivAt_of_forall_eq hp x).deriv]
  have hc0 : 0 ≤ Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) :=
    Real.smoothTransition.nonneg _
  have hc1 : Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) ≤ 1 :=
    Real.smoothTransition.le_one _
  have hw : 0 ≤ deriv Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h3 : 0 ≤ 160 / 9 * x ^ 2 * (7 - 32 * x ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ (1 - Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9))) *
      (96 * x ^ 2 - 6 - 2) := mul_nonneg (by linarith) (by linarith)
  have h5 := mul_nonneg hw h3
  linarith

end ZigzagModel

open ZigzagModel in
/-- **The profile of the model zigzag.**  There is a smooth function of the line which is the
identity off `(-1, 1)` and has exactly two critical points `xP < xQ` in between, a nondegenerate
maximum with the value `1` at `xP` and a nondegenerate minimum with the value `-1` at `xQ`: it
increases up to `xP`, decreases from `xP` to `xQ` and increases after `xQ`. -/
theorem exists_zigzagProfile : ∃ (p : ℝ → ℝ) (xP xQ : ℝ), ContDiff ℝ ∞ p ∧
    (∀ x, 1 ≤ |x| → p x = x) ∧ -1 < xP ∧ xP < xQ ∧ xQ < 1 ∧ p xP = 1 ∧ p xQ = -1 ∧
    (∀ x, x < xP → 0 < deriv p x) ∧ deriv p xP = 0 ∧
    (∀ x, xP < x → x < xQ → deriv p x < 0) ∧ deriv p xQ = 0 ∧
    (∀ x, xQ < x → 0 < deriv p x) ∧ deriv (deriv p) xP < 0 ∧ 0 < deriv (deriv p) xQ := by
  let p : ℝ → ℝ := fun x => 32 * x ^ 3 - 6 * x +
    Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x))
  have hp : ∀ x, p x = 32 * x ^ 3 - 6 * x +
      Real.smoothTransition ((x ^ 2 - 9 / 100) * (80 / 9)) * (x - (32 * x ^ 3 - 6 * x)) :=
    fun x => rfl
  have hpos : ∀ x : ℝ, 1 / 16 < x ^ 2 → 0 < deriv p x := by
    intro x hx
    rcases lt_or_ge (x ^ 2) (9 / 100) with h1 | h1
    · rw [deriv_eq_of_sq_lt hp h1]
      linarith
    · rcases le_or_gt (x ^ 2) (7 / 32) with h2 | h2
      · exact deriv_pos_of_le_sq hp h1 h2
      · rw [deriv_eq_one_of_lt_sq hp (by linarith)]
        exact one_pos
  refine ⟨p, -1 / 4, 1 / 4, contDiff_of_forall_eq hp, ?_, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine eq_self_of_le_sq hp ?_
    nlinarith [sq_abs x, abs_nonneg x]
  · rw [eq_cubic_of_sq_le hp (by norm_num)]
    norm_num
  · rw [eq_cubic_of_sq_le hp (by norm_num)]
    norm_num
  · intro x hx
    exact hpos x (by nlinarith)
  · rw [deriv_eq_of_sq_lt hp (by norm_num)]
    norm_num
  · intro x h1 h2
    have hx : x ^ 2 < 1 / 16 := by nlinarith
    rw [deriv_eq_of_sq_lt hp (by linarith)]
    linarith
  · rw [deriv_eq_of_sq_lt hp (by norm_num)]
    norm_num
  · intro x hx
    exact hpos x (by nlinarith)
  · rw [deriv_deriv_eq_of_sq_lt hp (by norm_num)]
    norm_num
  · rw [deriv_deriv_eq_of_sq_lt hp (by norm_num)]
    norm_num

/-- **There is a zigzag profile.** -/
theorem nonempty_zigzagProfile : Nonempty ZigzagProfile := by
  obtain ⟨p, xP, xQ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    exists_zigzagProfile
  exact ⟨⟨p, xP, xQ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

end Invariance

end Kontsevich

end
