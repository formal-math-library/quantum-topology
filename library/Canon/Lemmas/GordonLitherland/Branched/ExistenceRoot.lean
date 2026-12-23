/-
Square roots of a complex number whose imaginary part lies on a line in space.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Vector-valued square roots

For a real number `p` and a vector `h` of a real inner product space a pair `(a, v)` is a square
root of `(p, h)` when `a ^ 2 - ‖v‖ ^ 2 = p` and `2 a • v = h`.  For `h = g • ν` with a unit vector
`ν` it is the square root `a + i c`, `v = c • ν`, of `p + i g`.

## Main definitions

* `Knot.GordonLitherland.rootFst`, `Knot.GordonLitherland.rootSnd`: the root with `0 ≤ a`.

## Main results

* `Knot.GordonLitherland.rootFst_pos_iff`, `Knot.GordonLitherland.rootFst_eqs`.
* `Knot.GordonLitherland.eq_root_or_neg_of_eqs`: there are no roots but two.
* `Knot.GordonLitherland.contDiffAt_rootFst`, `Knot.GordonLitherland.contDiffAt_rootSnd`.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace Knot.GordonLitherland

variable {V : Type*} [NormedAddCommGroup V]

/-- The first coordinate of the square root of `(p, h)` in the right half-plane. -/
def rootFst (p : ℝ) (h : V) : ℝ := Real.sqrt ((Real.sqrt (p ^ 2 + ‖h‖ ^ 2) + p) / 2)

/-- The second coordinate of the square root of `(p, h)` in the right half-plane. -/
def rootSnd [InnerProductSpace ℝ V] (p : ℝ) (h : V) : V := (2 * rootFst p h)⁻¹ • h

variable {p : ℝ} {h : V}

/-- The root is in the right half-plane. -/
theorem rootFst_nonneg : 0 ≤ rootFst p h := Real.sqrt_nonneg _

/-- The modulus is at least the absolute value of the real part. -/
theorem abs_le_sqrt_sq_add : |p| ≤ Real.sqrt (p ^ 2 + ‖h‖ ^ 2) :=
  Real.abs_le_sqrt (by nlinarith [norm_nonneg h])

/-- The square of the real part of the root. -/
theorem rootFst_sq : rootFst p h ^ 2 = (Real.sqrt (p ^ 2 + ‖h‖ ^ 2) + p) / 2 :=
  Real.sq_sqrt (by linarith [abs_le_sqrt_sq_add (p := p) (h := h), neg_abs_le p])

/-- The root is not imaginary exactly when the number is not a nonpositive real. -/
theorem rootFst_pos_iff : 0 < rootFst p h ↔ h ≠ 0 ∨ 0 < p := by
  rw [rootFst, Real.sqrt_pos]
  constructor
  · intro h1
    by_contra h2
    rw [not_or, not_not, not_lt] at h2
    rw [h2.1] at h1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs, abs_of_nonpos h2.2] at h1
    linarith
  · rintro (h1 | h1)
    · have : Real.sqrt (p ^ 2) < Real.sqrt (p ^ 2 + ‖h‖ ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg p) (by
          have := pow_pos (norm_pos_iff.2 h1) 2
          linarith)
      rw [Real.sqrt_sq_eq_abs] at this
      linarith [neg_abs_le p]
    · linarith [Real.sqrt_nonneg (p ^ 2 + ‖h‖ ^ 2)]

variable [InnerProductSpace ℝ V]

/-- The root squares to the number. -/
theorem rootFst_eqs (ha : 0 < rootFst p h) :
    rootFst p h ^ 2 - ‖rootSnd p h‖ ^ 2 = p ∧ (2 * rootFst p h) • rootSnd p h = h := by
  refine ⟨?_, by rw [rootSnd, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩
  have hn : ‖rootSnd p h‖ ^ 2 = ‖h‖ ^ 2 / (4 * rootFst p h ^ 2) := by
    rw [rootSnd, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * rootFst p h)]
    field_simp
    ring
  have hR := Real.sq_sqrt (show 0 ≤ p ^ 2 + ‖h‖ ^ 2 by positivity)
  have ha2 : 0 < rootFst p h ^ 2 := by positivity
  have hh : ‖h‖ ^ 2 / (4 * rootFst p h ^ 2) = (Real.sqrt (p ^ 2 + ‖h‖ ^ 2) - p) / 2 := by
    rw [div_eq_iff (by positivity), rootFst_sq]
    linear_combination -hR
  rw [hn, hh, rootFst_sq]
  ring

/-- The square roots of a number are the root and its negative. -/
theorem eq_root_or_neg_of_eqs {a : ℝ} {v : V} (ha : a ≠ 0) (h1 : a ^ 2 - ‖v‖ ^ 2 = p)
    (h2 : (2 * a) • v = h) :
    (a = rootFst p h ∧ v = rootSnd p h) ∨ (a = -rootFst p h ∧ v = -rootSnd p h) := by
  have hn : ‖h‖ = 2 * |a| * ‖v‖ := by
    rw [← h2, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
  have hs : rootFst p h = |a| := by
    rw [rootFst, hn]
    have : Real.sqrt (p ^ 2 + (2 * |a| * ‖v‖) ^ 2) = a ^ 2 + ‖v‖ ^ 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← h1, mul_pow, mul_pow, sq_abs]
      ring
    rw [this, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  have hv : v = (2 * a)⁻¹ • h := by
    rw [← h2, smul_smul, inv_mul_cancel₀ (by simpa using ha), one_smul]
  rcases le_or_gt 0 a with h0 | h0
  · exact Or.inl ⟨by rw [hs, abs_of_nonneg h0], by rw [rootSnd, hs, abs_of_nonneg h0, hv]⟩
  · refine Or.inr ⟨by rw [hs, abs_of_neg h0, neg_neg], ?_⟩
    rw [rootSnd, hs, abs_of_neg h0, ← neg_smul, ← inv_neg, hv]
    congr 2
    ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → ℝ} {H : X → V} {x : X}

/-- The root depends smoothly on the number off the nonpositive reals. -/
theorem contDiffAt_rootFst (hP : ContDiffAt ℝ ∞ P x) (hH : ContDiffAt ℝ ∞ H x)
    (ha : 0 < rootFst (P x) (H x)) : ContDiffAt ℝ ∞ (fun y => rootFst (P y) (H y)) x := by
  have h1 : P x ^ 2 + ‖H x‖ ^ 2 ≠ 0 := by
    intro h0
    have hp : P x = 0 := by nlinarith [norm_nonneg (H x)]
    have hh : ‖H x‖ = 0 := by nlinarith [norm_nonneg (H x)]
    simp [rootFst, hp, hh] at ha
  have h2 : (Real.sqrt (P x ^ 2 + ‖H x‖ ^ 2) + P x) / 2 ≠ 0 := fun h0 => by
    simp [rootFst, h0] at ha
  exact ((((hP.pow 2).add (hH.norm_sq ℝ)).sqrt h1).add hP).div_const 2 |>.sqrt h2

/-- The second coordinate of the root depends smoothly on the number off the nonpositive
reals. -/
theorem contDiffAt_rootSnd (hP : ContDiffAt ℝ ∞ P x) (hH : ContDiffAt ℝ ∞ H x)
    (ha : 0 < rootFst (P x) (H x)) : ContDiffAt ℝ ∞ (fun y => rootSnd (P y) (H y)) x :=
  (((contDiffAt_rootFst hP hH ha).const_smul (2 : ℝ)).inv (by simpa using ha.ne')).smul hH

end Knot.GordonLitherland
