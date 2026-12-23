/-
The normalised Bergman kernel of the square torus.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.FurtherTheory.LogCurve.SquareTorus

/-!
# The constant of the Bergman kernel of the square torus

For the lattice of the Gaussian integers `℘ (i z) = -℘ z`. So the integrals of `℘` over a horizontal
and a vertical loop determine each other, and the periods of the normalised Bergman kernel give
their value.

## Main results

* `FurtherNotions.SquareTorus.constantC_eq`: the integral of `℘` over a horizontal loop is `-π`.
-/

noncomputable section

open Set TopologicalRecursion
open scoped Real Manifold

namespace FurtherNotions.SquareTorus

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin
open EynardOrantin.Torus FurtherTheory.SquareTorus

attribute [local instance] riemannSurface

/-- The Gaussian integers are turned by a right angle. -/
def turn : periods.lattice ≃ periods.lattice where
  toFun l := ⟨Complex.I * l, by
    obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 l.2
    exact PeriodPair.mem_lattice.2 ⟨-b, a, by rw [← h]; simp [periods]; ring_nf; simp⟩⟩
  invFun l := ⟨-Complex.I * l, by
    obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 l.2
    exact PeriodPair.mem_lattice.2 ⟨b, -a, by rw [← h]; simp [periods]; ring_nf; simp⟩⟩
  left_inv l := Subtype.ext (by simp [← mul_assoc])
  right_inv l := Subtype.ext (by simp [← mul_assoc])

/-- The function `℘` changes its sign when the plane is turned by a right angle. -/
theorem weierstrassP_I_mul (z : ℂ) :
    periods.weierstrassP (Complex.I * z) = -periods.weierstrassP z := by
  rw [PeriodPair.weierstrassP, ← turn.tsum_eq, PeriodPair.weierstrassP, ← tsum_neg]
  refine tsum_congr fun l => ?_
  show 1 / (Complex.I * z - Complex.I * l) ^ 2 - 1 / (Complex.I * l) ^ 2 = _
  rw [← mul_sub, mul_pow, mul_pow, Complex.I_sq, neg_one_mul, neg_one_mul, div_neg, div_neg]
  ring

/-- The integral of the form `(℘ (z - w) + k) dz` over a vertical loop that does not pass through
`w`. -/
theorem integralAlong_cycleB {x : ℝ} {i : Fin 1} {p : SquareTorus} (hp : p ∉ range (cycleB x i))
    (k : ℂ) : integralAlong (fun q => bergman p q + k) (cycleB x i) =
      Complex.I * (k - constantC) := by
  replace hp : ∀ n : ℤ, (Complex.I * (lift p - x)).im ≠ n := fun n hn => by
    refine hp ⟨(lift p).im, ?_⟩
    show proj _ = p
    have h1 : (lift p : ℂ) + ((-n : ℤ) + (0 : ℤ) * Complex.I) = x + (lift p).im * Complex.I := by
      refine Complex.ext ?_ (by simp)
      simp at hn ⊢
      linarith
    rw [← h1, proj_add_int, proj_lift]
  have h1 : ∀ t : ℝ, bergman p (loop x Complex.I t) + k =
      k - periods.weierstrassP (t + Complex.I * (lift p - x)) := fun t => by
    show periods.weierstrassP (lift p - lift (proj _)) + k = _
    have := periodic_of_proj_eq (f := fun w => periods.weierstrassP (lift p - w))
      (fun w l => by rw [sub_add_eq_sub_sub, periods.weierstrassP_sub_coe])
      (proj_lift (proj (x + t * Complex.I)))
    have h : (lift p : ℂ) - (x + t * Complex.I) =
        -(Complex.I * (t + Complex.I * (lift p - x))) := by
      linear_combination (lift p - x) * Complex.I_sq
    rw [← this, h, periods.weierstrassP_neg, weierstrassP_I_mul]
    ring
  have h2 : IntervalIntegrable
      (fun t : ℝ => periods.weierstrassP (t + Complex.I * (lift p - x))) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + Complex.I * (lift p - x))
        (differentiableAt_weierstrassP fun n => by simpa using hp n).continuousAt
        (by fun_prop)) _ _
  show ∫ t in (0 : ℝ)..1, (bergman p (loop x Complex.I t) + k) *
    deriv (extChartAt 𝓘(ℂ) (loop x Complex.I t) ∘ loop x Complex.I) t = _
  simp only [h1, deriv_extChartAt_loop]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const h2, integral_weierstrassP hp]
  simp [mul_comm]

/-- The integral of `℘` over a horizontal loop is `-π`. -/
theorem constantC_eq : constantC = -π := by
  have hK := (isNormalised_iff 0 0 (-constantC)).2 rfl
  let p : SquareTorus := proj ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I)
  have hA : ∀ i, p ∉ range (cycleA 0 i) := fun i ⟨s, hs⟩ => by
    obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (show proj _ = proj _ from hs)
    have h1 := congrArg Complex.im he
    simp at h1
    have h2 : ((2 * b : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * b = 1 := by exact_mod_cast h2
    omega
  have hB : ∀ i, p ∉ range (cycleB 0 i) := fun i ⟨s, hs⟩ => by
    obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (show proj _ = proj _ from hs)
    have h1 := congrArg Complex.re he
    simp at h1
    have h2 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * a = 1 := by exact_mod_cast h2
    omega
  have h := FurtherTheory.Marking.integralAlong_cycleB (isPeriodData 0 0) hK 0 hA hB
  rw [integralAlong_cycleB (hB 0)] at h
  have h1 : -constantC - constantC = 2 * π := mul_left_cancel₀ Complex.I_ne_zero (by rw [h]; ring)
  linear_combination -h1 / 2

end FurtherNotions.SquareTorus

end
