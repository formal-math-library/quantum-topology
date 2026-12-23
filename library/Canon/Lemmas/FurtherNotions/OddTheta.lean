/-
The odd theta function of the square lattice.
-/
import Canon.Lemmas.FurtherNotions.LogCurve.SquareTorusConstant
import Canon.Lemmas.FurtherNotions.OddTheta.OrderTwo
import Canon.Lemmas.TopologicalRecursion.SquareLatticeTheta

/-!
# The odd theta function of the square lattice

The logarithm of the odd theta function has the second derivative `-℘ - π`.

## Main results

* `FurtherNotions.OddTheta.difference_eq`: the second derivative of the logarithm.
* `FurtherNotions.OddTheta.exists_normalised_eq`: the function near its zero.
-/

noncomputable section

open Filter Metric RiemannSurface Set TopologicalRecursion.SquareTorusCurve
open scoped Real Topology

namespace FurtherNotions.OddTheta

/-- The odd theta function of the square lattice, up to a constant. -/
def oddTheta (z : ℂ) : ℂ :=
  Complex.exp (π * Complex.I * z) * jacobiTheta₂ (z + (1 + Complex.I) / 2) Complex.I

/-- It is entire. -/
theorem differentiable_oddTheta : Differentiable ℂ oddTheta := fun z =>
  (by fun_prop : DifferentiableAt ℂ (fun z => Complex.exp (π * Complex.I * z)) z).mul
    ((differentiableAt_jacobiTheta₂_fst _ (by simp)).comp z (by fun_prop))

/-- The shift by `1` changes its sign. -/
theorem oddTheta_add_one (z : ℂ) : oddTheta (z + 1) = -oddTheta z := by
  rw [oddTheta, add_right_comm, jacobiTheta₂_add_left, mul_add, mul_one, Complex.exp_add,
    Complex.exp_pi_mul_I, mul_neg_one, neg_mul, oddTheta]

/-- The factor of the theta functions for the shift by `i`. -/
def factor (z : ℂ) : ℂ := Complex.exp (-π * Complex.I * (Complex.I + 2 * z))

/-- The shift by `i` multiplies it by an exponential. -/
theorem oddTheta_add_I (z : ℂ) : oddTheta (z + Complex.I) = -(factor z * oddTheta z) := by
  have h1 : π * Complex.I * (z + Complex.I) +
      -π * Complex.I * (Complex.I + 2 * (z + (1 + Complex.I) / 2)) =
        -π * Complex.I * (Complex.I + 2 * z) + π * Complex.I * z - π * Complex.I := by ring
  rw [oddTheta, add_right_comm, jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add, h1,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, neg_mul, Complex.exp_add, mul_assoc,
    oddTheta, factor]

/-- It is odd. -/
theorem oddTheta_neg (z : ℂ) : oddTheta (-z) = -oddTheta z := by
  have h1 := jacobiTheta₂_add_left' (z - (1 + Complex.I) / 2) Complex.I
  have h2 := jacobiTheta₂_add_left (z + (Complex.I - 1) / 2) Complex.I
  rw [oddTheta, show -z + (1 + Complex.I) / 2 = -(z - (1 + Complex.I) / 2) by ring,
    jacobiTheta₂_neg_left, oddTheta]
  rw [show z - (1 + Complex.I) / 2 + Complex.I = z + (Complex.I - 1) / 2 by ring] at h1
  rw [h1, show z + (Complex.I - 1) / 2 + 1 = z + (1 + Complex.I) / 2 by ring] at h2
  rw [h2, ← mul_assoc, ← Complex.exp_add,
    show π * Complex.I * z + -π * Complex.I * (Complex.I + 2 * (z - (1 + Complex.I) / 2)) =
      π * Complex.I * -z + π * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- It vanishes at `0`. -/
theorem oddTheta_zero : oddTheta 0 = 0 := by
  have h := oddTheta_neg 0
  rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-- Its values after a turn of the plane by a right angle. -/
theorem oddTheta_I_mul (z : ℂ) :
    oddTheta (Complex.I * z) = Complex.I * Complex.exp (π * z ^ 2) * oddTheta z := by
  have h1 := jacobiTheta₂_functional_equation (Complex.I * z + (1 + Complex.I) / 2) Complex.I
  have h2 := jacobiTheta₂_add_left' (z + (1 - Complex.I) / 2) Complex.I
  have h3 : (Complex.I * z + (1 + Complex.I) / 2) / Complex.I = z + (1 - Complex.I) / 2 := by
    rw [div_eq_iff Complex.I_ne_zero]
    linear_combination Complex.I_sq / 2
  have h4 : -1 / Complex.I = Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]
  rw [show z + (1 - Complex.I) / 2 + Complex.I = z + (1 + Complex.I) / 2 by ring] at h2
  rw [h3, h4, neg_mul, Complex.I_mul_I, neg_neg, Complex.one_cpow, div_one, one_mul] at h1
  have h5 : π * Complex.I * (Complex.I * z) +
      -π * Complex.I * (Complex.I * z + (1 + Complex.I) / 2) ^ 2 / Complex.I =
        π / 2 * Complex.I + π * z ^ 2 + π * Complex.I * z +
          -π * Complex.I * (Complex.I + 2 * (z + (1 - Complex.I) / 2)) := by
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h6 := congrArg Complex.exp h5
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I] at h6
  rw [oddTheta, h1, oddTheta, h2]
  linear_combination h6 * jacobiTheta₂ (z + (1 - Complex.I) / 2) Complex.I

/-- The derivative is entire. -/
theorem differentiable_deriv : Differentiable ℂ (deriv oddTheta) :=
  fun z => (differentiable_oddTheta.analyticAt z).deriv.differentiableAt

/-- The second derivative is entire. -/
theorem differentiable_deriv_deriv : Differentiable ℂ (deriv (deriv oddTheta)) :=
  fun z => (differentiable_deriv.analyticAt z).deriv.differentiableAt

/-- The derivative of a function that the shift by `1` multiplies by `-1`. -/
theorem deriv_add_one {f : ℂ → ℂ} (h : ∀ z, f (z + 1) = -f z) (z : ℂ) :
    deriv f (z + 1) = -deriv f z := by
  rw [← deriv_comp_add_const, ← deriv.fun_neg]
  exact congrArg (deriv · z) (funext h)

/-- The derivative of a function that the shift by `i` takes to the multiple of another. -/
theorem deriv_add_I {f g : ℂ → ℂ} (h : ∀ z, f (z + Complex.I) = -(factor z * g z))
    (hg : Differentiable ℂ g) (z : ℂ) :
    deriv f (z + Complex.I) = -(factor z * (deriv g z - 2 * π * Complex.I * g z)) := by
  have h1 : HasDerivAt factor (factor z * (-π * Complex.I * (2 * 1))) z :=
    (((hasDerivAt_id z).const_mul 2).const_add Complex.I |>.const_mul (-π * Complex.I)).cexp
  rw [← deriv_comp_add_const, funext h]
  refine (h1.mul (hg z).hasDerivAt).fun_neg.deriv.trans ?_
  ring

/-- The shift by `i` for the derivative. -/
theorem deriv_oddTheta_add_I (z : ℂ) : deriv oddTheta (z + Complex.I) =
    -(factor z * (deriv oddTheta z - 2 * π * Complex.I * oddTheta z)) :=
  deriv_add_I oddTheta_add_I differentiable_oddTheta z

/-- The shift by `i` for the second derivative. -/
theorem deriv_deriv_oddTheta_add_I (z : ℂ) : deriv (deriv oddTheta) (z + Complex.I) =
    -(factor z * (deriv (deriv oddTheta) z - 4 * π * Complex.I * deriv oddTheta z -
      4 * π ^ 2 * oddTheta z)) := by
  have h1 : Differentiable ℂ fun z => deriv oddTheta z - 2 * π * Complex.I * oddTheta z := by
    have := differentiable_oddTheta
    have := differentiable_deriv
    fun_prop
  have h2 : deriv (fun z => deriv oddTheta z - 2 * π * Complex.I * oddTheta z) z =
      deriv (deriv oddTheta) z - 2 * π * Complex.I * deriv oddTheta z :=
    ((differentiable_deriv z).hasDerivAt.sub
      ((differentiable_oddTheta z).hasDerivAt.const_mul _)).deriv
  rw [deriv_add_I deriv_oddTheta_add_I h1, h2]
  linear_combination -4 * π ^ 2 * factor z * oddTheta z * Complex.I_sq

/-- The function vanishes at the periods. -/
theorem oddTheta_eq_zero_of_mem {l : ℂ} (hl : l ∈ periods.lattice) : oddTheta l = 0 := by
  have h1 : Function.Periodic (fun z => oddTheta z = 0) 1 := fun z => by
    simp only [oddTheta_add_one, neg_eq_zero]
  have h2 : Function.Periodic (fun z => oddTheta z = 0) Complex.I := fun z => by
    simp only [oddTheta_add_I, neg_eq_zero, mul_eq_zero, factor, Complex.exp_ne_zero, false_or]
  obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have h3 := ((h1.int_mul a).add_period (h2.int_mul b)) 0
  simp only [zero_add, mul_one] at h3
  simpa [periods] using h3.mpr oddTheta_zero

open Classical in
/-- The function `ϑ² ℘`, with its limits at the periods. -/
def squareMulP (z : ℂ) : ℂ :=
  if z ∈ periods.lattice then deriv oddTheta z ^ 2 else oddTheta z ^ 2 * periods.weierstrassP z

/-- It is entire. -/
theorem differentiable_squareMulP : Differentiable ℂ squareMulP := by
  intro l
  by_cases hl : l ∈ periods.lattice
  · have h1 : squareMulP =ᶠ[𝓝 l] fun z => dslope oddTheta l z ^ 2 *
        ((z - l) ^ 2 * periods.weierstrassPExcept l z + 1 - (z - l) ^ 2 / l ^ 2) := by
      filter_upwards [periods.compl_lattice_sdiff_singleton_mem_nhds l] with z hz
      rw [← periods.ite_eq_one_sub_sq_mul_weierstrassP l hl]
      obtain rfl | hzl := eq_or_ne z l
      · rw [squareMulP, if_pos hl, if_pos rfl, dslope_same, mul_one]
      · have h2 := sub_smul_dslope oddTheta l z
        rw [oddTheta_eq_zero_of_mem hl, sub_zero, smul_eq_mul] at h2
        have h3 : z ∉ periods.lattice := fun h => hz ⟨h, hzl⟩
        rw [squareMulP, if_neg h3, if_neg hzl, ← h2]
        ring
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h2 : DifferentiableAt ℂ (dslope oddTheta l) l :=
      ((Complex.differentiableOn_dslope univ_mem).2
        differentiable_oddTheta.differentiableOn).differentiableAt univ_mem
    have h3 := (periods.analyticAt_weierstrassPExcept l).differentiableAt
    fun_prop
  · have h1 : squareMulP =ᶠ[𝓝 l] fun z => oddTheta z ^ 2 * periods.weierstrassP z := by
      filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds hl] with z hz
      exact if_neg hz
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h2 := (periods.analyticOnNhd_weierstrassP l hl).differentiableAt
    have h3 := differentiable_oddTheta l
    fun_prop

/-- The function `ϑ² (℘ + (log ϑ)'')`. -/
def difference (z : ℂ) : ℂ :=
  squareMulP z + oddTheta z * deriv (deriv oddTheta) z - deriv oddTheta z ^ 2

/-- It vanishes at `0`. -/
theorem difference_zero : difference 0 = 0 := by
  have h0 : (0 : ℂ) ∈ periods.lattice := zero_mem _
  rw [difference, squareMulP, if_pos h0, oddTheta_zero]
  ring

/-- The function `ϑ² ℘` has the period `1`. -/
theorem squareMulP_add_one (z : ℂ) : squareMulP (z + 1) = squareMulP z := by
  have h1 : (1 : ℂ) ∈ periods.lattice := periods.ω₁_mem_lattice
  have h2 := periods.weierstrassP_add_coe z ⟨1, h1⟩
  have h3 := periods.lattice.add_mem_iff_left h1 (x := z)
  by_cases hz : z ∈ periods.lattice
  · rw [squareMulP, squareMulP, if_pos hz, if_pos (h3.2 hz), deriv_add_one oddTheta_add_one, neg_sq]
  · rw [squareMulP, squareMulP, if_neg hz, if_neg (h3.not.2 hz), h2, oddTheta_add_one, neg_sq]

/-- The shift by `i` for the function `ϑ² ℘`. -/
theorem squareMulP_add_I (z : ℂ) : squareMulP (z + Complex.I) = factor z ^ 2 * squareMulP z := by
  have h1 : Complex.I ∈ periods.lattice := periods.ω₂_mem_lattice
  have h2 := periods.weierstrassP_add_coe z ⟨Complex.I, h1⟩
  have h3 := periods.lattice.add_mem_iff_left h1 (x := z)
  by_cases hz : z ∈ periods.lattice
  · rw [squareMulP, squareMulP, if_pos hz, if_pos (h3.2 hz), deriv_oddTheta_add_I,
      oddTheta_eq_zero_of_mem hz]
    ring
  · rw [squareMulP, squareMulP, if_neg hz, if_neg (h3.not.2 hz), h2, oddTheta_add_I]
    ring

/-- The square of the factor. -/
theorem factor_sq (z : ℂ) :
    factor z ^ 2 = Complex.exp (-2 * π * Complex.I * (Complex.I + 2 * z)) := by
  rw [factor, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The function `ϑ² (℘ + (log ϑ)'')` has order two. -/
theorem isOrderTwo_difference : IsOrderTwo difference where
  differentiable := by
    have := differentiable_squareMulP
    have := differentiable_oddTheta
    have := differentiable_deriv
    have := differentiable_deriv_deriv
    unfold difference
    fun_prop
  add_one z := by
    rw [difference, squareMulP_add_one, oddTheta_add_one, deriv_add_one oddTheta_add_one,
      deriv_add_one (deriv_add_one oddTheta_add_one), difference]
    ring
  add_I z := by
    rw [difference, squareMulP_add_I, oddTheta_add_I, deriv_oddTheta_add_I,
      deriv_deriv_oddTheta_add_I, ← factor_sq, difference]
    linear_combination -4 * π ^ 2 * factor z ^ 2 * oddTheta z ^ 2 * Complex.I_sq

/-- The function `ϑ²` has order two. -/
theorem isOrderTwo_oddTheta_sq : IsOrderTwo fun z => oddTheta z ^ 2 where
  differentiable := differentiable_oddTheta.pow 2
  add_one z := by rw [oddTheta_add_one, neg_sq]
  add_I z := by
    rw [oddTheta_add_I, ← factor_sq]
    ring

/-- The square of the even theta function has order two. -/
theorem isOrderTwo_jacobiTheta₂_sq : IsOrderTwo fun z => jacobiTheta₂ z Complex.I ^ 2 where
  differentiable := Differentiable.pow (fun z => differentiableAt_jacobiTheta₂_fst z (by simp)) 2
  add_one z := by rw [jacobiTheta₂_add_left]
  add_I z := by
    rw [jacobiTheta₂_add_left', ← factor_sq, factor]
    ring

/-- The derivative of a function with a factor from a turn of the plane by a right angle. -/
theorem deriv_I_mul {f g : ℂ → ℂ} {k : ℂ}
    (h : ∀ z, f (Complex.I * z) = k * Complex.exp (π * z ^ 2) * g z) (hg : Differentiable ℂ g)
    (z : ℂ) : deriv f (Complex.I * z) =
      -Complex.I * k * Complex.exp (π * z ^ 2) * (2 * π * z * g z + deriv g z) := by
  have h1 : HasDerivAt (fun z => Complex.exp (π * z ^ 2))
      (Complex.exp (π * z ^ 2) * (π * (2 * z))) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (π : ℂ)).cexp
  have h2 := deriv_comp_mul_left Complex.I f z
  rw [funext h, ((h1.const_mul k).fun_mul (hg z).hasDerivAt).deriv, smul_eq_mul] at h2
  refine mul_left_cancel₀ Complex.I_ne_zero (h2.symm.trans ?_)
  linear_combination k * Complex.exp (π * z ^ 2) * (2 * π * z * g z + deriv g z) * Complex.I_sq

/-- The function `ϑ² (℘ + (log ϑ)'')` after a turn of the plane by a right angle. -/
theorem difference_I_mul {z : ℂ} (hz : z ∉ periods.lattice)
    (hz' : Complex.I * z ∉ periods.lattice) : difference (Complex.I * z) =
      Complex.exp (π * z ^ 2) ^ 2 * (difference z + 2 * π * oddTheta z ^ 2) := by
  have h1 := deriv_I_mul oddTheta_I_mul differentiable_oddTheta
  have h2 : Differentiable ℂ fun z => 2 * π * z * oddTheta z + deriv oddTheta z := by
    have := differentiable_oddTheta
    have := differentiable_deriv
    fun_prop
  have h3 : deriv (fun z => 2 * π * z * oddTheta z + deriv oddTheta z) z =
      2 * π * oddTheta z + 2 * π * z * deriv oddTheta z + deriv (deriv oddTheta) z := by
    have h4 : HasDerivAt (fun z : ℂ => 2 * π * z) (2 * π) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * π : ℂ)
    exact ((h4.fun_mul (differentiable_oddTheta z).hasDerivAt).fun_add
      (differentiable_deriv z).hasDerivAt).deriv
  have h4 := deriv_I_mul h1 h2 z
  rw [difference, difference, squareMulP, squareMulP, if_neg hz, if_neg hz', h4, h3, h1,
    oddTheta_I_mul, SquareTorus.weierstrassP_I_mul]
  linear_combination
    -Complex.exp (π * z ^ 2) ^ 2 * oddTheta z ^ 2 * periods.weierstrassP z * Complex.I_sq +
      Complex.exp (π * z ^ 2) ^ 2 * (oddTheta z * deriv (deriv oddTheta) z +
        2 * π * oddTheta z ^ 2 - deriv oddTheta z ^ 2) * Complex.I_pow_four

/-- The theta function is not zero at `(1 + i) / 2`, up to the sign. -/
theorem oddTheta_half_ne_zero : oddTheta (-((1 + Complex.I) / 2)) ≠ 0 := by
  rw [oddTheta, neg_add_cancel]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    TopologicalRecursion.SquareLatticeTheta.jacobiTheta₂_zero_ne_zero

/-- **The logarithm of the odd theta function** has the second derivative `-℘ - π`. -/
theorem difference_eq (z : ℂ) : difference z = -π * oddTheta z ^ 2 := by
  have h0 := oddTheta_half_ne_zero
  obtain ⟨c, hc⟩ := isOrderTwo_difference.eq_const_mul isOrderTwo_oddTheta_sq
    isOrderTwo_jacobiTheta₂_sq difference_zero (by simp [oddTheta_zero])
    (fun h => h0 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h _)))
    (pow_ne_zero 2 TopologicalRecursion.SquareLatticeTheta.jacobiTheta₂_zero_ne_zero)
  have h1 : ∀ {w}, oddTheta w ≠ 0 → w ∉ periods.lattice := fun h h' =>
    h (oddTheta_eq_zero_of_mem h')
  have h2 := oddTheta_I_mul (-((1 + Complex.I) / 2))
  have h3 := difference_I_mul (h1 h0) (h1 (h2 ▸ mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.exp_ne_zero _)) h0))
  rw [hc, hc, h2] at h3
  have h4 : c = -π := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero
      (π * (-((1 + Complex.I) / 2)) ^ 2))) (pow_ne_zero 2 h0)) ?_
    linear_combination -h3 / 2 + c / 2 * Complex.exp (π * (-((1 + Complex.I) / 2)) ^ 2) ^ 2 *
      oddTheta (-((1 + Complex.I) / 2)) ^ 2 * Complex.I_sq
  rw [hc, h4]

/-- The function `℘ - 1 / z² + π`. -/
def regularPart (z : ℂ) : ℂ := periods.weierstrassPExcept 0 z + π

/-- The only period in the unit ball is `0`. -/
theorem notMem_lattice {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) : z ∉ periods.lattice := by
  intro h
  obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 h
  rw [mem_ball_zero_iff] at hz
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [periods] at h1 h2
  have h3 : |a| < 1 := by
    have := (Complex.abs_re_le_norm z).trans_lt hz
    rw [← h1] at this
    exact_mod_cast this
  have h4 : |b| < 1 := by
    have := (Complex.abs_im_le_norm z).trans_lt hz
    rw [← h2] at this
    exact_mod_cast this
  rw [Int.abs_lt_one_iff] at h3 h4
  refine h0 (Complex.ext ?_ ?_)
  · rw [← h1, h3]
    simp
  · rw [← h2, h4]
    simp

/-- It is differentiable on the unit ball. -/
theorem differentiableOn_regularPart : DifferentiableOn ℂ regularPart (ball 0 1) := fun z hz =>
  ((periods.analyticOnNhd_weierstrassPExcept 0 z fun h =>
    notMem_lattice hz h.2 h.1).differentiableAt.add_const _).differentiableWithinAt

/-- Primitives of the regular part. -/
theorem exists_primitive : ∃ J J' : ℂ → ℂ, J 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt J (J' z) z) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt J' (regularPart z) z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, J (-z) = J z := by
  obtain ⟨J', h0, h1⟩ := differentiableOn_regularPart.isExactOn_ball.with_val_at 0 0
  have h2 : DifferentiableOn ℂ J' (ball 0 1) := fun z hz =>
    (h1 z hz).differentiableAt.differentiableWithinAt
  obtain ⟨J, h3, h4⟩ := h2.isExactOn_ball.with_val_at 0 0
  refine ⟨J, J', h3, h4, h1, ?_⟩
  have hneg : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → -z ∈ ball (0 : ℂ) 1 := fun hz => by
    rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  have h5 : ∀ z ∈ ball (0 : ℂ) 1, J' (-z) + J' z = 0 := fun z hz => by
    have h6 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => J' (-z) + J' z) 0 z := fun z hz => by
      have h7 := ((h1 (-z) (hneg hz)).comp z (hasDerivAt_neg z)).add (h1 z hz)
      refine h7.congr_deriv ?_
      rw [regularPart, regularPart, periods.weierstrassPExcept_neg, neg_zero]
      ring
    have h7 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun z hz => (h6 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h6 z hz).deriv)
      hz (mem_ball_self one_pos)
    simpa [h0] using h7
  intro z hz
  have h6 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => J (-z) - J z) 0 z := fun z hz => by
    have h7 := ((h4 (-z) (hneg hz)).comp z (hasDerivAt_neg z)).sub (h4 z hz)
    exact h7.congr_deriv (by linear_combination -h5 z hz)
  have h7 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun z hz => (h6 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h6 z hz).deriv)
    hz (mem_ball_self one_pos)
  simpa [h3, sub_eq_zero] using h7

/-- **The odd theta function near its zero**, through a primitive of its logarithmic derivative. -/
theorem exists_eq_mul_exp : deriv oddTheta 0 ≠ 0 ∧ ∃ J J' : ℂ → ℂ, J 0 = 0 ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt J (J' z) z) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt J' (regularPart z) z) ∧ (∀ z ∈ ball (0 : ℂ) 1, J (-z) = J z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, oddTheta z = deriv oddTheta 0 * z * Complex.exp (-J z) := by
  obtain ⟨J, J', hJ0, hJ, hJ', hJn⟩ := exists_primitive
  -- a point where the function does not vanish, with a neighbourhood
  set w : ℂ := -((1 + Complex.I) / 2) with hw
  have hw1 : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw, norm_neg, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    norm_num
  have hw0 : w ≠ 0 := fun h => oddTheta_half_ne_zero (h ▸ oddTheta_zero)
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.1 ((isOpen_ball.inter
    (differentiable_oddTheta.continuous.isOpen_preimage _ isOpen_ne)).inter isOpen_ne) w
    (show w ∈ ball (0 : ℂ) 1 ∩ oddTheta ⁻¹' {y | y ≠ 0} ∩ {y | y ≠ 0} from
      ⟨⟨hw1, oddTheta_half_ne_zero⟩, hw0⟩)
  -- the logarithmic derivatives differ by a constant
  have h1 : ∀ z ∈ ball w ε,
      HasDerivAt (fun z => deriv oddTheta z / oddTheta z - 1 / z + J' z) 0 z := fun z hz => by
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hU hz
    have h2 := ((((differentiable_deriv z).hasDerivAt.div (differentiable_oddTheta z).hasDerivAt
      hz2).sub ((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id z) hz3)).add (hJ' z hz1))
    refine h2.congr_deriv ?_
    have h3 := difference_eq z
    have h4 := periods.weierstrassPExcept_add 0 z
    rw [difference, squareMulP, if_neg (notMem_lattice hz1 hz3)] at h3
    simp only [Submodule.coe_zero, sub_zero] at h4
    rw [← h4] at h3
    replace hz2 : oddTheta z ≠ 0 := hz2
    replace hz3 : z ≠ 0 := hz3
    have h5 : (deriv (deriv oddTheta) z * oddTheta z - deriv oddTheta z * deriv oddTheta z) /
        oddTheta z ^ 2 = -(periods.weierstrassPExcept 0 z + 1 / z ^ 2 + π) := by
      rw [div_eq_iff (pow_ne_zero 2 hz2)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h3
      linear_combination h3
    rw [h5, regularPart]
    simp
    ring
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball w ε).isPreconnected
    (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h1 z hz).deriv)
  have hg : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => z * Complex.exp (c * z - J z))
      (1 * Complex.exp (c * z - J z) + z * (Complex.exp (c * z - J z) * (c * 1 - J' z))) z :=
    fun z hz => (hasDerivAt_id z).fun_mul (((hasDerivAt_id z).const_mul c).fun_sub (hJ z hz)).cexp
  have hg' : DifferentiableOn ℂ (fun z => z * Complex.exp (c * z - J z)) (ball 0 1) := fun z hz =>
    (hg z hz).differentiableAt.differentiableWithinAt
  obtain ⟨C, hC, h2⟩ := (logDeriv_eqOn_iff differentiable_oddTheta.differentiableOn
    (hg'.mono fun z hz => (hU hz).1.1) isOpen_ball (convex_ball w ε).isPreconnected
    (fun z hz => mul_ne_zero (hU hz).2 (Complex.exp_ne_zero _)) fun z hz => (hU hz).1.2).1
    fun z hz => by
      have h2 := hc z hz
      have h3 : z ≠ 0 := (hU hz).2
      have h4 := Complex.exp_ne_zero (c * z - J z)
      rw [logDeriv_apply, logDeriv_apply, (hg z (hU hz).1.1).deriv, ← h2]
      field_simp
      ring
  have h3 : EqOn oddTheta (C • fun z => z * Complex.exp (c * z - J z)) (ball 0 1) :=
    (differentiable_oddTheta.differentiableOn.analyticOnNhd
      isOpen_ball).eqOn_of_preconnected_of_eventuallyEq ((hg'.analyticOnNhd isOpen_ball).const_smul)
        (convex_ball 0 1).isPreconnected hw1 (h2.eventuallyEq_of_mem (ball_mem_nhds w hε))
  have h0 := mem_ball_self (x := (0 : ℂ)) one_pos
  -- the function is odd
  have h4 : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (2 * c * z) = 1 := fun z hz => by
    obtain rfl | hz0 := eq_or_ne z 0
    · simp
    have h5 := oddTheta_neg z
    have hz' : -z ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    rw [h3 hz, h3 hz'] at h5
    simp only [Pi.smul_apply, smul_eq_mul, hJn z hz] at h5
    have h6 : Complex.exp (c * -z - J z) = Complex.exp (c * z - J z) :=
      mul_left_cancel₀ (mul_ne_zero hC hz0) (by linear_combination -h5)
    rw [show 2 * c * z = c * z - J z - (c * -z - J z) by ring, Complex.exp_sub, h6,
      div_self (Complex.exp_ne_zero _)]
  have h5 : c = 0 := by
    have h6 : HasDerivAt (fun z => Complex.exp (2 * c * z)) (2 * c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * c)).cexp
    have h7 := h6.unique ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) h4))
    simpa using h7
  subst h5
  have h6 : deriv oddTheta 0 = C := by
    rw [(h3.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).deriv_eq]
    refine ((hg 0 h0).const_smul C).deriv.trans ?_
    simp [hJ0]
  refine ⟨h6 ▸ hC, J, J', hJ0, hJ, hJ', hJn, fun z hz => ?_⟩
  rw [h3 hz, h6]
  simp [mul_assoc]

/-- It is a multiple of the theta function with the characteristic `(1/2, 1/2)`. -/
theorem thetaWithCharacteristic_eq (z : ℂ) :
    thetaWithCharacteristic !![Complex.I] ![1 / 2] ![1 / 2] ![z] =
      Complex.exp (π * Complex.I * (Complex.I / 4 + 1 / 2)) * oddTheta z := by
  rw [thetaWithCharacteristic, oddTheta, jacobiTheta₂, ← mul_assoc, ← Complex.exp_add,
    ← tsum_mul_left, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  simp [thetaTerm, dotProduct, Matrix.mulVec]
  ring_nf

/-- The odd theta function with the derivative `1` at `0`. -/
def normalised (z : ℂ) : ℂ := oddTheta z / deriv oddTheta 0

/-- It is the same quotient for the theta function with the characteristic `(1/2, 1/2)`. -/
theorem normalised_eq (z : ℂ) :
    normalised z = thetaWithCharacteristic !![Complex.I] ![1 / 2] ![1 / 2] ![z] /
      deriv (fun w => thetaWithCharacteristic !![Complex.I] ![1 / 2] ![1 / 2] ![w]) 0 := by
  simp only [normalised, thetaWithCharacteristic_eq, deriv_const_mul_field]
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- **The normalised function near `0`**, through a second primitive of `℘ - 1 / z² + π`. -/
theorem exists_normalised_eq : ∃ J J' : ℂ → ℂ, J 0 = 0 ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt J (J' z) z) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt J' (regularPart z) z) ∧ (∀ z ∈ ball (0 : ℂ) 1, J (-z) = J z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, normalised z = z * Complex.exp (-J z) := by
  obtain ⟨h0, J, J', h1, h2, h3, h4, h5⟩ := exists_eq_mul_exp
  exact ⟨J, J', h1, h2, h3, h4, fun z hz => by
    rw [normalised, h5 z hz, mul_assoc, mul_div_cancel_left₀ _ h0]⟩

end FurtherNotions.OddTheta

end
