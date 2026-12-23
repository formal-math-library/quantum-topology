/-
The length and twist of a simple closed curve on the once-punctured torus, in lambda lengths.
-/
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Closed forms on the once-punctured torus

With lambda lengths `a`, `b`, `c` of three disjoint arcs, the curve parallel to the first has
`cosh (ℓ / 2) = (a² + b² + c²) / (2 b c)` and its twist has
`sinh (τ / 2) = (c² - a² - b²) / (2 a c)`.  Their derivatives at `a = b = c = 1` are computed.

## Main definitions and statements

* `FurtherTheory.torusLength`, `FurtherTheory.torusTwist`: the closed forms.
* `FurtherTheory.torus_eq_iff`: they take every pair of values, and determine the lambda lengths up
  to a common factor.
* `FurtherTheory.exists_fderiv_torus`: the derivatives, with wedge `-4` on the first two unit
  vectors.
-/

noncomputable section

namespace FurtherTheory

/-- The length of the curve parallel to the arc `0`. -/
def torusLength (y : Fin 3 → ℝ) : ℝ :=
  2 * Real.arcosh ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / (2 * (y 1 * y 2)))

/-- The twist along the curve parallel to the arc `0`, through the curve parallel to the arc
`1`. -/
def torusTwist (y : Fin 3 → ℝ) : ℝ :=
  2 * Real.arsinh ((y 2 ^ 2 - y 0 ^ 2 - y 1 ^ 2) / (2 * (y 0 * y 2)))

/-- The closed forms do not see a common factor. -/
theorem torus_smul {r : ℝ} (hr : r ≠ 0) (y : Fin 3 → ℝ) :
    torusLength (r • y) = torusLength y ∧ torusTwist (r • y) = torusTwist y := by
  simp only [torusLength, torusTwist, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, ← mul_sub]
  constructor
  · rw [show 2 * (r * y 1 * (r * y 2)) = r ^ 2 * (2 * (y 1 * y 2)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  · rw [show 2 * (r * y 0 * (r * y 2)) = r ^ 2 * (2 * (y 0 * y 2)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

/-- The two closed forms take every pair of values, and up to a common factor they determine the
lambda lengths. -/
theorem torus_eq_iff {y : Fin 3 → ℝ} (hy : ∀ e, 0 < y e) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    torusLength y = 2 * a ∧ torusTwist y = 2 * b ↔
      y = (y 0 / Real.sinh a) • ![Real.sinh a, Real.cosh b, Real.cosh (a + b)] := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hs : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have ea := Real.cosh_sq a
  have eb := Real.cosh_sq b
  have hu : 1 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / (2 * (y 1 * y 2)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y 1 - y 2), sq_nonneg (y 0)]
  have hl : torusLength y = 2 * a ↔
      y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = Real.cosh a * (2 * (y 1 * y 2)) := by
    rw [torusLength, mul_right_inj' two_ne_zero, ← div_eq_iff (by positivity)]
    exact ⟨fun h => by rw [← h, Real.cosh_arcosh hu], fun h => by rw [h, Real.arcosh_cosh ha.le]⟩
  have ht : torusTwist y = 2 * b ↔
      y 2 ^ 2 - y 0 ^ 2 - y 1 ^ 2 = Real.sinh b * (2 * (y 0 * y 2)) := by
    rw [torusTwist, mul_right_inj' two_ne_zero, ← div_eq_iff (by positivity)]
    exact ⟨fun h => by rw [← h, Real.sinh_arsinh], fun h => by rw [h, Real.arsinh_sinh]⟩
  rw [hl, ht]
  constructor
  · rintro ⟨e1, e2⟩
    have e3 : y 2 = y 1 * Real.cosh a + y 0 * Real.sinh b :=
      mul_left_cancel₀ h2.ne' (by linarith)
    have e4 : y 1 * Real.sinh a = y 0 * Real.cosh b := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
      rw [e3] at e1
      linear_combination -e1 - y 1 ^ 2 * ea - y 0 ^ 2 * eb
    have e5 : y 1 = y 0 / Real.sinh a * Real.cosh b := by
      rw [div_mul_eq_mul_div, ← e4, mul_div_cancel_right₀ _ hs.ne']
    funext e
    fin_cases e
    · exact (div_mul_cancel₀ _ hs.ne').symm
    · exact e5
    · show y 2 = y 0 / Real.sinh a * Real.cosh (a + b)
      rw [e3, Real.cosh_add, e5]
      field_simp
  · intro h
    have e1 : y 1 = y 0 / Real.sinh a * Real.cosh b := congrFun h 1
    have e2 : y 2 = y 0 / Real.sinh a * Real.cosh (a + b) := congrFun h 2
    rw [Real.cosh_add] at e2
    rw [e1, e2]
    constructor
    · field_simp
      linear_combination -Real.cosh b ^ 2 * ea - Real.sinh a ^ 2 * eb
    · field_simp
      linear_combination Real.cosh b ^ 2 * ea + Real.sinh a ^ 2 * eb

/-- At equal lambda lengths the two closed forms are differentiable, and the wedge of their
derivatives is `-4` on the first two unit vectors. -/
theorem exists_fderiv_torus :
    ∃ L M : (Fin 3 → ℝ) →L[ℝ] ℝ, HasFDerivAt torusLength L (fun _ => 1) ∧
      HasFDerivAt torusTwist M (fun _ => 1) ∧
      L (Pi.single 0 1) * M (Pi.single 1 1) - L (Pi.single 1 1) * M (Pi.single 0 1) = -4 := by
  set o : Fin 3 → ℝ := fun _ => 1
  set P : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hP : ∀ i, HasFDerivAt (fun y : Fin 3 → ℝ => y i) (P i) o := fun i =>
    hasFDerivAt_apply i o
  have hsum := (((hP 0).pow 2).fun_add ((hP 1).pow 2)).fun_add ((hP 2).pow 2)
  have hdif := (((hP 2).pow 2).fun_sub ((hP 0).pow 2)).fun_sub ((hP 1).pow 2)
  have hden : ∀ i j, HasFDerivAt (fun y : Fin 3 → ℝ => (2 * (y i * y j))⁻¹) _ o := fun i j =>
    (hasFDerivAt_inv (by norm_num [o] : (2 : ℝ) * (o i * o j) ≠ 0)).comp o
      (((hP i).mul (hP j)).const_mul 2)
  have hx : (1 : ℝ) < (o 0 ^ 2 + o 1 ^ 2 + o 2 ^ 2) * (2 * (o 1 * o 2))⁻¹ := by norm_num [o]
  have hl := ((Real.hasStrictDerivAt_arcosh (Set.mem_Ioi.2 hx)).hasDerivAt.comp_hasFDerivAt o
    (hsum.fun_mul (hden 1 2))).const_mul 2
  have ht := ((hdif.fun_mul (hden 0 2)).arsinh).const_mul 2
  refine ⟨_, _, hl, ht, ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  norm_num [o, P, Pi.single_apply, h4, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  field_simp
  linarith [h5]

end FurtherTheory

end
