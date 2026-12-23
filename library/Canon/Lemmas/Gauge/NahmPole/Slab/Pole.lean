/-
A solution of the Kapustin–Witten equations with poles at both ends of an interval.
-/
import Canon.Lemmas.Gauge.NahmPole.Slab.Angle
import Canon.Lemmas.StatementNotions.NahmPole.PolyhomogeneityCounterexample

/-!
# A turned pole on an interval

With `r = sin (π s)` the functions `β = π cos (π s) / r`, `α = π / r` solve Nahm's equations
`α' = -α β`, `β' = -α²` and have poles at both ends of `(0, 1)`.  Together with an `su(2)` triple,
turned about its first member by the rough angle `θ`, they give a solution of the Kapustin–Witten
equations, with a solution `r (T₁ dx¹ - T₂ dx²)` of the linearised ones.

## Main definitions

* `KapustinWitten.NahmSlab.turn t s`: the triple turned by the angle `θ (s)`.
* `KapustinWitten.NahmSlab.connection`, `KapustinWitten.NahmSlab.pole`,
  `KapustinWitten.NahmSlab.kernel`: the fields and the solution of the linearised equations.

## Main results

* `KapustinWitten.NahmSlab.jetEquations_pole`: the equations of the fields.
-/

open Set Real KapustinWitten.StatementNotions
open scoped ContDiff

noncomputable section

namespace KapustinWitten.NahmSlab

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The triple turned about its first member. -/
def turn (t : Fin 3 → 𝔸) (s : ℝ) : Fin 3 → 𝔸 :=
  ![t 0, cos (angle s) • t 1 + sin (angle s) • t 2, -sin (angle s) • t 1 + cos (angle s) • t 2]

/-- Turning keeps the relations of the triple. -/
theorem turn_relations {t : Fin 3 → 𝔸} (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (s : ℝ) :
    turn t s 0 * turn t s 1 - turn t s 1 * turn t s 0 = turn t s 2 ∧
      turn t s 1 * turn t s 2 - turn t s 2 * turn t s 1 = turn t s 0 ∧
      turn t s 2 * turn t s 0 - turn t s 0 * turn t s 2 = turn t s 1 := by
  have h10 : t 1 * t 0 = t 0 * t 1 - t 2 := by rw [← h01]; abel
  have h21 : t 2 * t 1 = t 1 * t 2 - t 0 := by rw [← h12]; abel
  have h02 : t 0 * t 2 = t 2 * t 0 - t 1 := by rw [← h20]; abel
  simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, h10, h21, h02]
  refine ⟨by module, ?_, by module⟩
  match_scalars <;> linarith [sin_sq_add_cos_sq (angle s)]

/-- The derivatives of the turned members. -/
theorem hasDerivAt_turn (t : Fin 3 → 𝔸) (s : ℝ) :
    HasDerivAt (fun s => turn t s 1) (angleRate s • turn t s 2) s ∧
      HasDerivAt (fun s => turn t s 2) (-(angleRate s • turn t s 1)) s := by
  have hc := (hasDerivAt_angle s).cos
  have hs := (hasDerivAt_angle s).sin
  constructor
  · refine ((hc.smul_const (t 1)).add (hs.smul_const (t 2))).congr_deriv ?_
    simp only [turn, Matrix.cons_val]
    module
  · refine ((hs.neg.smul_const (t 1)).add (hc.smul_const (t 2))).congr_deriv ?_
    simp only [turn, Matrix.cons_val]
    module

/-- The equations and their linearisation at one point, in terms of the values of the functions and
of their derivatives. -/
theorem turned_equations {T : Fin 3 → 𝔸} (h01 : T 0 * T 1 - T 1 * T 0 = T 2)
    (h12 : T 1 * T 2 - T 2 * T 1 = T 0) (h20 : T 2 * T 0 - T 0 * T 2 = T 1) (a a' α β δ : ℝ) :
    jetEquations (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
        (![0, 0, 0, -a • T 0], Pi.single 3 ![0, 0, 0, a' • T 0])
        (![β • T 0, α • T 1, α • T 2, 0],
          Pi.single 3 ![-(α * α) • T 0, -(α * β) • T 1 + (α * a) • T 2,
            -(α * β) • T 2 - (α * a) • T 1, 0]) = 0 ∧
      jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 ![0, 0, 0, -a • T 0]
        ![β • T 0, α • T 1, α • T 2, 0]
        ((0, 0), (![0, δ • T 1, -(δ • T 2), 0],
          Pi.single 3 ![0, (δ * β) • T 1 + (δ * a) • T 2, -((δ * β) • T 2 - (δ * a) • T 1), 0])) =
        0 := by
  have h10 : T 1 * T 0 = T 0 * T 1 - T 2 := by rw [← h01]; abel
  have h21 : T 2 * T 1 = T 1 * T 2 - T 0 := by rw [← h12]; abel
  have h02 : T 0 * T 2 = T 2 * T 0 - T 1 := by rw [← h20]; abel
  constructor
  · refine Prod.ext ?_ ?_
    · refine add_starTwo_eq_zero (fun μ ν => ?_) (fun μ ν => ?_) ?_
      · abel
      · abel
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [smul_sub, smul_smul, h10, h21, h02, mul_comm]
        abel
    · simp [jetEquations, divergence, Fin.sum_univ_four, Matrix.one_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine add_starTwo_eq_zero (fun μ ν => ?_) (fun μ ν => ?_) ?_
      · abel
      · abel
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [smul_sub, smul_smul, h10, h21, h02, mul_comm]
        abel
    · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply]
    · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, smul_smul, mul_comm]

/-- The connection, a function of the height. -/
def connection (t : Fin 3 → 𝔸) (s : ℝ) : Fin 4 → 𝔸 := ![0, 0, 0, -angleRate s • t 0]

/-- The one-form, with poles at both ends. -/
def pole (t : Fin 3 → 𝔸) (s : ℝ) : Fin 4 → 𝔸 :=
  ![(π * cos (π * s) / sin (π * s)) • t 0, (π / sin (π * s)) • turn t s 1,
    (π / sin (π * s)) • turn t s 2, 0]

/-- The solution of the linearised equations, a component `ϕ`. -/
def kernel (t : Fin 3 → 𝔸) (s : ℝ) : Fin 4 → 𝔸 :=
  ![0, sin (π * s) • turn t s 1, -(sin (π * s) • turn t s 2), 0]

/-- The derivatives of the fields. -/
theorem hasDerivAt_fields (t : Fin 3 → 𝔸) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∀ ν, HasDerivAt (fun s => connection t s ν) (![0, 0, 0, -deriv angleRate s • t 0] ν) s) ∧
      (∀ ν, HasDerivAt (fun s => pole t s ν) (![-(π / sin (π * s) * (π / sin (π * s))) • t 0,
        -(π / sin (π * s) * (π * cos (π * s) / sin (π * s))) • turn t s 1 +
          (π / sin (π * s) * angleRate s) • turn t s 2,
        -(π / sin (π * s) * (π * cos (π * s) / sin (π * s))) • turn t s 2 -
          (π / sin (π * s) * angleRate s) • turn t s 1, 0] ν) s) ∧
      ∀ ν, HasDerivAt (fun s => kernel t s ν) (![0,
        (sin (π * s) * (π * cos (π * s) / sin (π * s))) • turn t s 1 +
          (sin (π * s) * angleRate s) • turn t s 2,
        -((sin (π * s) * (π * cos (π * s) / sin (π * s))) • turn t s 2 -
          (sin (π * s) * angleRate s) • turn t s 1), 0] ν) s := by
  have hr := (sin_pos hs).ne'
  have dr : HasDerivAt (fun s => sin (π * s)) (cos (π * s) * π) s := by
    simpa using ((hasDerivAt_id s).const_mul π).sin
  have dc : HasDerivAt (fun s => π * cos (π * s)) (π * (-sin (π * s) * π)) s := by
    simpa using ((hasDerivAt_id s).const_mul π).cos.const_mul π
  have da : HasDerivAt (fun s => π / sin (π * s))
      (-(π / sin (π * s) * (π * cos (π * s) / sin (π * s)))) s := by
    refine ((hasDerivAt_const s π).div dr hr).congr_deriv ?_
    field_simp
    ring
  have db : HasDerivAt (fun s => π * cos (π * s) / sin (π * s))
      (-(π / sin (π * s) * (π / sin (π * s)))) s := by
    refine (dc.div dr hr).congr_deriv ?_
    field_simp
    linear_combination (-1) * sin_sq_add_cos_sq (π * s)
  have dr' : HasDerivAt (fun s => sin (π * s)) (sin (π * s) * (π * cos (π * s) / sin (π * s))) s :=
    dr.congr_deriv (by field_simp)
  obtain ⟨d1, d2⟩ := hasDerivAt_turn t s
  refine ⟨fun ν => ?_, fun ν => ?_, fun ν => ?_⟩
  · have ha : HasDerivAt angleRate (deriv angleRate s) s :=
      ((contDiffOn_angleRate.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt
    fin_cases ν
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact ha.neg.smul_const _
  · fin_cases ν
    · exact db.smul_const (t 0)
    · exact (da.smul d1).congr_deriv (by simp; module)
    · exact (da.smul d2).congr_deriv (by simp; module)
    · exact hasDerivAt_const _ _
  · fin_cases ν
    · exact hasDerivAt_const _ _
    · exact (dr'.smul d1).congr_deriv (by simp; module)
    · exact (dr'.smul d2).neg.congr_deriv (by simp; module)
    · exact hasDerivAt_const _ _

/-- **The fields solve the equations.** -/
theorem jetEquations_pole {t : Fin 3 → 𝔸} (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) {z : Coord}
    (hz : z 3 ∈ Ioo (0 : ℝ) 1) :
    jetEquations (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (jet (fun v => connection t (v 3)) z)
        (jet (fun v => pole t (v 3)) z) = 0 ∧
      jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (connection t (z 3)) (pole t (z 3))
        ((0, 0), jet (fun v => kernel t (v 3)) z) = 0 := by
  obtain ⟨r01, r12, r20⟩ := turn_relations h01 h12 h20 (z 3)
  obtain ⟨e1, e2⟩ := turned_equations r01 r12 r20 (angleRate (z 3)) (-deriv angleRate (z 3))
    (π / sin (π * z 3)) (π * cos (π * z 3) / sin (π * z 3)) (sin (π * z 3))
  obtain ⟨dA, dΦ, dψ⟩ := hasDerivAt_fields t hz
  rw [jet_of_height dA, jet_of_height dΦ, jet_of_height dψ]
  exact ⟨e1, e2⟩

/-- Near the end `0` the functions differ from `1/y` by bounded ones. -/
theorem abs_sub_inv_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 4) :
    |π / sin (π * y) - y⁻¹| ≤ π ∧ |π * cos (π * y) / sin (π * y) - y⁻¹| ≤ π := by
  set x := π * y with hx
  have hx0 : 0 < x := mul_pos pi_pos h0
  have hx1 : x ≤ 1 := by nlinarith [pi_le_four, pi_pos]
  have hs := sin_gt_sub_cube hx0
  have hs' := sin_lt hx0
  have hc := one_sub_sq_div_two_le_cos (x := x)
  have hc' := cos_le_one x
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hr : 5 / 6 * x ≤ sin x := by nlinarith
  have hr0 : 0 < sin x := by linarith
  have hy : y⁻¹ = π / x := by rw [hx]; field_simp
  have key (u : ℝ) (hu : |x * u - sin x| ≤ 2 / 3 * x ^ 3) : |π * u / sin x - π / x| ≤ π := by
    rw [show π * u / sin x - π / x = π * ((x * u - sin x) / (x * sin x)) by field_simp, abs_mul,
      abs_of_pos pi_pos, abs_div, abs_of_pos (mul_pos hx0 hr0)]
    refine mul_le_of_le_one_right pi_pos.le ((div_le_one (mul_pos hx0 hr0)).2 (hu.trans ?_))
    nlinarith [mul_le_mul_of_nonneg_left hr hx0.le]
  rw [hy]
  refine ⟨?_, key _ ?_⟩
  · have := key 1 (by rw [abs_le]; constructor <;> nlinarith [pow_pos hx0 3])
    rwa [mul_one] at this
  · rw [abs_le]
    constructor <;> nlinarith [pow_pos hx0 3, mul_le_mul_of_nonneg_left hc hx0.le]

/-- Near the end `0` the fields have a pole. -/
theorem norm_pole_sub_le (t : Fin 3 → 𝔸) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 4) (ν : Fin 4) :
    ‖connection t y ν‖ ≤ 3 * π * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) ∧
      ‖pole t y ν - y⁻¹ • (![t 0, t 1, t 2, 0] : Fin 4 → 𝔸) ν‖ ≤
        3 * π * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) := by
  have n0 := norm_nonneg (t 0)
  have n1 := norm_nonneg (t 1)
  have n2 := norm_nonneg (t 2)
  have hπ := pi_pos
  obtain ⟨ha, hb⟩ := abs_sub_inv_le h0 h1
  have hθ : |angle y| ≤ π ^ 2 * y ^ 2 := by
    refine (abs_angle_le ⟨h0, by linarith⟩).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sin_pos ⟨h0, by linarith⟩).le (sin_lt (mul_pos hπ h0)).le 2
  have hc : |cos (angle y) - 1| ≤ |angle y| := by
    simpa using abs_cos_sub_cos_le (angle y) 0
  have hs : |sin (angle y)| ≤ |angle y| := abs_sin_le_abs
  have comb : ∀ (a b K : ℝ) (u v : 𝔸), |a| ≤ K → |b| ≤ K → ‖a • u + b • v‖ ≤ K * (‖u‖ + ‖v‖) :=
    fun a b K u v ha hb => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, mul_add, norm_eq_abs, norm_eq_abs]
      gcongr
  have hy : y⁻¹ * (π ^ 2 * y ^ 2) ≤ 2 * π := by
    rw [show y⁻¹ * (π ^ 2 * y ^ 2) = π * (π * y) by field_simp]
    nlinarith [pi_le_four]
  have small : ∀ (a b : ℝ) (u v : 𝔸), |a| ≤ |angle y| → |b| ≤ |angle y| →
      ‖y⁻¹ • (a • u + b • v)‖ ≤ 2 * π * (‖u‖ + ‖v‖) := fun a b u v ha hb => by
    rw [norm_smul, norm_of_nonneg (inv_nonneg.2 h0.le)]
    refine (mul_le_mul_of_nonneg_left (comb a b _ u v (ha.trans hθ) (hb.trans hθ))
      (inv_nonneg.2 h0.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hT : ‖turn t y 1‖ ≤ ‖t 1‖ + ‖t 2‖ ∧ ‖turn t y 2‖ ≤ ‖t 1‖ + ‖t 2‖ := by
    have h1 := comb _ _ 1 (t 1) (t 2) (abs_cos_le_one (angle y)) (abs_sin_le_one (angle y))
    have h2 := comb (-sin (angle y)) _ 1 (t 1) (t 2) (by rw [abs_neg]; exact abs_sin_le_one _)
      (abs_cos_le_one (angle y))
    rw [one_mul] at h1 h2
    exact ⟨h1, h2⟩
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
  · refine ⟨by simpa [connection] using by positivity, ?_⟩
    rw [show pole t y 0 - y⁻¹ • (![t 0, t 1, t 2, 0] : Fin 4 → 𝔸) 0 =
      (π * cos (π * y) / sin (π * y) - y⁻¹) • t 0 by simp [pole, sub_smul], norm_smul, norm_eq_abs]
    nlinarith
  · refine ⟨by simpa [connection] using by positivity, ?_⟩
    rw [show pole t y 1 - y⁻¹ • (![t 0, t 1, t 2, 0] : Fin 4 → 𝔸) 1 =
      (π / sin (π * y) - y⁻¹) • turn t y 1 +
        y⁻¹ • ((cos (angle y) - 1) • t 1 + sin (angle y) • t 2) by simp [pole, turn]; module]
    refine (norm_add_le _ _).trans ?_
    have := small _ _ (t 1) (t 2) hc hs
    rw [norm_smul, norm_eq_abs]
    nlinarith [mul_le_mul ha hT.1 (norm_nonneg _) hπ.le]
  · refine ⟨by simpa [connection] using by positivity, ?_⟩
    rw [show pole t y 2 - y⁻¹ • (![t 0, t 1, t 2, 0] : Fin 4 → 𝔸) 2 =
      (π / sin (π * y) - y⁻¹) • turn t y 2 +
        y⁻¹ • (-sin (angle y) • t 1 + (cos (angle y) - 1) • t 2) by simp [pole, turn]; module]
    refine (norm_add_le _ _).trans ?_
    have := small (-sin (angle y)) _ (t 1) (t 2) (by rwa [abs_neg]) hc
    rw [norm_smul, norm_eq_abs]
    nlinarith [mul_le_mul ha hT.2 (norm_nonneg _) hπ.le]
  · refine ⟨?_, by simpa [pole] using by positivity⟩
    simp only [connection, Matrix.cons_val, norm_smul, norm_neg, norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_right (abs_angleRate_le y) n0]

end KapustinWitten.NahmSlab

end
