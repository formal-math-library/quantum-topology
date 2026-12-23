/-
The periods of `v du` on a spectral curve on the square torus.
-/
import Canon.Lemmas.FurtherTheory.ThetaMean
import Canon.Lemmas.FurtherTheory.TorusRoot.Path
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The periods of `v du` on the square torus

There are branches of `v = log ℓ` along the cycles and paths that avoid the zeros and poles of `ℓ`.
The function `x` winds about `0` along the vertical cycle, so that another branch of `v` on it
gives another period.

## Main results

* `FurtherTheory.TorusRoot.integral_du_ne_zero`: the winding of `x` along the vertical cycle.
* `FurtherTheory.TorusRoot.exists_branches`: branches of `v` for which `v du` has periods.
* `FurtherTheory.TorusRoot.thetaArgument_eq`: the argument of the theta functions.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold Real

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open SquareTorus

attribute [local instance] riemannSurface

/-- Along a straight loop that avoids the zeros and poles of `ℓ` there is a branch of `log ℓ`. -/
theorem exists_isLogBranch {c v : ℂ} (h : ∀ t : ℝ, c + t * v - Complex.I / 4 ∉ periods.lattice ∧
    c + t * v - Complex.I / 4 + 1 / 2 ∉ periods.lattice) : ∃ w, IsLogBranch ℓ (loop c v) w := by
  have h1 : ∀ t : ℝ, ℓ (loop c v t) = (shiftedP (c + t * v - Complex.I / 4) / scale)⁻¹ := fun t =>
    (ℓ_proj _).trans (congrArg _ (x_proj (h t).1))
  have h0 : ∀ t : ℝ, shiftedP (c + t * v - Complex.I / 4) / scale ≠ 0 := fun t =>
    div_ne_zero (fun h0 => (h t).2 ((shiftedP_eq_zero_iff (h t).1).1 h0)) scale_ne_zero
  have h2 : Continuous (ℓ ∘ loop c v) := by
    rw [show ℓ ∘ loop c v = fun t : ℝ => (shiftedP (c + t * v - Complex.I / 4) / scale)⁻¹ from
      funext h1]
    exact ((continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := shiftedP)
      (f := fun t : ℝ => c + t * v - Complex.I / 4) (analyticAt_shiftedP (h t).1).continuousAt
        (by fun_prop)).div_const _).inv₀ h0
  have h3 : ∀ t, ℓ (loop c v t) ≠ 0 := fun t => by
    rw [h1]
    exact inv_ne_zero (h0 t)
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨_, h2⟩ (a₀ := 0) (Complex.exp_log (h3 0)) h3
  exact ⟨l, l.continuous.continuousOn, fun t _ => congrFun hl t⟩

/-- So there is along the path from the ramification point. -/
theorem exists_isLogBranch_path (p : ℝ) : ∃ v, IsLogBranch ℓ (path p) v := by
  have h : ∀ r : ℝ, Complex.I / 4 + r ∉ periods.lattice := fun r => notMem_lattice fun n h => by
    simp at h
    have h1 : ((4 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h2 : 4 * n = 1 := by exact_mod_cast h1
    omega
  refine exists_isLogBranch fun t => ⟨?_, ?_⟩
  · convert h (t * p) using 2
    push_cast
    ring
  · convert h (t * p + 1 / 2) using 2
    push_cast
    ring

/-- Points that are no periods, from their real parts. -/
theorem notMem_of_re {z : ℂ} (h : ∀ n : ℤ, z.re ≠ n) : z ∉ periods.lattice := fun hz => by
  obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hz
  exact h a (by simp [periods])

/-- The vertical line through `1 / 4` avoids the zeros and poles of `x`. -/
theorem vertical_notMem (t : ℝ) : (1 / 4 : ℝ) + t * Complex.I ∉ periods.lattice ∧
    (1 / 4 : ℝ) + t * Complex.I + 1 / 2 ∉ periods.lattice := by
  refine ⟨notMem_of_re fun n h => ?_, notMem_of_re fun n h => ?_⟩
  · simp at h
    have h1 : ((4 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h2 : 4 * n = 1 := by exact_mod_cast h1
    omega
  · simp at h
    have h1 : ((4 * n : ℤ) : ℝ) = 3 := by push_cast; linarith
    have h2 : 4 * n = 3 := by exact_mod_cast h1
    omega

/-- The logarithmic derivative of `x` on this line. -/
def speedB (t : ℝ) : ℂ := logDeriv shiftedP ((1 / 4 : ℝ) + t * Complex.I)

/-- It is continuous. -/
theorem continuous_speedB : Continuous speedB :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := logDeriv shiftedP)
    (f := fun t : ℝ => ((1 / 4 : ℝ) : ℂ) + t * Complex.I)
    (analyticAt_logDeriv (vertical_notMem t).1 (vertical_notMem t).2).continuousAt (by fun_prop)

/-- It is symmetric about the middle of the cycle. -/
theorem speedB_one_sub (t : ℝ) : speedB (1 - t) = speedB t := by
  have h1 : ∀ z, logDeriv shiftedP (-z) = -logDeriv shiftedP z := fun z => by
    rw [logDeriv_apply, logDeriv_apply, deriv_shiftedP, shiftedP_neg, periods.derivWeierstrassP_neg,
      neg_div]
  have h2 : ∀ z, ∀ l ∈ periods.lattice, logDeriv shiftedP (z + l) = logDeriv shiftedP z :=
    fun z l hl => by
      rw [logDeriv_apply, logDeriv_apply, deriv_shiftedP, shiftedP_add hl,
        periods.derivWeierstrassP_add_coe z ⟨l, hl⟩]
  have h3 : ((1 / 4 : ℝ) : ℂ) + ((1 - t : ℝ) : ℂ) * Complex.I =
      -((1 / 4 : ℝ) + t * Complex.I + 1 / 2) + (((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [speedB, h3, h2 _ _ (int_add_int_mem_lattice 1 1), h1,
    logDeriv_add_half (vertical_notMem t).1 (vertical_notMem t).2, neg_neg, speedB]

/-- The exponential of its integral. -/
theorem exp_integral_speedB (t : ℝ) : Complex.exp (∫ s in (0 : ℝ)..t, speedB s * Complex.I) *
    shiftedP (1 / 4 : ℝ) = shiftedP ((1 / 4 : ℝ) + t * Complex.I) := by
  set F : ℝ → ℂ := fun t => Complex.exp (-∫ s in (0 : ℝ)..t, speedB s * Complex.I) *
    shiftedP ((1 / 4 : ℝ) + t * Complex.I) with hF
  have h1 : ∀ t, HasDerivAt F 0 t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, speedB s * Complex.I)
        (speedB t * Complex.I) t :=
      (continuous_speedB.mul continuous_const).integral_hasStrictDerivAt 0 t |>.hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => ((1 / 4 : ℝ) : ℂ) + t * Complex.I) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add ((1 / 4 : ℝ) : ℂ)
    have h4 := (analyticAt_shiftedP (vertical_notMem t).1).differentiableAt.hasDerivAt.comp t h3
    have h5 : shiftedP ((1 / 4 : ℝ) + t * Complex.I) ≠ 0 := fun h =>
      (vertical_notMem t).2 ((shiftedP_eq_zero_iff (vertical_notMem t).1).1 h)
    refine (h2.neg.cexp.mul h4).congr_deriv ?_
    have h6 : speedB t * shiftedP ((1 / 4 : ℝ) + t * Complex.I) =
        deriv shiftedP ((1 / 4 : ℝ) + t * Complex.I) := div_mul_cancel₀ _ h5
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [← h6]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [hF, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul,
    Complex.ofReal_zero, zero_mul, add_zero] at h2
  rw [← h2, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The function `x` winds about `0` along the vertical cycle. -/
theorem integral_du_ne_zero :
    ∫ t in (0 : ℝ)..1, formAlong curve.du (cycleB (1 / 4) 0) t ≠ 0 := fun h => by
  have hi : ∀ a b : ℝ, IntervalIntegrable speedB MeasureTheory.volume a b :=
    continuous_speedB.intervalIntegrable
  have h1 : ∫ t in (1 / 2 : ℝ)..1, speedB t = ∫ t in (0 : ℝ)..(1 / 2), speedB t := by
    have := intervalIntegral.integral_comp_sub_left speedB (a := 0) (b := 1 / 2) 1
    simp only [speedB_one_sub] at this
    rw [this]
    norm_num
  have h2 : ∫ t in (0 : ℝ)..1, speedB t = 2 * ∫ t in (0 : ℝ)..(1 / 2), speedB t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1), h1,
      two_mul]
  have h3 : ∀ t, formAlong curve.du (cycleB (1 / 4) 0) t = speedB t * (Complex.I / 2) := fun t => by
    rw [cycleB, formAlong_du, speedB]
    ring
  simp only [h3] at h
  rw [intervalIntegral.integral_mul_const, h2] at h
  have h4 : ∫ t in (0 : ℝ)..(1 / 2), speedB t = 0 := by
    simpa using h
  have h5 := exp_integral_speedB (1 / 2)
  rw [intervalIntegral.integral_mul_const, h4, zero_mul, Complex.exp_zero, one_mul, shiftedP,
    shiftedP, sub_left_inj, periods.weierstrassP_eq_iff (by simpa using (vertical_notMem 0).1)
      (vertical_notMem _).1] at h5
  rcases h5 with h5 | h5
  · refine I_div_two_notMem ?_
    convert h5 using 1
    push_cast
    ring
  · refine (line_notMem 0).2 ?_
    convert h5 using 1
    push_cast
    ring

/-- The integral of `v du` over the horizontal cycle. -/
def actionA (vA : Fin 1 → ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, vA 0 t * formAlong curve.du (cycleA (3 / 4) 0) t

/-- The integral of `v du` over the vertical cycle. -/
def actionB (vB : Fin 1 → ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, vB 0 t * formAlong curve.du (cycleB (1 / 4) 0) t

/-- There are branches of `v` along the two cycles for which the periods of `v du` are different and
that against `dz` is not zero. -/
theorem exists_branches : ∃ vA vB : Fin 1 → ℝ → ℂ,
    (∀ i, IsLogBranch ℓ (cycleA (3 / 4) i) (vA i) ∧ IsLogBranch ℓ (cycleB (1 / 4) i) (vB i)) ∧
      actionB vB - Complex.I * actionA vA ≠ 0 ∧ actionB vB ≠ actionA vA := by
  obtain ⟨a, ha⟩ : ∃ a, IsLogBranch ℓ (cycleA (3 / 4) 0) a :=
    exists_isLogBranch fun t => by
      have h := line_notMem t
      rw [show ((3 / 4 : ℝ) : ℂ) * Complex.I + t * 1 - Complex.I / 4 = Complex.I / 2 + t by
        push_cast; ring]
      exact h
  obtain ⟨b, hb⟩ : ∃ b, IsLogBranch ℓ (cycleB (1 / 4) 0) b :=
    exists_isLogBranch fun t => by
      have h := vertical_notMem (t - 1 / 4)
      rw [show ((1 / 4 : ℝ) : ℂ) + t * Complex.I - Complex.I / 4 =
        (1 / 4 : ℝ) + ((t - 1 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact h
  have h1 : Continuous fun t => formAlong curve.du (cycleB (1 / 4) 0) t := by
    have h2 : ∀ t, formAlong curve.du (cycleB (1 / 4) 0) t = speedB t * (Complex.I / 2) :=
      fun t => by
        rw [cycleB, formAlong_du, speedB]
        ring
    simp only [h2]
    exact continuous_speedB.mul continuous_const
  have h2 : ∀ n : ℤ, actionB (fun _ t => b t + n * (2 * π * Complex.I)) = actionB (fun _ => b) +
      n * (2 * π * Complex.I) * ∫ t in (0 : ℝ)..1, formAlong curve.du (cycleB (1 / 4) 0) t :=
    fun n => by
      simp only [actionB, add_mul]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
      · exact (hb.1.mul h1.continuousOn).intervalIntegrable_of_Icc zero_le_one
      · exact (continuous_const.mul h1).intervalIntegrable _ _
  have h3 : Function.Injective fun n : ℤ => actionB fun _ t => b t + n * (2 * π * Complex.I) :=
    fun m n h => by
      simp only [h2] at h
      exact Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero
        (mul_right_cancel₀ integral_du_ne_zero (add_left_cancel h)))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (infinite_range_of_injective h3).exists_notMem_finset
    {Complex.I * actionA fun _ => a, actionA fun _ => a}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  refine ⟨fun _ => a, fun _ t => b t + n * (2 * π * Complex.I), fun i => ?_, sub_ne_zero.2 hn.1,
    hn.2⟩
  rw [Subsingleton.elim i 0]
  exact ⟨ha, hb.1.add continuousOn_const, fun t ht => by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hb.2 t ht]⟩

/-- The argument of the theta functions, where it is real. -/
theorem thetaArgument_eq {vA vB : Fin 1 → ℝ → ℂ} {ħ : ℂ} {κ : ℝ} (hκ : κ ∈ Ico (0 : ℝ) 1)
    (hħ : ħ ≠ 0) (h : actionB vB - Complex.I * actionA vA = 2 * π * Complex.I * ħ * κ) :
    thetaArgument !![Complex.I]
      (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong curve.du (cycleA (3 / 4) i) t)
      (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong curve.du (cycleB (1 / 4) i) t) ħ =
        fun _ => (κ : ℂ) := by
  have h0 : (2 * π * Complex.I * ħ : ℂ) ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero hħ
  have hA : (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong curve.du (cycleA (3 / 4) i) t) =
      fun _ => actionA vA := funext fun i => by rw [Subsingleton.elim i 0, actionA]
  have hB : (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong curve.du (cycleB (1 / 4) i) t) =
      fun _ => actionB vB := funext fun i => by rw [Subsingleton.elim i 0, actionB]
  have h1 : (2 * π * Complex.I * ħ)⁻¹ •
      ((fun _ => actionB vB) - !![Complex.I].mulVec fun _ => actionA vA) =
        fun _ : Fin 1 => (κ : ℂ) := by
    funext i
    have h2 : (!![Complex.I].mulVec fun _ => actionA vA) i = Complex.I * actionA vA := by
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rw [Pi.smul_apply, Pi.sub_apply, h2, h, smul_eq_mul, inv_mul_cancel_left₀ h0]
  have h3 : Int.fract κ = κ := Int.fract_eq_self.2 hκ
  rw [hA, hB, thetaArgument, h1]
  funext i
  fin_cases i
  simp [h3]

end FurtherTheory.TorusRoot

end
