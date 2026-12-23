/-
The operator of a cylinder over the three-torus twisted by the complex structure of a constant
field.
-/
import Canon.Lemmas.GaugeAnalysis.TorusFraming.Operator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Removing the rotation

For a constant field along the first axis the complex structure `J` on quadruples commutes with
`cylinderOp`.  With `θ` a primitive of `switch`, `switch t = smoothTransition (-t)`, the rotation
`cos θ - sin θ J` carries `cylinderOp` to `cylinderOp + switch J`.

## Main results

* `GaugeAnalysis.TorusFraming.switchedOp_rotate`: the rotation carries the operator to the switched one.
-/

open Set
open scoped ContDiff
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.TorusFraming

/-- The complex structure `(γ, b) ↦ (-b₀, (γ, -b₂, b₁))` on quadruples. -/
def quadTurn (F : Fin 4 → SpaceTime → ℝ) : Fin 4 → SpaceTime → ℝ :=
  ![fun p => -F 1 p, F 0, fun p => -F 3 p, F 2]

/-- The four components of the operator. -/
theorem cylinderOp_components (F : Fin 4 → SpaceTime → ℝ) (p : SpaceTime) :
    cylinderOp F 0 p = timeDiff (F 0) p +
        (spaceDiff 0 (F 1) p + spaceDiff 1 (F 2) p + spaceDiff 2 (F 3) p) ∧
      cylinderOp F 1 p = timeDiff (F 1) p - spaceDiff 0 (F 0) p +
        (spaceDiff 1 (F 3) p - spaceDiff 2 (F 2) p) ∧
      cylinderOp F 2 p = timeDiff (F 2) p - spaceDiff 1 (F 0) p +
        (spaceDiff 2 (F 1) p - spaceDiff 0 (F 3) p) ∧
      cylinderOp F 3 p = timeDiff (F 3) p - spaceDiff 2 (F 0) p +
        (spaceDiff 0 (F 2) p - spaceDiff 1 (F 1) p) :=
  ⟨congrArg (timeDiff (F 0) p + ·) (Fin.sum_univ_three fun μ => spaceDiff μ (F μ.succ) p),
    rfl, rfl, rfl⟩

/-- It commutes with the operator. -/
theorem cylinderOp_quadTurn (F : Fin 4 → SpaceTime → ℝ) (k : Fin 4) (p : SpaceTime) :
    cylinderOp (quadTurn F) k p = quadTurn (cylinderOp F) k p := by
  have hn : ∀ v (f : SpaceTime → ℝ), dirDeriv v (fun q => -f q) p = -dirDeriv v f p := fun v f => by
    simp [dirDeriv, fderiv_fun_neg]
  obtain ⟨a0, a1, a2, a3⟩ := cylinderOp_components F p
  obtain ⟨b0, b1, b2, b3⟩ := cylinderOp_components (quadTurn F) p
  fin_cases k
  on_goal 1 => refine b0.trans ?_
  on_goal 2 => refine b1.trans ?_
  on_goal 3 => refine b2.trans ?_
  on_goal 4 => refine b3.trans ?_
  all_goals simp [quadTurn, a0, a1, a2, a3, timeDiff, spaceDiff, hn]
  all_goals ring

/-- It commutes with sums. -/
theorem cylinderOp_add {F G : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hG : ∀ k, ContDiff ℝ ∞ (G k)) (k : Fin 4) (p : SpaceTime) :
    cylinderOp (fun j q => F j q + G j q) k p = cylinderOp F k p + cylinderOp G k p := by
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [cylinderOp, timeDiff, spaceDiff, dirDeriv_add (hF _) (hG _), Fin.sum_univ_three] <;> ring

/-- It commutes with differences. -/
theorem cylinderOp_sub {F G : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hG : ∀ k, ContDiff ℝ ∞ (G k)) (k : Fin 4) (p : SpaceTime) :
    cylinderOp (fun j q => F j q - G j q) k p = cylinderOp F k p - cylinderOp G k p := by
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [cylinderOp, timeDiff, spaceDiff, dirDeriv_sub (hF _) (hG _), Fin.sum_univ_three] <;> ring

/-- The switch: one before the time `-1` and zero after the time `0`. -/
def switch (t : ℝ) : ℝ := Real.smoothTransition (-t)

/-- The switch is smooth. -/
theorem contDiff_switch : ContDiff ℝ ∞ switch := Real.smoothTransition.contDiff.comp contDiff_neg

/-- Its derivatives are bounded. -/
theorem exists_bound_switch (k : ℕ) : ∃ C, ∀ t, |iteratedDeriv k switch t| ≤ C := by
  have hc := contDiff_switch.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  have hout : ∀ (c : ℝ) (U : Set ℝ), IsOpen U → |c| ≤ 1 → t ∈ U → (∀ s ∈ U, switch s = c) →
      |iteratedDeriv k switch t| ≤ max C 1 := fun c U hU hc1 ht he => by
    have e : switch =ᶠ[nhds t] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds ht) he
    rw [(e.iteratedDeriv k).eq_of_nhds]
    refine le_trans ?_ (le_max_right _ _)
    rw [iteratedDeriv_const]
    split_ifs <;> simp [hc1]
  rcases lt_or_ge t (-1) with h | h
  · exact hout 1 (Iio (-1)) isOpen_Iio (by simp) h fun s hs =>
      Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 hs])
  rcases lt_or_ge 0 t with h' | h'
  · exact hout 0 (Ioi 0) isOpen_Ioi (by simp) h' fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by linarith [mem_Ioi.1 hs])
  exact (hC t ⟨h, h'⟩).trans (le_max_left _ _)

/-- A primitive of the switch. -/
def angle (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, switch s

/-- Its derivative is the switch. -/
theorem hasDerivAt_angle (t : ℝ) : HasDerivAt angle (switch t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_switch.continuous.intervalIntegrable _ _)
    (contDiff_switch.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_switch.continuous.continuousAt

/-- The primitive is smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_angle t).differentiableAt, by
    rw [show deriv angle = switch from funext fun t => (hasDerivAt_angle t).deriv]
    exact contDiff_switch⟩

/-- Sine and cosine of the primitive have bounded derivatives. -/
theorem exists_bound_trig (k : ℕ) :
    ∃ C, ∀ t, |iteratedDeriv k (fun s => Real.cos (angle s)) t| ≤ C ∧
      |iteratedDeriv k (fun s => Real.sin (angle s)) t| ≤ C := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => exact ⟨1, fun t => by simp [Real.abs_cos_le_one, Real.abs_sin_le_one]⟩
  | succ k =>
  have hcs : ContDiff ℝ ∞ fun s => Real.cos (angle s) := Real.contDiff_cos.comp contDiff_angle
  have hsn : ContDiff ℝ ∞ fun s => Real.sin (angle s) := Real.contDiff_sin.comp contDiff_angle
  choose B hB using fun i : Fin (k + 1) => ih i i.2
  choose S hS using exists_bound_switch
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∀ i : Fin (k + 1), ∀ t, |iteratedDeriv i φ t| ≤ B i) → ∀ t,
      |iteratedDeriv k (fun s => φ s * switch s) t| ≤
        ∑ i : Fin (k + 1), (k.choose i : ℝ) * B i * S (k - i) := fun φ hφ hb t => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hφ contDiff_switch t
      (by exact_mod_cast le_top)).trans ?_
    rw [Finset.sum_range fun i => (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ t‖ *
      ‖iteratedFDeriv ℝ (k - i) switch t‖]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i t) (Nat.cast_nonneg _)) (hS _ t)
      (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hb i t)))
  refine ⟨∑ i : Fin (k + 1), (k.choose i : ℝ) * B i * S (k - i), fun t => ⟨?_, ?_⟩⟩
  · rw [iteratedDeriv_succ', show deriv (fun s => Real.cos (angle s)) =
      fun s => -(Real.sin (angle s) * switch s) from funext fun s => by
        rw [(hasDerivAt_angle s).cos.deriv]; ring,
      iteratedDeriv_fun_neg, abs_neg]
    exact key _ hsn (fun i s => (hB i s).2) t
  · rw [iteratedDeriv_succ', show deriv (fun s => Real.sin (angle s)) =
      fun s => Real.cos (angle s) * switch s from funext fun s => by
        rw [(hasDerivAt_angle s).sin.deriv]]
    exact key _ hcs (fun i s => (hB i s).1) t

/-- The rotation by the angle `r θ`, `r = 1` or `-1`. -/
def rotate (r : ℝ) (F : Fin 4 → SpaceTime → ℝ) : Fin 4 → SpaceTime → ℝ :=
  fun k p => Real.cos (angle p.1) * F k p + r * Real.sin (angle p.1) * quadTurn F k p

/-- The two rotations are inverse to each other. -/
theorem rotate_rotate (r : ℝ) (hr : r * r = 1) (F : Fin 4 → SpaceTime → ℝ) :
    rotate r (rotate (-r) F) = F := by
  funext k p
  have e : quadTurn (rotate (-r) F) k p =
      Real.cos (angle p.1) * quadTurn F k p + r * Real.sin (angle p.1) * F k p := by
    fin_cases k <;> simp [quadTurn, rotate] <;> ring
  rw [rotate, e, rotate]
  linear_combination F k p * Real.cos_sq_add_sin_sq (angle p.1) +
    (F k p * Real.sin (angle p.1) ^ 2) * hr

/-- The operator with the switched complex structure. -/
def switchedOp (F : Fin 4 → SpaceTime → ℝ) : Fin 4 → SpaceTime → ℝ :=
  fun k p => cylinderOp F k p + switch p.1 * quadTurn F k p

/-- The rotation carries the operator to the switched one. -/
theorem switchedOp_rotate {F : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) :
    switchedOp (rotate (-1) F) = rotate (-1) (cylinderOp F) := by
  funext k p
  have hJ : ∀ j, ContDiff ℝ ∞ (quadTurn F j) := fun j => by
    fin_cases j
    exacts [(hF 1).neg, hF 0, (hF 3).neg, hF 2]
  have hca : ∀ t, HasDerivAt (fun s => Real.cos (angle s))
      (-Real.sin (angle t) * switch t) t := fun t => (hasDerivAt_angle t).cos
  have hsa : ∀ t, HasDerivAt (fun s => -1 * Real.sin (angle s))
      (-1 * (Real.cos (angle t) * switch t)) t := fun t => (hasDerivAt_angle t).sin.const_mul _
  have hc : Differentiable ℝ fun t => Real.cos (angle t) := fun t => (hca t).differentiableAt
  have hs : Differentiable ℝ fun t => -1 * Real.sin (angle t) := fun t => (hsa t).differentiableAt
  have hR : ∀ j, rotate (-1) F j = fun q => timeMul (fun t => Real.cos (angle t)) (F j) q +
      timeMul (fun t => -1 * Real.sin (angle t)) (quadTurn F j) q := fun j => rfl
  have hadd : cylinderOp (rotate (-1) F) k p =
      cylinderOp (fun j => timeMul (fun t => Real.cos (angle t)) (F j)) k p +
        cylinderOp (fun j => timeMul (fun t => -1 * Real.sin (angle t)) (quadTurn F j)) k p :=
    cylinderOp_add
      (fun j => contDiff_timeMul (Real.contDiff_cos.comp contDiff_angle) (hF j))
      (fun j => contDiff_timeMul (contDiff_const.mul (Real.contDiff_sin.comp contDiff_angle))
        (hJ j)) k p
  have hq : quadTurn (rotate (-1) F) k p =
      Real.cos (angle p.1) * quadTurn F k p + Real.sin (angle p.1) * F k p := by
    fin_cases k <;> simp [quadTurn, rotate] <;> ring
  rw [switchedOp, hq, hadd, cylinderOp_timeMul hc hF, cylinderOp_timeMul hs hJ,
    (hca p.1).deriv, (hsa p.1).deriv, cylinderOp_quadTurn, rotate]
  ring

end GaugeAnalysis.TorusFraming

end
