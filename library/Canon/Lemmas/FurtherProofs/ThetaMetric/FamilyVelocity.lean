/-
Velocities of smooth families of unitary representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic

/-!
# Velocities of families of unitary representations

The velocity of a smooth family of representations of the surface group in `SU(N)` is a cocycle with
skew-Hermitian values.

## Main results

* `ThetaMetric.hasDerivAt_holonomy`: the velocity is the logarithmic derivative of the values.
* `ThetaMetric.velocity_apply_mul`: the rule of a cocycle.
* `ThetaMetric.star_velocity`, `ThetaMetric.velocity_surfaceWord`
-/

open FurtherTheory.Faithful FlatConnection LaszloRoute QuantumRep.SUn Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace ThetaMetric

variable {g N : ℕ}

/-- The values of a representation at words are unitary. -/
theorem holonomy_mul_star (ρ : Rep g N) (w : FreeGroup (Fin g × Fin 2)) :
    holonomy ρ w * star (holonomy ρ w) = 1 :=
  congrArg Subtype.val (mul_inv_cancel (FreeGroup.lift (fun x => ρ.1 (some x)) w))

/-- The values of a representation at products. -/
theorem holonomy_mul (ρ : Rep g N) (w w' : FreeGroup (Fin g × Fin 2)) :
    holonomy ρ (w * w') = holonomy ρ w * holonomy ρ w' := by
  rw [holonomy, map_mul]
  rfl

/-- The values of a representation at the generators. -/
theorem holonomy_of (ρ : Rep g N) (x : Fin g × Fin 2) : holonomy ρ (.of x) = ρ.value x := by
  rw [holonomy, FreeGroup.lift_apply_of]
  rfl

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {ρ : T → Rep g N} {t : T}
  (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) t)

include hρ

/-- The values of a smooth family at a word are smooth. -/
theorem contDiffAt_holonomy (w : FreeGroup (Fin g × Fin 2)) :
    ContDiffAt ℝ ∞ (fun s => holonomy (ρ s) w) t := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [holonomy, map_one]
    exact contDiffAt_const
  | of x =>
    simp only [holonomy_of]
    exact (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp t
      (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hρ x i j)
  | inv_of x h =>
    have h1 (s) : holonomy (ρ s) (FreeGroup.of x)⁻¹ = star (holonomy (ρ s) (.of x)) := by
      rw [holonomy, map_inv]
      rfl
    change ContDiffAt ℝ ∞ (fun s => holonomy (ρ s) (FreeGroup.of x)⁻¹) t
    simp only [h1]
    exact (starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp t h
  | mul v w hv hw =>
    simp only [holonomy_mul]
    exact hv.mul hw

/-- The values of a smooth family at the generators, together. -/
theorem contDiffAt_value : ContDiffAt ℝ ∞ (fun s => (ρ s).value) t :=
  contDiffAt_pi.2 fun x => by simpa only [holonomy_of] using contDiffAt_holonomy hρ (.of x)

/-- **The velocity is the logarithmic derivative of the values.** -/
theorem hasDerivAt_holonomy (v : T) (w : FreeGroup (Fin g × Fin 2)) :
    HasDerivAt (fun τ : ℝ => holonomy (ρ (t + τ • v)) w)
      (velocity ρ t v w * holonomy (ρ t) w) 0 := by
  have h1 := (((contDiffAt_holonomy hρ w).differentiableAt (by simp)).hasFDerivAt).hasLineDerivAt v
  have h2 : velocity ρ t v w * holonomy (ρ t) w =
      fderiv ℝ (fun s => holonomy (ρ s) w) t v := by
    rw [velocity, mul_assoc, mul_eq_one_comm.1 (holonomy_mul_star _ _), mul_one]
    ext i j
    exact HasDerivAt.deriv (hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 i) j)
  rw [h2]
  exact h1

/-- The derivatives of the values at the generators, by the velocity. -/
theorem hasLineDerivAt_value (v : T) (x : Fin g × Fin 2) (i j : Fin N) :
    HasLineDerivAt ℝ (fun s => (ρ s).value x i j)
      ((velocity ρ t v (.of x) * (ρ t).value x) i j) t v := by
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_holonomy hρ v (.of x)) i) j
  simp only [holonomy_of] at h1
  exact h1

/-- **The velocity is a cocycle.** -/
theorem velocity_apply_mul (v : T) (w w' : FreeGroup (Fin g × Fin 2)) :
    velocity ρ t v (w * w') = velocity ρ t v w +
      holonomy (ρ t) w * velocity ρ t v w' * star (holonomy (ρ t) w) := by
  have h0 : t + (0 : ℝ) • v = t := by simp
  have h1 := (hasDerivAt_holonomy hρ v w).mul (hasDerivAt_holonomy hρ v w')
  have h2 := hasDerivAt_holonomy hρ v (w * w')
  simp only [holonomy_mul] at h2
  have h3 := congrArg (· * star (holonomy (ρ t) w * holonomy (ρ t) w')) (h2.unique h1)
  simp only [h0, star_mul] at h3
  have h4 := holonomy_mul_star (ρ t) w
  have h5 := holonomy_mul_star (ρ t) w'
  generalize holonomy (ρ t) w = A at *
  generalize holonomy (ρ t) w' = B at *
  calc _ = velocity ρ t v (w * w') * (A * (B * star B) * star A) := by
        rw [h5, mul_one, h4, mul_one]
    _ = velocity ρ t v w * (A * (B * star B) * star A) +
        A * velocity ρ t v w' * (B * star B) * star A := by
      simpa only [add_mul, mul_assoc] using h3
    _ = _ := by rw [h5, mul_one, h4, mul_one, mul_one]

/-- The velocity is skew-Hermitian. -/
theorem star_velocity (v : T) (w : FreeGroup (Fin g × Fin 2)) :
    star (velocity ρ t v w) = -velocity ρ t v w := by
  have h0 : t + (0 : ℝ) • v = t := by simp
  have h1 := hasDerivAt_holonomy hρ v w
  have h2 := h1.fun_mul h1.star
  simp only [holonomy_mul_star, h0] at h2
  have h3 := (hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin N) (Fin N) ℂ)).unique h2
  rw [star_mul, mul_assoc, ← mul_assoc (holonomy (ρ t) w), holonomy_mul_star, mul_one,
    one_mul] at h3
  exact eq_neg_of_add_eq_zero_right h3.symm

/-- The velocity vanishes at the relator. -/
theorem velocity_surfaceWord (v : T) : velocity ρ t v (FreeGroup.mk (surfaceWord g)) = 0 := by
  have h1 := hasDerivAt_holonomy hρ v (FreeGroup.mk (surfaceWord g))
  simp only [holonomy, lift_variety] at h1
  have h2 := congrArg (· * star (specialUnitaryCentre N 0).1.1)
    (h1.unique (hasDerivAt_const (0 : ℝ) _))
  have h3 : (specialUnitaryCentre N 0).1.1 * star (specialUnitaryCentre N 0).1.1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel (specialUnitaryCentre N 0).1)
  simpa only [mul_assoc, h3, mul_one, zero_mul] using h2

end ThetaMetric
