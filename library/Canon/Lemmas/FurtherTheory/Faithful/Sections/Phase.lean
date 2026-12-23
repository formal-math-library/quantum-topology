/-
Equivariant functions on spaces with an action of the circle.
-/
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Equivariant functions

On a compact Hausdorff space with an action of the circle there is, for every free orbit, a
continuous equivariant function that does not vanish there.  On a circle bundle it is a section of
the associated line bundle, and a local trivialisation.

## Main result

* `FurtherTheory.Faithful.exists_equivariant`
-/

open Function MeasureTheory
open scoped Real

noncomputable section

namespace FurtherTheory.Faithful

variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P] [MulAction Circle P]
  [ContinuousSMul Circle P]

/-- A continuous function with the behaviour of a section of a line bundle under the circle and the
value one at a point with trivial stabiliser. -/
theorem exists_equivariant {p₀ : P} (h₀ : ∀ c : Circle, c • p₀ = p₀ → c = 1) :
    ∃ φ : P → ℂ, Continuous φ ∧ (∀ (c : Circle) p, φ (c • p) * c = φ p) ∧ φ p₀ = 1 := by
  have he : Topology.IsClosedEmbedding fun c : Circle => c • p₀ := by
    refine (continuous_id.smul continuous_const).isClosedEmbedding fun c c' h => ?_
    have h1 := h₀ (c'⁻¹ * c) (by rw [mul_smul, show c • p₀ = c' • p₀ from h, inv_smul_smul])
    rwa [inv_mul_eq_one, eq_comm] at h1
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension he
    (⟨fun c : Circle => ((c⁻¹ : Circle) : ℂ), by fun_prop⟩ : C(Circle, ℂ))
  have hF' (c : Circle) : F (c • p₀) = ((c⁻¹ : Circle) : ℂ) := DFunLike.congr_fun hF c
  let G : P → ℝ → ℂ := fun p t => F (Circle.exp t • p) * Circle.exp t
  have hG : Continuous (uncurry G) := by fun_prop
  have hper (p) : Periodic (G p) (2 * π) := fun t => by
    simp only [G, Circle.periodic_exp t]
  refine ⟨fun p => (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), G p t, ?_, fun c p => ?_, ?_⟩
  · exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    have h1 (t : ℝ) : G (Circle.exp s • p) t * Circle.exp s = G p (t + s) := by
      simp only [G, smul_smul, ← Circle.exp_add, mul_assoc]
      rw [Circle.exp_add, Circle.coe_mul]
    have h2 := (hper p).intervalIntegral_add_eq s 0
    rw [zero_add, add_comm] at h2
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    simp only [h1]
    rw [intervalIntegral.integral_comp_add_right, zero_add, h2]
  · have h1 (t : ℝ) : G p₀ t = 1 := by
      simp only [G, hF', Circle.coe_inv]
      exact inv_mul_cancel₀ (Circle.coe_ne_zero _)
    simp only [h1, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne')

end FurtherTheory.Faithful

end
