/-
The Lie algebra `so(3)` as Euclidean three-space with the cross product, and its rotations.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The fibre of an adjoint bundle with group `SO(3)` or `SU(2)`

The Lie algebra of both groups is Euclidean three-space with the cross product, on which both act
by rotations.  This is the fibre of all sections in the proof of the exponential decay of
anti-self-dual connections on cylinders.

## Main definitions

* `Gauge.CylinderDecay.Fib`: Euclidean three-space.
* `Gauge.CylinderDecay.br`: the cross product, as a continuous bilinear map.
* `Gauge.CylinderDecay.IsRot`: a linear map that preserves the inner product and the bracket.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Gauge.CylinderDecay

/-- Euclidean three-space, the Lie algebra of `SO(3)` and of `SU(2)`. -/
abbrev Fib : Type := EuclideanSpace ℝ (Fin 3)

/-- The cross product of Euclidean three-space, as a bilinear map. -/
def brLinear : Fib →ₗ[ℝ] Fib →ₗ[ℝ] Fib :=
  LinearMap.mk₂ ℝ (fun v w => WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w)))
    (fun u v w => by simp) (fun c v w => by simp) (fun u v w => by simp) (fun c v w => by simp)

/-- The bracket of the Lie algebra: the cross product, as a continuous bilinear map. -/
def br : Fib →L[ℝ] Fib →L[ℝ] Fib :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Fib →ₗ[ℝ] Fib) ≃ₗ[ℝ] (Fib →L[ℝ] Fib)).toLinearMap ∘ₗ
      brLinear)

/-- The bracket is the cross product of the components. -/
theorem br_apply (v w : Fib) :
    br v w = WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w)) :=
  rfl

/-- The components of the bracket. -/
theorem br_apply_apply (v w : Fib) (i : Fin 3) :
    br v w i = v (i + 1) * w (i + 2) - v (i + 2) * w (i + 1) := by
  rw [br_apply]
  fin_cases i <;> simp [cross_apply]

/-- The bracket is antisymmetric. -/
theorem br_swap (v w : Fib) : br v w = -br w v := by
  ext i
  simp only [PiLp.neg_apply, br_apply_apply]
  ring

/-- The bracket of an element with itself is zero. -/
@[simp]
theorem br_self (v : Fib) : br v v = 0 := by
  ext i
  simp only [br_apply_apply, PiLp.zero_apply]
  ring

/-- The Jacobi identity: the bracket with an element is a derivation of the bracket. -/
theorem br_br (u v w : Fib) : br u (br v w) = br (br u v) w + br v (br u w) := by
  ext i
  fin_cases i <;> simp [br_apply_apply] <;> ring

/-- The inner product is invariant under the bracket. -/
theorem inner_br_left (u v w : Fib) : ⟪br u v, w⟫ = -⟪v, br u w⟫ := by
  simp [PiLp.inner_apply, br_apply_apply, Fin.sum_univ_three]
  ring

/-- The triple product is cyclic. -/
theorem inner_br_cycle (u v w : Fib) : ⟪br u v, w⟫ = ⟪br v w, u⟫ := by
  simp [PiLp.inner_apply, br_apply_apply, Fin.sum_univ_three]
  ring

/-- The norm of a bracket is at most the product of the norms. -/
theorem norm_br_le (v w : Fib) : ‖br v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [br_apply_apply, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)]

/-- A linear map of the fibre that preserves the inner product and the bracket: the action of an
element of `SO(3)`. -/
structure IsRot (L : Fib →L[ℝ] Fib) : Prop where
  /-- The map preserves inner products. -/
  inner_map : ∀ v w, ⟪L v, L w⟫ = ⟪v, w⟫
  /-- The map preserves brackets. -/
  map_br : ∀ v w, L (br v w) = br (L v) (L w)

namespace IsRot

variable {L L' : Fib →L[ℝ] Fib}

/-- The identity is a rotation. -/
theorem id : IsRot (ContinuousLinearMap.id ℝ Fib) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Rotations compose. -/
theorem comp (h : IsRot L) (h' : IsRot L') : IsRot (L ∘L L') :=
  ⟨fun v w => by simp [h.inner_map, h'.inner_map], fun v w => by simp [h.map_br, h'.map_br]⟩

/-- A rotation preserves norms. -/
theorem norm_map (h : IsRot L) (v : Fib) : ‖L v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h.inner_map]

/-- A rotation is injective. -/
theorem injective (h : IsRot L) : Function.Injective L := by
  intro v w hvw
  have h0 : ‖v - w‖ = 0 := by rw [← h.norm_map, map_sub, hvw, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end IsRot

/-- An element of the fibre with vanishing brackets is zero. -/
theorem eq_zero_of_br_eq_zero {v : Fib} (h : ∀ w, br v w = 0) : v = 0 := by
  have h0 := congr($(h (EuclideanSpace.single 0 1)) 1)
  have h1 := congr($(h (EuclideanSpace.single 0 1)) 2)
  have h2 := congr($(h (EuclideanSpace.single 1 1)) 2)
  simp [br_apply_apply] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> assumption

/-- An element of the fibre is determined by its brackets. -/
theorem eq_of_br_eq {v v' : Fib} (h : ∀ w, br v w = br v' w) : v = v' :=
  sub_eq_zero.1 (eq_zero_of_br_eq_zero fun w => by simp [h w])

end Gauge.CylinderDecay

end
