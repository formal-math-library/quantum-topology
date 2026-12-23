import Canon.Lemmas.FurtherNotions.FermionTwist.Powers.Tensor
import Canon.Lemmas.Supergeometry.Line.ConstantPowers

/-!
# Powers of twists given on fibres

## Main results

* `FurtherNotions.FlatTwist.isProduct_tensor`: the tensor product on the fibres is a tensor product of
  twists.
-/

open TopologicalSpace TensorProduct
open scoped Manifold

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LocalSystem FermionicPowers

/-- The tensor product on the fibres is a tensor product of twists. -/
theorem isProduct_tensor (T T' : FlatTwist.{u}) :
    IsProduct (T.toLineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) (T'.toLineTwist _ _)
      ((T.tensor T').toLineTwist _ _) := by
  refine ⟨fun B => (tmul (T.obj B.toLineBordism) (T'.obj B.toLineBordism)).bilinear,
    fun B => Mul.isTensor_bilinear _ fun s => TensorProduct.isTensorProduct ℝ _ _,
    fun φ U => Map.pullback_bilinear (φ := (T.map φ.isFibrewise).tensor (T'.map φ.isFibrewise))
      fun t x y => rfl, fun g U x₂ y₂ x₁ y₁ p q hy hx => ?_,
    fun A => Mul.bilinear_flat _ _ _, fun w U x y x' y' p q hy hx => ?_⟩
  · exact (Mul.bilinear_exchange (fun s x₂ y₂ x₁ y₁ p q hx hy =>
      (T.glue g.isGluing).tensor_app (T'.glue g.isGluing) hx hy x₂ y₁) x₂ y₁ hx hy).trans
        (by rw [mul_comm q]; rfl)
  · exact (Mul.bilinear_exchange (fun s x₂ y₂ x₁ y₁ p q hx hy =>
      (T.union w.isUnion).tensor_app (T'.union w.isUnion) hx hy x₂ y₁) x y' hx hy).trans
        (by rw [mul_comm q]; rfl)

/-- The tensor power of a twist with the exponent `n + 1`. -/
def power (T : FlatTwist.{u}) : ℕ → FlatTwist.{u}
  | 0 => T
  | n + 1 => (T.power n).tensor T

theorem isPower_power (T : FlatTwist.{u}) (n : ℕ) :
    IsPower (T.toLineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) (n + 1)
      ((T.power n).toLineTwist _ _) := by
  induction n with
  | zero => exact ⟨_, isConstant_constantTwist, isProduct_constantTwist _⟩
  | succ n ih => exact ⟨_, ih, isProduct_tensor _ T⟩

end FurtherNotions.FlatTwist

end
