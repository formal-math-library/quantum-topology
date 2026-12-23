import Canon.Lemmas.Hopf.DoubleOfGroup.Coalgebra
import Mathlib.Tactic.Group

/-!
# The Drinfeld double of a finite group: the Hopf algebra

The comultiplication and the counit of `D(G)` are algebra maps, and
`S(δ_a b) = δ_{b⁻¹ a⁻¹ b} b⁻¹` is an antipode.
-/

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The counit of `D(G)` sends the unit to `1`. -/
private theorem counit_one' : counitLinearMap k G 1 = 1 := by
  simp [one_eq_sum]

/-- The counit of `D(G)` is multiplicative. -/
private theorem counit_mul' (x y : GroupDouble k G) :
    counitLinearMap k G (x * y) = counitLinearMap k G x * counitLinearMap k G y := by
  have key : (LinearMap.mul k (GroupDouble k G)).compr₂ (counitLinearMap k G) =
      (LinearMap.mul k k).compl₁₂ (counitLinearMap k G) (counitLinearMap k G) := by
    refine linearMap_ext fun a b => linearMap_ext fun c d => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', single_mul_single,
      LinearMap.compl₁₂_apply]
    by_cases ha : a = 1
    · subst ha
      by_cases hc : c = 1
      · simp [hc]
      · have : ¬ (1 : G) = b * c * b⁻¹ := fun h => hc (by
          rw [eq_comm, mul_inv_eq_one, mul_eq_left] at h; exact h)
        simp [this, hc]
    · split_ifs <;> simp [ha]
  exact congrArg (fun f => f x y) key

/-- The comultiplication of `D(G)` sends the unit to the unit. -/
private theorem comul_one' : comulLinearMap k G 1 = 1 := by
  simp only [one_eq_sum, map_sum, comulLinearMap_single, Algebra.TensorProduct.one_def, sum_tmul,
      tmul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun a => by simp

/-- The comultiplication of `D(G)` is multiplicative. -/
private theorem comul_mul' (x y : GroupDouble k G) :
    comulLinearMap k G (x * y) = comulLinearMap k G x * comulLinearMap k G y := by
  have key : (LinearMap.mul k (GroupDouble k G)).compr₂ (comulLinearMap k G) =
      (LinearMap.mul k (GroupDouble k G ⊗[k] GroupDouble k G)).compl₁₂ (comulLinearMap k G)
          (comulLinearMap k G) := by
    refine linearMap_ext fun a b => linearMap_ext fun c d => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', single_mul_single,
      LinearMap.compl₁₂_apply, comulLinearMap_single, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, ite_tmul, tmul_ite]
    conv_rhs => rw [Finset.sum_comm]
    by_cases h : a = b * c * b⁻¹
    · subst h
      simp only [if_true, comulLinearMap_single]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single (b⁻¹ * a₁ * b)]
      · have h1 : a₁ = b * (b⁻¹ * a₁ * b) * b⁻¹ := by group
        have h2 : a₁⁻¹ * (b * c * b⁻¹) = b * ((b⁻¹ * a₁ * b)⁻¹ * c) * b⁻¹ := by group
        rw [if_pos h1, if_pos h2]
      · intro c₁ _ hc
        have : ¬ a₁ = b * c₁ * b⁻¹ := fun h' => hc (by rw [h']; group)
        rw [if_neg this, ite_self]
      · simp
    · simp only [h, if_false, map_zero]
      refine (Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun c₁ _ => ?_).symm
      by_cases h1 : a₁ = b * c₁ * b⁻¹
      · have : ¬ a₁⁻¹ * a = b * (c₁⁻¹ * c) * b⁻¹ := fun h' => h (by
          have h'' := congrArg (a₁ * ·) h'
          simp only [mul_inv_cancel_left] at h''
          rw [h'', h1]; group)
        rw [if_pos h1, if_neg this]
      · rw [if_neg h1, ite_self]
  exact congrArg (fun f => f x y) key

/-- `D(G)` is a bialgebra. -/
noncomputable instance : Bialgebra k (GroupDouble k G) :=
  Bialgebra.mk' k _ counit_one' (fun {x y} => counit_mul' x y) comul_one'
    (fun {x y} => comul_mul' x y)

/-- The antipode of `D(G)` is a left convolution inverse of the identity. -/
private theorem mul_antipode_rTensor_comul' : LinearMap.mul' k (GroupDouble k G) ∘ₗ
    (antipodeLinearMap k G).rTensor (GroupDouble k G) ∘ₗ comulLinearMap k G =
      Algebra.linearMap k (GroupDouble k G) ∘ₗ counitLinearMap k G := by
  refine linearMap_ext fun a b => ?_
  simp only [LinearMap.comp_apply, comulLinearMap_single, map_sum, LinearMap.rTensor_tmul,
      antipodeLinearMap_single,
    LinearMap.mul'_apply, single_mul_single, counitLinearMap_single, Algebra.linearMap_apply]
  have hc (x : G) : b⁻¹ * x⁻¹ * b = b⁻¹ * (x⁻¹ * a) * b⁻¹⁻¹ ↔ a = 1 := by
    simp [mul_assoc]
  simp only [hc]
  by_cases ha : a = 1 <;> simp only [ha, if_true, if_false, inv_mul_cancel, map_one,
    map_zero, Finset.sum_const_zero]
  rw [one_eq_sum]
  exact Fintype.sum_equiv (((Equiv.inv G).trans (Equiv.mulLeft b⁻¹)).trans (Equiv.mulRight b))
    _ _ fun x => rfl

/-- The antipode of `D(G)` is a right convolution inverse of the identity. -/
private theorem mul_antipode_lTensor_comul' : LinearMap.mul' k (GroupDouble k G) ∘ₗ
    (antipodeLinearMap k G).lTensor (GroupDouble k G) ∘ₗ comulLinearMap k G =
      Algebra.linearMap k (GroupDouble k G) ∘ₗ counitLinearMap k G := by
  refine linearMap_ext fun a b => ?_
  simp only [LinearMap.comp_apply, comulLinearMap_single, map_sum, LinearMap.lTensor_tmul,
      antipodeLinearMap_single,
    LinearMap.mul'_apply, single_mul_single, counitLinearMap_single, Algebra.linearMap_apply]
  have hc (x : G) : x = b * (b⁻¹ * (x⁻¹ * a)⁻¹ * b) * b⁻¹ ↔ a = 1 := by
    simp [mul_assoc]
  simp only [hc]
  by_cases ha : a = 1 <;> simp only [ha, if_true, if_false, mul_inv_cancel, map_one,
    map_zero, Finset.sum_const_zero]
  rw [one_eq_sum]

/-- `D(G)` is a Hopf algebra. -/
noncomputable instance : HopfAlgebra k (GroupDouble k G) where
  antipode := antipodeLinearMap k G
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul'
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul'

end HopfAlgebra.GroupDouble
