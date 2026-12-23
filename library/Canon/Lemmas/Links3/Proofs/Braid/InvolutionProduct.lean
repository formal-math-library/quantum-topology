import Canon.Lemmas.Braid.InvolutionProduct
import Canon.Lemmas.Links3.Braid.CyclicProduct

/-!
# Free products of groups of order two

The quotient of a free group by the squares of its generators is the free product of the groups of
order two, and the Artin substitutions of its generators are the Hurwitz moves of the factors.
-/

namespace Published3.Links.InvolutionTwist

open CyclicProduct

variable {α : Type*}

/-- The generators of the free product of groups of order two are involutions. -/
theorem gen_mul_gen (a : α) : (gen a : CyclicProduct α 2) * gen a = 1 := by
  rw [gen, ← map_mul, ← ofAdd_add, show (1 + 1 : ZMod 2) = 0 by decide, ofAdd_zero, map_one]

/-- The quotient of the free group by the squares of the generators is the free product of the
groups of order two, with the same generators. -/
def groupEquiv : InvolutionProduct α ≃* CyclicProduct α 2 :=
  (InvolutionProduct.lift gen gen_mul_gen).toMulEquiv
    (lift InvolutionProduct.gen fun a => by
      rw [sq, InvolutionProduct.gen_mul_gen])
    (InvolutionProduct.hom_ext fun a => by simp)
    (hom_ext fun a => by simp)

/-- Corresponding generators. -/
theorem groupEquiv_gen (a : α) : groupEquiv (InvolutionProduct.gen a) = gen a :=
  InvolutionProduct.lift_gen gen gen_mul_gen a

/-- The Artin substitution of two generators is the Hurwitz move of the two factors. -/
theorem groupEquiv_twist [DecidableEq α] (a b : α) (g : InvolutionProduct α) :
    groupEquiv (InvolutionProduct.twist a b g) = twist a b (groupEquiv g) := by
  suffices h : groupEquiv.toMonoidHom.comp (InvolutionProduct.twist a b) =
      (twist a b).toMonoidHom.comp groupEquiv.toMonoidHom from DFunLike.congr_fun h g
  refine InvolutionProduct.hom_ext fun c => ?_
  show groupEquiv (InvolutionProduct.twist a b (InvolutionProduct.gen c)) =
    twist a b (groupEquiv (InvolutionProduct.gen c))
  rw [groupEquiv_gen]
  by_cases ha : c = a
  · rw [ha, twist_gen_left, InvolutionProduct.twist_left, map_mul, map_mul, groupEquiv_gen,
      groupEquiv_gen, eq_comm, mul_left_cancel_iff]
    exact inv_eq_of_mul_eq_one_right (gen_mul_gen a)
  by_cases hb : c = b
  · rw [hb, twist_gen_right, InvolutionProduct.twist_right (hb ▸ Ne.symm ha), groupEquiv_gen]
  · rw [twist_gen_of_ne ha hb, InvolutionProduct.twist_of_ne ha hb, groupEquiv_gen]

end Published3.Links.InvolutionTwist
