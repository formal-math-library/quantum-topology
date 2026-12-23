import Canon.Lemmas.Links2.LieSuper.SplitCasimir
import Canon.Lemmas.Links2.Proofs.LieSuper.SpecialLinear

/-!
# The rung operator on the matrices of supertrace zero

The proofs on ladders in the general linear Lie superalgebra add one rung to a ladder by an operator
on the tensor square of the matrices of supertrace zero, written with matrix units.  It is the
official split Casimir operator of the general linear Lie superalgebra with its supertrace form, for
the adjoint action on both factors.

## Main results

* `Published2.Links.SpecialLinear.parS_eq`: the parity operator on the matrices of supertrace zero.
* `Published2.Links.SpecialLinear.rungS_eq_splitCasimir`: the rung operator.
-/

open scoped TensorProduct
open LieSuper LieSuper.GlTensor LieSuperalgebraB Matrix Published2.LieSuper

namespace Published2.Links.SpecialLinear

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → ZMod 2)

/-- The even and the odd matrices of supertrace zero are complements. -/
theorem isCompl_part : IsCompl ((parityPart (R := K) p 0).comap (specialLinear K p).subtype)
    ((parityPart (R := K) p 1).comap (specialLinear K p).subtype) :=
  isCompl_comap_subtype (parityPart (R := K) p) (specialLinear K p) (ker_supertrace_graded p)

/-- The parity operator of the proofs, which multiplies each entry of a matrix by the sign of its
degree, is the official parity operator on the matrices of supertrace zero. -/
theorem parS_eq : (parS p : Module.End K (specialLinear K p)) = LieSuper.parityOperator
    (fun i => (parityPart p i).comap (specialLinear K p).subtype) (isCompl_part p) := by
  refine linearMap_ext_of_parts (fun i => (parityPart p i).comap (specialLinear K p).subtype)
    (isCompl_part p) fun d x hx => ?_
  refine Eq.trans (Subtype.ext ?_) (parityOperator_apply_of_mem
    (fun i => (parityPart p i).comap (specialLinear K p).subtype) (isCompl_part p) hx).symm
  ext i j
  change sign K (p i + p j) * (x : Matrix I I K) i j = (-1) ^ d.val * (x : Matrix I I K) i j
  by_cases h : p i + p j = d
  · rw [h]
    rfl
  · rw [show (x : Matrix I I K) i j = 0 from hx i j h, mul_zero, mul_zero]

/-- **The rung operator on the matrices of supertrace zero is the split Casimir operator** of the
general linear Lie superalgebra with its supertrace form, for the adjoint action on both factors. -/
theorem rungS_eq_splitCasimir :
    (rungS p : Module.End K (specialLinear K p ⊗[K] specialLinear K p)) =
      splitCasimir (part := fun i => (parityPart p i).comap (specialLinear K p).subtype)
        (isMetrized_matrixForm p) (isCompl_part p) (specialLinearAdjoint p)
        (specialLinearAdjoint p) := by
  have h := congrArg (fun P : Module.End K (specialLinear K p) => ∑ a, ∑ b,
    (-1 : K) ^ (p b).val • TensorProduct.map
      (specialLinearAdjoint p (single a b 1) * P ^ (p a + p b).val)
      (specialLinearAdjoint p (single b a 1))) (parS_eq p)
  refine Eq.trans ?_ (h.trans (splitCasimir_matrixForm (isCompl_part p) p _ _).symm)
  rw [rungS, adS_eq]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => rfl

end Published2.Links.SpecialLinear
