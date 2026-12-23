/-
The rank two operators of an even supersymmetric form.
-/
import Canon.Lemmas.LieSuper.Kac.OspWedge
import Canon.Published2.Orthosymplectic.Wedge
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The rank two operators of an even supersymmetric form

The proofs write the operator `u ∧ v` of the orthosymplectic Lie superalgebra as a matrix, for the
form with a given Gram matrix.  It is the matrix of the official endomorphism `u ∧ v`.

## Main results

* `Published2.Links.LieSuper.toLin'_wedge`
-/

open Matrix

namespace Published2.Links.LieSuper

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The wedge of two vectors.**  The matrix `u ∧ v` of the proofs is the matrix of the official
endomorphism `u ∧ v`, for every Gram matrix `G` and all degrees and vectors. -/
theorem toLin'_wedge (G : Matrix ι ι K) (i j : ZMod 2) (u v : ι → K) :
    toLin' (LieSuper.wedge G i j u v) = Orthosymplectic.wedge (toBilin' G) i j u v := by
  refine LinearMap.ext fun w => ?_
  have h : ∀ a b : ι → K, vecMulVec a (b ᵥ* G) *ᵥ w = (b ⬝ᵥ G *ᵥ w) • a := fun a b => by
    rw [vecMulVec_mulVec, dotProduct_mulVec, op_smul_eq_smul]
  simp only [LieSuper.wedge, Orthosymplectic.wedge, toLin'_apply, sub_mulVec, smul_mulVec, h,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, toBilin'_apply']
  rfl

end Published2.Links.LieSuper
