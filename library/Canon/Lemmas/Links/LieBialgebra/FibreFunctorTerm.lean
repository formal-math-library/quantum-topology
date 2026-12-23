/-
The term of index one of the tensor structure of the fibre functor.
-/
import Canon.Lemmas.Links.LieBialgebra.ConstraintTerms
import Canon.Published.LieBialgebra.FibreFunctor

/-!
# A term of the tensor structure of the fibre functor

The term of index `1` of the tensor structure of the fibre functor on Drinfeld–Yetter modules comes
from the braiding alone.
-/

noncomputable section

open FormalHom TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L V W : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [AddCommGroup V]
  [Module R V] [LieRingModule L V] [LieModule R L V] [AddCommGroup W] [Module R W]
  [LieRingModule L W] [LieModule R L W] {B : LieBialgebra R L}

/-- The term of index `1` of the tensor structure of the fibre functor, by means of the operator `Ω`
on the module `V ⊗ U(L)`. -/
theorem fibreTensor_one_tmul {μ : R} {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator μ Φ) (M : DrinfeldYetterModule B V)
    (N : DrinfeldYetterModule B W) (v : V) (w : W) :
    fibreTensor Φ M N 1 (v ⊗ₜ w) = -(algebraMap ℚ R 2⁻¹ •
      TensorProduct.map (coinvariantMap R L V) (coinvariantMap R L W)
        ((TensorProduct.assoc R _ V _).symm (1 ⊗ₜ TensorProduct.assoc R V _ W
          (M.casimir (envelopingModule B) (v ⊗ₜ 1) ⊗ₜ w)))) := by
  simp only [fibreTensor, interchange, comp_const, comp_term_one, comp_term_zero, FormalHom.lTensor,
    FormalHom.rTensor, assocHom_zero hΦ, assocHom_one hΦ, assocInv_zero hΦ, assocInv_one hΦ,
    braidInv_zero, braidInv_one]
  simp

end Published.LieBialgebra.DrinfeldYetterModule
