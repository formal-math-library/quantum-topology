/-
The canonical isomorphism of a fusion category with the fourth dual.
-/
import Canon.Other.Proofs.Lemmas.Category.Fusion.FourthDualIso
import Canon.TensorCat.PivotalCover

/-!
# The canonical isomorphism with the fourth dual

The proofs on the pivotalization take the isomorphism of a fusion category with the fourth dual
that exchanges the left and the right quantum trace.  Over an algebraically closed field it is the
canonical isomorphism, the one normalised on the simple objects.

## Main statements

* `Published2.Links.FourthDual.fourthDualIso_hom_app`
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.FourthDual

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C] [TensorCat.IsFusion k C]

/-- **The isomorphisms agree**: at every object of a fusion category over an algebraically closed
field the isomorphism with the fourth dual in the proofs is the canonical one. -/
theorem fourthDualIso_hom_app (X : C) :
    (Canon.fourthDualIso k).hom.hom.app X = (TensorCat.canonicalFourthDual k C X).hom := by
  have h := Canon.fourthDualComponent_unique k (TensorCat.canonicalFourthDual k C X) fun f => ?_
  · rw [h]
    rfl
  · rw [Canon.rightQuantumTrace, ← TensorCat.coevaluation_whiskerLeft_comp_evaluation]
    exact (TensorCat.loop_eq_quantumTrace k
      (TensorCat.canonicalFourthDual.family k C).naturality
      (TensorCat.canonicalFourthDual.family k C).simple X f).symm

end Published2.Links.FourthDual
