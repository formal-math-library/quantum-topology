/-
The comparison of tensor products is an equivalence.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorComparison

/-!
# The comparison of tensor products is an equivalence

The comparison of tensor products of half-braided endofunctors with composites of module 2-functors
is made from identities and half-braidings, and these are equivalences.

* `FurtherProofs.EmergentFermions.isEquivalence_sharpTensor`: the comparison is an equivalence.
* `FurtherProofs.EmergentFermions.sharpTensorEquivalence`: the adjoint equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

/-- Merging is an equivalence. -/
theorem isEquivalence_sharpMerge (X Y : HalfBraided (LinearModuleEnd.monoidal k A)) :
    Bicategory.IsEquivalence (sharpMerge L X Y) :=
  HigherFusion.LinearModuleEnd.isEquivalence_of_app _ fun m ↦
    isEquivalence_id (Y.obj.1.obj (X.obj.1.obj m))

/-- **The comparison of tensor products is an equivalence.** -/
theorem isEquivalence_sharpTensor : Bicategory.IsEquivalence (sharpTensor L) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun P ↦
    (isEquivalence_sharpMerge L P.2 P.1).comp
      (isEquivalence_map sharp (L.isEquivalence_braidApp P.2 P.1))

/-- The comparison of tensor products as an adjoint equivalence. -/
def sharpTensorEquivalence : Bicategory.Equivalence
    ((sharp.prod sharp).comp (OppEnd.monoidal k (evalModule k A)).tensor)
    (L.tensor.comp (sharp (k := k) (A := A))) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := sharpTensor L)
    (isEquivalence_sharpTensor L).choose_spec.1.some
    (isEquivalence_sharpTensor L).choose_spec.2.some

end FurtherProofs.EmergentFermions

end
