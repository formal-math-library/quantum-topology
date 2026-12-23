/-
The compact objects of a product of braided tensor categories.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.CompactProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactCentral
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# Compact objects of a product of braided tensor categories

* `HigherFusion.productOfIndCompletion`: let `X` be the ind-completion of `B`. The compact objects
  of a product of `X` and `Y` in the presentable setting are the product of `B` and the compact
  objects of `Y`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory SharedLemmasB.IndCompletions

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

variable {k : Type u} [Field k]

/-- The functor to an ind-completion is right exact and linear. -/
theorem isRightExactLinear_of_isIndCompletion {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] [HasFiniteColimits B] {M : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [HasFiniteColimits M] (I : B ⥤ M) [I.Additive] [I.Linear k]
    (hI : IsIndCompletion I) : TensorCat.IsRightExactLinear k I :=
  have : IsIdempotentComplete B := Idempotents.isIdempotentComplete_of_isIdempotentComplete_opposite
    ((Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      fun _ _ _ => inferInstance)
  ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isIndCompletion hI⟩

variable {B : BrTensorCatC k} {X Y P : BrTensCat k} (hX : IsObj X) (hY : IsObj Y) (hP : IsObj P)
  (I : B.carrier ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k] (hI : IsIndCompletion I)
  (T : BrTensCat.Product X Y P)

include hX hY hI in
omit [I.Braided] [I.Additive] [I.Linear k] in
theorem isFinitelyPresentable_product (p : B.carrier × (compactBraided Y hY).carrier) :
    IsFinitelyPresentable.{u} ((I.prod (compactι Y.carrier) ⋙ T.functor).obj p) :=
  haveI : IsLocallyFinitelyPresentable.{u} X.carrier := hX.1
  haveI : IsLocallyFinitelyPresentable.{u} Y.carrier := hY.1
  (isLocallyFinitelyPresentable_and_preservesCompactPairs T.isDeligneKellyProduct).2
    ⟨I.obj p.1, hI.isFinitelyPresentable_obj p.1⟩ p.2

/-- The compact objects of a product are the product of the compact objects. -/
noncomputable def productOfIndCompletion :
    BrTensorCatC.Product B (compactBraided Y hY) (compactBraided P hP) :=
  haveI : IsLocallyFinitelyPresentable.{u} X.carrier := hX.1
  haveI : IsLocallyFinitelyPresentable.{u} Y.carrier := hY.1
  haveI : IsLocallyFinitelyPresentable.{u} P.carrier := hP.1
  haveI := X.isPrTensor.locallyPresentable
  haveI := Y.isPrTensor.locallyPresentable
  haveI := P.isPrTensor.locallyPresentable
  haveI : (ObjectProperty.isFinitelyPresentable.{u} Y.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hY
  haveI : (ObjectProperty.isFinitelyPresentable.{u} P.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hP
  { functor := (ObjectProperty.isFinitelyPresentable.{u} P.carrier).lift
      (I.prod (compactι Y.carrier) ⋙ T.functor) (isFinitelyPresentable_product hX hY I hI T)
    monoidal := TensorCat.SubcategoryLift.monoidal _ _ _
    isProdBraided := fun b b' y y' => by
      ext
      exact TensorCat.prod_braided_comp_braiding I (compactι Y.carrier) T.functor T.isProdBraided
        b b' y y'
    isDeligneKellyProduct :=
      isDeligneKellyProduct_of_indCompletion hI (isRightExactLinear_of_isIndCompletion I hI)
        Checks.CompactFunctors.isIndCompletion_ι ⟨inferInstance, inferInstance, inferInstance⟩
        Checks.CompactFunctors.isIndCompletion_ι ⟨inferInstance, inferInstance, inferInstance⟩
        T.isDeligneKellyProduct
        (NatIso.ofComponents (fun b => NatIso.ofComponents (fun y => Iso.refl _) fun f =>
            (Category.comp_id _).trans ((congrArg (fun g => T.functor.map (Prod.mkHom g f.hom))
              (I.map_id b)).symm.trans (Category.id_comp _).symm))
          fun f => by
            ext y
            exact (Category.comp_id _).trans (Category.id_comp _).symm) }

end HigherFusion
