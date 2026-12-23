/-
Families of multifusion 2-categories over a free model are maps to the Witt space with a lift.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NumberedFamilies
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.CentredSections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FamiliesEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Model
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.NumberedPoints
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictModels

/-!
# Families of multifusion 2-categories and the Witt space

## Main results

* `areEquivalent_family_of`: families of multifusion 2-categories over a free model are maps of
  spectra to the Witt space with a lift.
-/

universe u

open CategoryTheory HigherCat HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

instance (P : Type u) : Small.{u} (Lifted P) :=
  ⟨P, ⟨⟨Lifted.down, Lifted.mk, fun _ => rfl, fun _ => rfl⟩⟩⟩

instance (P : Type u) [SmallCategory P] : LocallySmall.{u} (Lifted P) where
  hom_small _ _ := ⟨_, ⟨Equiv.ulift⟩⟩

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] (π : E ⥤ F) [π.Braided] [π.Additive] [π.Linear k]
  [IsMultifusion k E] [IsMultifusion k F] [IsAlgClosed k] [CharZero k]

/-- **Families of multifusion 2-categories** over a free model of the spectrum of `E` are maps of
the spectrum of `E` to the Witt space with a lift to that of `F`, if multifusion 2-categories with
centre `sVect` are equivalent to contexts. -/
theorem areEquivalent_family_of (c : SuperMultifusion k ⥤ Context k)
    (ν : ∀ X : SuperMultifusion k, Fin ((c.obj X).objects.last + 1) ≃ X.Point)
    (hc : ∀ X, c.map (SuperMultifusion.parityAction.app X) = Context.parityAction.app (c.obj X))
    (hν : ∀ {X Y : SuperMultifusion k} (Φ : X ⟶ Y) (i : Fin ((c.obj X).objects.last + 1))
      (a : X.Unit), (ν Y (Equiv.toFun (c.map Φ).1 i)).toFun (SuperMultifusion.unitMap Φ a) =
        (ν X i).toFun a)
    (hc' : IsWeakEquivalence (nerveMap c)) (hA : FiniteSets.GluesUpToHomotopy (contextNerve k))
    (P : FreeModel k E) {B W : Superspace.{u + 1}} [SSet.KanComplex B.X] [SSet.KanComplex W.X]
    (v : nondegenerateSpace k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W)
    (hv : IsEquivariantWeakEquivalence v) (hw : IsEquivariantWeakEquivalence w)
    (h : IsWittClass v w Br) (hπ : π.Faithful) (hπ' : IsDominant π) :
    AreEquivalent (nerve (Family π P)) (hoPullback
      (Superspace.mapSpacePost (spec k F) Br) (Superspace.mapSpacePre (specMap π) W)) := by
  obtain ⟨N⟩ := nonempty_numbering π hπ hπ' P
  obtain ⟨B', W', _, _, v', w', Br', hv', hw', hs, H⟩ := exists_strict_models v w Br hv hw h
  have hτ : ∀ ⦃x y : Lifted P.Obj⦄ (f : x ⟶ y), f ≫ (liftedInvolution P.parity).app y ≠ f :=
    fun _ _ f e => P.comp_parity_ne (ULift.down f) (congrArg ULift.down e)
  exact (((areEquivalent_family_numbered N c ν hν).trans (areEquivalent_numberedFamilies hτ
    (fun e he => isWeakEquivalence_familyValue.{u, max 1 u, u + 1}
      (CoherentSections.sections SuperMultifusion.parityAction fun _ => rfl) hτ e he)
    _ _ c hc hc' hA v' w' Br' hv' hw' hs)).trans
      (areEquivalent_hoPullback_model N hπ' Br')).trans (H (specMap π)).symm

end FurtherProofs.MultifusionClassification
