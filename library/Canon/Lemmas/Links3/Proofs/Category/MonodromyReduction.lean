/-
The reduced quotient of an object with loops is a relative tensor product.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.RelativeTensor
import Canon.Lemmas.Links2.Proofs.RightAction.InternalEnd
import Canon.Lemmas.Links3.Proofs.Category.CoendCounit
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Reduced

/-!
# The reduction by loops is a relative tensor product

For an action with loops, a proof in the library divides an object `P` by the differences of the
contracted loops and the evaluations (`Canon.LoopedAction.reducedQuotient`).  The coend algebra `F`
acts on `P` through the moment map of the loops, and on the unit object through its counit.  The
quotient is the official relative tensor product `P ⊗_F 𝟙` (`Published3.relativeTensor`).

## Main results

* `Published3.Links.LoopedActions.exists_iso_relativeTensor`: the two agree with their projections.
-/

universe v u uE

open CategoryTheory Limits MonoidalCategory MonoidalRightAction FactorizationHomology.Bridge

noncomputable section

namespace Published3.Links.LoopedActions

open InternalEndAction (characterModule)
open RelativeTensor (proj exists_desc_iff_coend)

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{v} E] [Abelian E] [HasColimitsOfSize.{v, v} E]

attribute [local instance] endofunctorMonoidalCategory

/-- **The quotient by the loops is the relative tensor product over the coend algebra**, which acts
through the moment map of the loops: `φ` is the isomorphism between the two algebras of internal
endomorphisms of `P`. -/
theorem exists_iso_relativeTensor {act : A ⥤ E ⥤ E} [act.Monoidal] (L : Canon.LoopedAction act)
    (S : Canon.RightDualFamily A) (P : E) {G : E ⥤ A} (adj : act.flip.obj P ⊣ G)
    (F : Canon.CoendAlgebra A) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    haveI : (actionLeft A P).IsLeftAdjoint := adj.isLeftAdjoint
    letI : ModObj (coendOfOther F).toMon.X (𝟙_ A) := characterModule F.counit
    ∀ φ : Canon.RightActionEnd.algebra adj ≅ internalEnd P,
      P ⊴ᵣ φ.hom.hom ≫ internalHomEv P P = Canon.RightActionEnd.ev adj P →
        ∃ e : relativeTensor (F := (coendOfOther F).toMon) (L.momentMap adj F ≫ φ.hom) (𝟙_ A) ≅
            L.reducedQuotient S P,
          proj (F := (coendOfOther F).toMon) (L.momentMap adj F ≫ φ.hom) (𝟙_ A) ≫ e.hom =
            (ρᵣ P).hom ≫ L.toReducedQuotient S P := by
  intro φ hφ
  let := actionOfMonoidalFunctorToEndofunctor act
  have : (actionLeft A P).IsLeftAdjoint := adj.isLeftAdjoint
  let : ModObj (coendOfOther F).toMon.X (𝟙_ A) := characterModule F.counit
  let ρ : (coendOfOther F).toMon ⟶ internalEnd P := L.momentMap adj F ≫ φ.hom
  have hV (V : A) [HasRightDual V] :
      P ⊴ᵣ ((coendOfOther F).ι V ≫ ρ.hom) ≫ internalHomEv P P = L.contraction P V := by
    refine Eq.trans ?_ (L.momentMap_ι_ev adj F V)
    rw [← hφ]
    exact (congrArg (fun t => P ⊴ᵣ t ≫ internalHomEv P P) (Category.assoc _ _ _).symm).trans
      (actionHomRight_comp_assoc _ _ _ _)
  have key {Q : E} (f : P ⟶ Q) :
      (∃ g : relativeTensor ρ (𝟙_ A) ⟶ Q, proj ρ (𝟙_ A) ≫ g = (ρᵣ P).hom ≫ f) ↔
        ∀ (V : A) [HasRightDual V],
          L.contraction P V ≫ f = Canon.LoopedAction.pairEval act P V ≫ f := by
    refine (exists_desc_iff_coend (coendOfOther F) ρ F.counit (CoendCounit.isCounit_counit F)
      f).trans (forall₂_congr fun V _ => ?_)
    rw [hV, Canon.LoopedAction.pairEval, Category.assoc]
    rfl
  obtain ⟨g, hg⟩ := (key _).2 fun V _ => L.contraction_toReducedQuotient S P V
  have h := (key ((ρᵣ P).inv ≫ proj ρ (𝟙_ A))).1 ⟨𝟙 _, by simp⟩
  obtain ⟨f, hf⟩ : ∃ f, L.toReducedQuotient S P ≫ f = (ρᵣ P).inv ≫ proj ρ (𝟙_ A) :=
    ⟨cokernel.desc _ _ (Sigma.hom_ext _ _ fun i => by
      rw [Canon.LoopedAction.reducingMap, Sigma.ι_desc_assoc, comp_zero, Preadditive.sub_comp, h,
        sub_self]), cokernel.π_desc _ _ _⟩
  refine ⟨⟨g, f, coequalizer.hom_ext ?_, (cancel_epi (L.toReducedQuotient S P)).1 ?_⟩, hg⟩
  · change proj ρ (𝟙_ A) ≫ g ≫ f = proj ρ (𝟙_ A) ≫ 𝟙 _
    rw [reassoc_of% hg, hf, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [reassoc_of% hf, hg, Iso.inv_hom_id_assoc, Category.comp_id]

end Published3.Links.LoopedActions
