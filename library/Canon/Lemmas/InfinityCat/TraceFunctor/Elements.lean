import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration

/-!
# Elements of a cone on the bar construction

The elements of a cone of infinity-categories retract onto the infinity-category at its apex, and
those of its diagram are a bar construction.

## Main results

* `InfinityCat.exists_coneElements`
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite

noncomputable section

namespace InfinityCat

/-- The apex of a cone is a terminal object. -/
def isTerminalRightZero (J : Type u) [Category.{0} J] : IsTerminal (.right 0 : Join J (Fin 1)) :=
  IsTerminal.ofUniqueHom (fun x ↦ match x with
    | .left k => Join.edge k 0
    | .right j => (Join.inclRight J (Fin 1)).map (homOfLE (Fin.le_of_eq (Subsingleton.elim j 0))))
    fun x m ↦ by
      rcases x with k | j
      · exact Subsingleton.elim (α := PUnit) _ _
      · exact (Join.inclRightFullyFaithful J (Fin 1)).homEquiv.symm.injective
          (Subsingleton.elim _ _)

/-- A fibration over `N(Δᵒᵖ)` is a bar construction. -/
theorem exists_isEquivalenceOver_barToBase {M : SSet.{u}} {r : M ⟶ NDelta.{u} 1}
    [InnerFibration r] :
    ∃ f : M ⟶ pullback r (𝟙 _), f ≫ pullback.fst r (𝟙 _) = 𝟙 M ∧
      IsEquivalenceOver r (barToBase (𝟙 _) r (𝟙 _)) f := by
  have h : barToBase (𝟙 (NDelta.{u} 1)) r (𝟙 _) = pullback.fst r (𝟙 _) ≫ r :=
    congrArg (pullback.fst r (𝟙 _) ≫ ·) (Category.comp_id r)
  have : InnerFibration (barToBase (𝟙 (NDelta.{u} 1)) r (𝟙 _)) := h ▸
    ⟨MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) InnerFibration.mem⟩
  refine ⟨inv (pullback.fst r (𝟙 _)), IsIso.inv_hom_id _, ?_, pullback.fst r (𝟙 _), h.symm, ?_, ?_⟩
  · rw [h, IsIso.inv_hom_id_assoc]
  · rw [IsIso.inv_hom_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [IsIso.hom_inv_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- **The elements of a cone** retract onto its apex, and those of its diagram are a bar
construction. -/
theorem exists_coneElements
    (χ : SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u}) :
    ∃ (M T : SSet.{u}) (r : M ⟶ NDelta.{u} 1) (P : pullback r (𝟙 _) ⟶ T) (f : _ ⟶ pullback r (𝟙 _))
      (R : catElements χ ⟶ T),
      IsClassifyingEquivalence
        (SSet.uliftFunctor.{u + 1, u}.map (X := NDelta.{u} 1) (nerveMap (Join.inclLeft _ _)) ≫ χ)
        (barToBase (𝟙 _) r (𝟙 _)) f ∧
      (∀ e, IsCoCartesianEdge (catElements.proj χ) e → T.IsInvertibleEdge (R.app _ e)) ∧
      IsEquivalence (catElements.inclusion χ (nerveEquiv.symm (Join.right 0)) ≫ R) ∧
      AreNaturallyEquivalent (elementsPull CatObj.forget _ χ ≫ R) (f ≫ P) := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  obtain ⟨R, hR, hE⟩ := exists_apexRetraction_of_isTerminal (p := χ)
    (isTerminalRightZero (DeltaN.{u} 1)ᵒᵖ)
  let ψ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u} :=
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.inclLeft _ _)) ≫ χ
  have hp := isCoCartesianFibration_catElementsProj ψ
  have := hp.1
  obtain ⟨f, hf₁, hf⟩ := exists_isEquivalenceOver_barToBase (r := catElements.proj ψ)
  let E : catElements ψ ⟶ _ := elementsPull CatObj.forget _ χ ≫ R
  have := (CatInfty.obj (χ.app _ ⟨nerveEquiv.symm (Join.right 0)⟩)).property
  have e : f ≫ pullback.fst _ _ ≫ E = E :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E) hf₁).trans (Category.id_comp E))
  exact ⟨_, _, _, pullback.fst _ _ ≫ E, f, R, ⟨hf.isCoCartesianFibration hp, hf⟩,
    fun e he ↦ hR e ((isCoCartesianEdge_iff_isTransportEdge _).1 he),
    ⟨this, this, 𝟙 _, hE.symm, hE⟩,
    e.symm ▸ areNaturallyEquivalent_refl _⟩

end InfinityCat
