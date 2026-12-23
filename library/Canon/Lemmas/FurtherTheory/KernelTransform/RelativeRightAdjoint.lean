import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy

/-!
# Uniqueness of right adjoints relative to a base

Two functors over a base with the same left adjoint relative to the base are naturally equivalent
over the base: the unit of one adjunction followed by the counit of the other is a transformation
over the base whose components are the isomorphisms between right adjoints on homotopy categories.

## Main results

* `FurtherTheory.areNaturallyEquivalentOver_of_isRelativeLeftAdjoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HoCat

namespace FurtherTheory

variable {C D : SSet.QCat.{u}} {S : SSet.{u}} [Quasicategory S] {p : C.obj ⟶ S} {q : D.obj ⟶ S}
  {F : C ⟶ D} {G G' : D ⟶ C}

/-- **Right adjoints relative to a base are unique** up to natural equivalence over the base. -/
theorem areNaturallyEquivalentOver_of_isRelativeLeftAdjoint [InnerFibration p]
    [InnerFibration q] (h : IsRelativeLeftAdjoint p q G F) (h' : IsRelativeLeftAdjoint p q G' F) :
    AreNaturallyEquivalentOver p G.hom G'.hom := by
  obtain ⟨rfl, hF, adj₀, hη₀⟩ := h
  obtain ⟨hG', -, adj', hη'⟩ := h'
  obtain ⟨adj, -, ⟨-, -, -, hε, -⟩, -⟩ := exists_adjunction_isOver_of_unit hF adj₀ hη₀
  let a : D.obj ⊗ Δ[1] ⟶ C.obj := G.hom ▷ Δ[1] ≫ adj'.unit
  let b : D.obj ⊗ Δ[1] ⟶ C.obj := adj.counit ≫ G'.hom
  have a₀ : ι₀ ≫ a = G.hom := by
    rw [ι₀_comp_assoc, adj'.ι₀_unit, Category.comp_id]
  have a₁ : ι₁ ≫ a = (G ≫ F ≫ G').hom := by
    rw [ι₁_comp_assoc, adj'.ι₁_unit]
    rfl
  have b₀ : ι₀ ≫ b = (G ≫ F ≫ G').hom := by
    rw [← Category.assoc, adj.ι₀_counit, Category.assoc]
    rfl
  have b₁ : ι₁ ≫ b = G'.hom := by
    rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]
  have ha : a ≫ p = fst _ _ ≫ G.hom ≫ p := by
    rw [Category.assoc, hη', whiskerRight_fst_assoc]
  have hb : b ≫ p = fst _ _ ≫ G.hom ≫ p := by
    rw [Category.assoc, hG', hε]
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_prism_over (q := p) a b (a₁.trans b₀.symm)
    (fst _ _ ≫ G.hom ≫ p) (by rw [whiskerLeft_fst_assoc, ha]) (by rw [whiskerLeft_fst_assoc, hb])
  let c : D.obj ⊗ Δ[1] ⟶ C.obj := D.obj ◁ stdSimplex.δ (1 : Fin 3) ≫ σ
  have c₀ : ι₀ ≫ c = G.hom := by
    rw [← a₀, ← h₂]
    simp only [c, ← Category.assoc, ι₀, lift_whiskerLeft, const_comp]
    refine congrArg (fun x => lift (𝟙 D.obj) (SSet.const x) ≫ σ) ?_
    exact SSet.stdSimplex.ext _ _ fun i => rfl
  have c₁ : ι₁ ≫ c = G'.hom := by
    rw [← b₁, ← h₀]
    simp only [c, ← Category.assoc, ι₁, lift_whiskerLeft, const_comp]
    refine congrArg (fun x => lift (𝟙 D.obj) (SSet.const x) ≫ σ) ?_
    exact SSet.stdSimplex.ext _ _ fun i => rfl
  refine areNaturallyEquivalentOver_of_transformation c c₀ c₁
    (by rw [Category.assoc, hσ, whiskerLeft_fst_assoc])
    ((TwoCells.isInvertibleTransformation_iff_isIso (f := G) (g := G') c c₀ c₁).2 fun k => ?_)
  have key := component_trans (f := G) (g := G ≫ F ≫ G') (j := G') (a₀ := a₀) (a₁ := a₁)
    (b₀ := b₀) (b₁ := b₁) (c₀ := c₀) (c₁ := c₁) h₂ h₀ rfl k
  have huniq : (CategoryTheory.Adjunction.rightAdjointUniq adj.homotopyCategoryAdjunction
      adj'.homotopyCategoryAdjunction).hom.app (Truncated.HomotopyCategory.mk k) =
        adj'.homotopyCategoryAdjunction.unit.app
            ((functor G).obj (Truncated.HomotopyCategory.mk k)) ≫
          (functor G').map (adj.homotopyCategoryAdjunction.counit.app
            (Truncated.HomotopyCategory.mk k)) := by
    simp [CategoryTheory.Adjunction.rightAdjointUniq, conjugateEquiv_apply_app]
  have hc : component c c₀ c₁ k = (CategoryTheory.Adjunction.rightAdjointUniq
      adj.homotopyCategoryAdjunction adj'.homotopyCategoryAdjunction).hom.app
        (Truncated.HomotopyCategory.mk k) := by
    rw [← key, huniq]
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (component_whiskerRight adj'.unit G.hom k))
    · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (component_comp_map adj.counit G'.hom k))
  change IsIso (component c c₀ c₁ k)
  rw [hc]
  exact ((CategoryTheory.Adjunction.rightAdjointUniq adj.homotopyCategoryAdjunction
    adj'.homotopyCategoryAdjunction).app (Truncated.HomotopyCategory.mk k)).isIso_hom

end FurtherTheory
