import Canon.Lemmas.HigherCat.LevelNerve
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Wide subcategories of simplicial categories

The arrows with a property that identities, composites and the operators keep form a simplicial
category.  It has the same chains of arrows, up to homotopy, if a natural path of endomorphisms with
the property leads from the identities to endomorphisms after which all arrows have the property.

## Main definitions

* `HigherCat.wideLevels 𝒞 W`: the simplicial category of these arrows.

## Main results

* `HigherCat.isWeakEquivalence_wideLevelsι`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

/-- Functors to a wide subcategory are equal if they are so as functors to the whole category. -/
theorem CategoryTheory.WideSubcategory.functor_ext {C D : Type*} [Category C] [Category D]
    {P : MorphismProperty D} [P.IsMultiplicative] {F G : C ⥤ WideSubcategory P}
    (h : F ⋙ wideSubcategoryInclusion P = G ⋙ wideSubcategoryInclusion P) : F = G := by
  have hJ (J : C) : F.obj J = G.obj J := WideSubcategory.ext (Functor.congr_obj h J)
  refine Functor.hext hJ fun J K f => ?_
  have key {X X' Y Y' : WideSubcategory P} (hX : X = X') (hY : Y = Y') {a : X ⟶ Y} {b : X' ⟶ Y'}
      (hf : HEq a.hom b.hom) : HEq a b := by
    subst hX hY
    exact heq_of_eq (WideSubcategory.hom_ext _ (eq_of_heq hf))
  exact key (hJ J) (hJ K) (Functor.hcongr_hom h f)

namespace HigherCat

variable (𝒞 : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (W : ∀ L, MorphismProperty (𝒞.obj L))
  [∀ L, (W L).IsMultiplicative] (hW : ∀ {L L'} (α : L ⟶ L') {J K : 𝒞.obj L} (f : J ⟶ K),
    W L f → W L' ((𝒞.map α).toFunctor.map f))

/-- The simplicial category of the arrows with a property. -/
def wideLevels : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj L := Cat.of (WideSubcategory (W L))
  map α := Functor.toCatHom
    { obj := fun J => ⟨(𝒞.map α).toFunctor.obj J.obj⟩
      map := fun f => ⟨(𝒞.map α).toFunctor.map f.hom, hW α f.hom f.property⟩
      map_id := fun J => WideSubcategory.hom_ext _ ((𝒞.map α).toFunctor.map_id J.obj)
      map_comp := fun f g =>
        WideSubcategory.hom_ext _ ((𝒞.map α).toFunctor.map_comp f.hom g.hom) }
  map_id L := Cat.ext (WideSubcategory.functor_ext (congrArg
    (fun F => wideSubcategoryInclusion _ ⋙ Cat.Hom.toFunctor F) (𝒞.map_id L)))
  map_comp α β := Cat.ext (WideSubcategory.functor_ext (congrArg
    (fun F => wideSubcategoryInclusion _ ⋙ Cat.Hom.toFunctor F) (𝒞.map_comp α β)))

/-- The inclusion of the arrows with a property. -/
def wideLevelsι : wideLevels 𝒞 W hW ⟶ 𝒞 where
  app L := (wideSubcategoryInclusion (W L)).toCatHom
  naturality _ _ _ := rfl

variable {𝒞 W}

/-- **The arrows with a property have the same chains as all arrows**, up to weak equivalence, if a
natural path of endomorphisms with the property leads from the identities to endomorphisms after
which all arrows have the property. -/
theorem isWeakEquivalence_wideLevelsι {s : ∀ L, (Δ[1] : SSet.{u}).obj L → ∀ J : 𝒞.obj L, J ⟶ J}
    (hs : ∀ {L L'} (α : L ⟶ L') β J, (𝒞.map α).toFunctor.map (s L β J) =
      s L' ((Δ[1] : SSet.{u}).map α β) ((𝒞.map α).toFunctor.obj J))
    (h₀ : ∀ L J, s L (SSet.stdSimplex.const 1 0 L) J = 𝟙 J) (h : ∀ L β J, W L (s L β J))
    (h₁ : ∀ L {J K : 𝒞.obj L} (f : J ⟶ K), W L (s L (SSet.stdSimplex.const 1 1 L) J ≫ f))
    (N : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((levelNerveMap (wideLevelsι 𝒞 W hW)).app N) := by
  refine isWeakEquivalence_levelNerveMap (wideLevelsι 𝒞 W hW)
    (fun L => ⟨fun J => ⟨J⟩, fun f => ⟨_, h₁ L f⟩⟩) (fun α => ?_)
    (isLevelHomotopic_comp (𝒞 := wideLevels 𝒞 W hW) (s := fun L β J => ⟨s L β J.obj, h L β J.obj⟩)
      (fun α β J => WideSubcategory.hom_ext _ (hs α β J.obj))
        (fun L J => WideSubcategory.hom_ext _ (h₀ L J.obj)) fun _ _ _ _ => rfl)
    (isLevelHomotopic_comp hs h₀ fun _ _ _ _ => rfl) N
  refine Prefunctor.ext (fun _ => rfl) fun J K f => WideSubcategory.hom_ext _ ?_
  exact ((𝒞.map α).toFunctor.map_comp _ _).trans (congrArg (· ≫ _) (hs α _ J))

end HigherCat

end
