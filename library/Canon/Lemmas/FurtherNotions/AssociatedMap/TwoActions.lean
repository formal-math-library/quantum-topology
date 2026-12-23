import Canon.Lemmas.FurtherNotions.AssociatedMap.ActionEnds
import Canon.Lemmas.FurtherNotions.BimoduleTuples.LevelTriples

/-!
# Strict actions and two maps with one source

Let a functor on the indices with two levels act on the source and on the targets of two maps.  Then
one equivalence of its first end with the source turns both maps into the maps between the ends.

## Main results

* `FurtherNotions.AssociatedMap.exists_isMapOfEnds_of_strictActions`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.LeftStraighten FurtherTheory FurtherNotions.BimoduleTuples

noncomputable section

namespace FurtherNotions.AssociatedMap

variable {I : Type u} [Category.{0} I] {G : (I × Fin 2) × Fin 2 ⥤ CatObj.{u}} {X Y Y' : SSet.{u}}
  {p : X ⟶ (nerve I : SSet.{u})} {q : Y ⟶ (nerve I : SSet.{u})} {q' : Y' ⟶ (nerve I : SSet.{u})}
  {r : X ⟶ Y} {r' : X ⟶ Y'}

/-- The first edge of the square of levels. -/
abbrev firstEdge (I : Type u) [Category.{0} I] : I × Fin 2 ⥤ (I × Fin 2) × Fin 2 :=
  CategoryTheory.Prod.sectL (I × Fin 2) (0 : Fin 2)

/-- **Two maps with one source.**  Let the diagram `D` be that of a functor `G` on the square of
levels, whose values act on the source and on the targets of `r` and `r'`, compatibly with these.
Then one equivalence of the elements of the first end with the source turns `r` and `r'` into the
maps between the ends of `D` along the first edge and along the diagonal. -/
theorem exists_isMapOfEnds_of_strictActions (τ₀ : StrictAction (level (firstEdge I ⋙ G) 0) p)
    (τ₁ : StrictAction (level (firstEdge I ⋙ G) 1) q)
    (τ₂ : StrictAction (level (diagonal I ⋙ G) 1) q') (hr : r ≫ q = p) (hr' : r' ≫ q' = p)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration q')
    (hrc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (r.app _ e))
    (hrc' : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q' (r'.app _ e))
    (hτ : ∀ i : I, (show (G.obj ((i, 0), 0)).carrier ⟶ (G.obj ((i, 1), 0)).carrier from
      (firstEdge I ⋙ G).map (raise i)) ▷ nerve (Under i) ≫ τ₁.act i = τ₀.act i ≫ r)
    (hτ' : ∀ i : I, (show (G.obj ((i, 0), 0)).carrier ⟶ (G.obj ((i, 1), 1)).carrier from
      (diagonal I ⋙ G).map (raise i)) ▷ nerve (Under i) ≫ τ₂.act i = τ₀.act i ≫ r')
    {D : SSet.uliftFunctor.{u + 1, u}.obj (nerve ((I × Fin 2) × Fin 2) : SSet.{u}) ⟶ CatInfty.{u}}
    (hD : AreNaturallyEquivalent D (strictDiagram G))
    {φ : SSet.uliftFunctor.{u + 1, u}.obj (nerve I : SSet.{u}) ⟶ CatInfty.{u}}
    {χ χ' : SSet.uliftFunctor.{u + 1, u}.obj (nerve I ⊗ Δ[1] : SSet.{u}) ⟶ CatInfty.{u}}
    (hχ : χ = SSet.uliftFunctor.{u + 1, u}.map
      (KanExtension.timesJoin I 1 ≫ nerveMap (firstEdge I)) ≫ D)
    (hχ' : χ' = SSet.uliftFunctor.{u + 1, u}.map
      (KanExtension.timesJoin I 1 ≫ nerveMap (diagonal I)) ≫ D)
    (hφ : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ)
    (hφ' : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ') :
    ∃ c : catElements φ ⟶ X, IsClassifyingEquivalence φ p c ∧
      IsMapOfEnds (catElements.proj χ) (firstPart hφ) q (c ≫ r) ∧
      IsMapOfEnds (catElements.proj χ') (firstPart hφ') q' (c ≫ r') := by
  subst hχ hχ' hφ
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have := hp.1
  obtain ⟨b, hb⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hD.symm
  let j : I ⥤ (I × Fin 2) × Fin 2 := CategoryTheory.Prod.sectL I (0 : Fin 2) ⋙ firstEdge I
  obtain ⟨b₀, hb₀, hb₀'⟩ := hb.exists_baseChange (isCoCartesianFibration_catElementsProj _)
    (isCoCartesianFibration_catElementsProj _)
    (isPullback_elementsPull CatObj.forget (nerveMap j) D)
    (isPullback_elementsPull CatObj.forget (nerveMap j) (strictDiagram G))
  have h := τ₀.isClassifyingEquivalence_toFibration hp
  exact ⟨b₀ ≫ τ₀.toFibration, ⟨hp, hb₀'.comp h.2 (isCoCartesianFibration_catElementsProj _)⟩,
    isMapOfEnds_of_strictAction (φ := firstEdge I) (τ₁ := τ₁) hτ hq hp hr hrc hb hb₀'.1 hb₀,
    isMapOfEnds_of_strictAction (φ := diagonal I) (τ₁ := τ₂) hτ' hq' hp hr' hrc' hb hb₀'.1 hb₀⟩

end FurtherNotions.AssociatedMap

end
