import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Simplicial functors from universal morphisms

Let `G` be a simplicial functor and `G X ⟶ Q X` a morphism for every object `X`, such that morphisms
to the objects `Q Y` extend uniquely along it, in every simplicial degree.  Then the objects `Q X`
are the values of a simplicial functor, and the morphisms are natural.

## Main results

* `CoherentNerve.exists_isNatural_of_bijective`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- **Simplicial functors from universal morphisms.** Let `u X : G X ⟶ Q X` be morphisms out of the
values of a simplicial functor such that composition with `u X` is bijective on the simplices of the
mapping objects to `Q Y` whenever there is a simplex of maps from `X` to `Y`.  Then the `Q X` are
the values of a simplicial functor for which the morphisms `u X` are natural. -/
theorem exists_isNatural_of_bijective (G : EnrichedFunctor SSet.{v} C D) (Q : C → D)
    (u : ∀ X, G.obj X ⟶ Q X)
    (h : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ), Nonempty ((sHom X Y).obj d) →
      Function.Bijective fun t : (sHom (Q X) (Q Y)).obj d => sComp (constSimplex (u X) d) t) :
    ∃ (P : EnrichedFunctor SSet.{v} C D) (η : ∀ X, G.obj X ⟶ P.obj X), IsNatural η ∧
      ∀ X, (⟨P.obj X, η X⟩ : Σ Z, G.obj X ⟶ Z) = ⟨Q X, u X⟩ := by
  have h' : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ) (x : (sHom X Y).obj d),
      ∃ t : (sHom (Q X) (Q Y)).obj d,
        sComp (constSimplex (u X) d) t = sComp ((G.map X Y).app d x) (constSimplex (u Y) d) :=
    fun X Y d x => (h X Y d ⟨x⟩).2 _
  choose m hm using h'
  have hu : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ) (x : (sHom X Y).obj d)
      (t : (sHom (Q X) (Q Y)).obj d), sComp (constSimplex (u X) d) t =
        sComp ((G.map X Y).app d x) (constSimplex (u Y) d) → m X Y d x = t := fun X Y d x t ht =>
    (h X Y d ⟨x⟩).1 ((hm X Y d x).trans ht.symm)
  refine ⟨{ obj := Q
            map := fun X Y =>
              { app := fun d => ↾fun x => m X Y d x
                naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun x =>
                  hu X Y d' _ _ ?_ }
            map_id := fun X => ?_
            map_comp := fun X Y Z => ?_ }, u, hm, fun _ => rfl⟩
  · change sComp _ ((sHom (Q X) (Q Y)).map θ (m X Y d x)) =
      sComp ((G.map X Y).app d' ((sHom X Y).map θ x)) _
    rw [← map_constSimplex (u X) θ, ← sComp_map, hm, sComp_map, map_constSimplex,
      NatTrans.naturality_apply]
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    refine hu X X d (sId X d) (sId (Q X) d) ?_
    rw [sComp_id, show (G.map X X).app d (sId X d) = sId (G.obj X) d from
      congrArg (fun φ => φ.app d PUnit.unit) (G.map_id X), sId_comp]
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    refine hu X Z d (sComp x y) (sComp (m X Y d x) (m Y Z d y)) ?_
    rw [← sComp_assoc, hm, sComp_assoc, hm, ← sComp_assoc]
    exact congrArg (fun z => sComp z _) (map_app_sComp G x y).symm

end CoherentNerve
