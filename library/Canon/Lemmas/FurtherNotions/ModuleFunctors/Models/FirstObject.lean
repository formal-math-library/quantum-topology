import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Elements
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt

/-!
# The first object of a chain of arrows

The first object of a chain of arrows of a category `C` is a functor of the chain, from the category
of elements of the nerve of `C`.  Its nerve is the first vertex map.

## Main definitions and results

* `FurtherNotions.firstObject C`
* `FurtherNotions.nerveMap_firstObject`
-/

universe u

open CategoryTheory Simplicial Opposite SSet CobordismGeneral.FirstVertex

namespace FurtherNotions

variable (C : Type u) [Category.{0} C]

/-- The first object of a chain of arrows, as a functor. -/
def firstObject : (nerve C).Elements ⥤ C where
  obj c := c.2.obj 0
  map {c c'} f := c.2.map (homOfLE (Fin.zero_le (f.1.unop.toOrderHom 0))) ≫
    eqToHom (congrArg (fun F : ComposableArrows C c'.1.unop.len => F.obj 0) f.2)
  map_id c :=
    (congrArg (· ≫ _) (c.2.map_id (0 : Fin (c.1.unop.len + 1)))).trans (Category.id_comp _)
  map_comp {c c' c''} f g := by
    obtain ⟨l', F'⟩ := c'
    obtain ⟨l'', F''⟩ := c''
    obtain ⟨θ, hθ⟩ := f
    obtain ⟨θ', hθ'⟩ := g
    dsimp only at θ θ' hθ hθ' ⊢
    change (nerve _).map θ c.2 = F' at hθ
    subst hθ
    change (nerve _).map θ' ((nerve _).map θ c.2) = F'' at hθ'
    subst hθ'
    refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (Category.comp_id _).symm
      (Category.comp_id _).symm))
    exact (congrArg c.2.map (Subsingleton.elim _ _)).trans (c.2.map_comp _ _)

/-- The nerve of the functor of first objects is the first vertex map. -/
theorem nerveMap_firstObject : nerveMap (firstObject C) = firstVertex (nerve C) := by
  refine FieldTheoryResults.DefectTriple.nerve_hom_ext_of_edges fun e => ?_
  obtain ⟨c, ⟨l, F⟩, ⟨θ, hθ⟩, rfl⟩ := ComposableArrows.mk₁_surjective e
  dsimp only at θ hθ
  change (nerve _).map θ c.2 = F at hθ
  subst hθ
  refine (nerveMap_app_mk₁ _ _).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ ((Category.id_comp _).trans
    (Category.comp_id _)).symm)
  exact congrArg c.2.map (Subsingleton.elim _ _)

end FurtherNotions
