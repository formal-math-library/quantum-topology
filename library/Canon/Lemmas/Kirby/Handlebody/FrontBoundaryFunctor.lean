/-
The front boundary functor is determined by the front boundaries of 2-handlebodies.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor

/-!
# The front boundary functor is unique

A functor from 2-handlebodies to relative cobordisms that keeps the genera and sends every
2-handlebody to its front boundary is the front boundary functor `∂`.
-/

open CategoryTheory StatementNotions

namespace Kirby

/-- **Exactly one functor sends 2-handlebodies to their front boundaries**, the functor `∂`. -/
theorem isFrontBoundary_iff_eq_boundaryFunctor {B : HandlebodyCat ⥤ RelativeCobordismCat} :
    IsFrontBoundary B ↔ B = boundaryFunctor.toFunctor := by
  refine ⟨fun ⟨h, hB⟩ => CategoryTheory.Functor.ext h fun X Y f => ?_, ?_⟩
  · have e : B.map f = eqToHom (h X) ≫ (eqToHom (h X).symm ≫ B.map f ≫ eqToHom (h Y)) ≫
        eqToHom (h Y).symm := by simp
    exact e.trans (congrArg (eqToHom (h X) ≫ · ≫ eqToHom (h Y).symm)
      (classBoundary_map_eq (hB X Y f)).symm)
  · rintro rfl
    refine ⟨fun _ => rfl, fun X Y f => ?_⟩
    have e := (Category.id_comp _).trans (Category.comp_id (classBoundary.map f))
    exact e.symm ▸ isFrontBoundary_choose f

end Kirby
