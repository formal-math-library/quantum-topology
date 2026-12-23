import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Zero objects of coherent nerves

An object with exactly one map to and from every object, in every dimension, is a zero object of
the coherent nerve.

## Main results

* `CoherentNerve.isZeroVertex_of_unique`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A vertex at an object with one map to and from every object, in every dimension, is a zero
object of the coherent nerve. -/
theorem isZeroVertex_of_unique [Quasicategory (SimplicialNerve C)] {m : C}
    (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Unique ((sHom m y).obj d))
    (ht : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Unique ((sHom y m).obj d))
    (x : (SimplicialNerve C) _⦋0⦌) (hx : EnrichedFunctor.obj x ⟨0⟩ = m) :
    IsZeroVertex (SimplicialNerve C) x := by
  have : Quasicategory (SimplicialNerve C).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (SimplicialNerve Cᵒᵖ) :=
    quasicategory_of_iso (opNerveIso C).symm
  refine ⟨(isStronglyInitial_of_initial m hi x hx).isHomInitial, ?_⟩
  rw [isHomTerminal_iff_isHomInitial_op]
  let x' : (SimplicialNerve Cᵒᵖ) _⦋0⦌ := (opNerveIso C).inv.app _ (opObjEquiv.symm x)
  have h := (isStronglyInitial_of_initial (op m) (fun y d => ht y.unop d) x'
    (congrArg op hx)).isHomInitial
  have e := isHomInitial_map_of_iso (opNerveIso C) h
  rwa [show (opNerveIso C).hom.app _ x' = opObjEquiv.symm x from
    (opNerveIso C).inv_hom_id_app_apply _ _] at e

end CoherentNerve
