/-
Framed manifolds over the link as a space and as a singular complex.
-/
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.FurtherTheory.LinkManifold.Spaces
import Canon.Lemmas.InfinityCat.OverObjectsTarget
import Canon.Lemmas.FurtherNotions.OverLink.Proofs.PieceMaps
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# Framed manifolds over the link and singular complexes

Framed manifolds over the link can be taken in the infinity-category of locally compact spaces or
in that of spaces: the singular complex is an equivalence between the two, as it is one on the
spaces of maps from a framed manifold to the link.

## Main definitions and results

* `FurtherTheory.OverLink.toSpacesOver`: the singular complex on framed manifolds over the link.
* `FurtherTheory.OverLink.isEquivalence_toSpacesOver`: it is an equivalence.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite Topology MonoidalCategory
open FactorizationHomology InfinityCat InfinityCat.OperadicNerve
open InfinityCat.SpacesProduct (Kan)
open FurtherTheory.AnimatedEquivalence (push mappingUnit mappingUnit_push
  isWeakEquivalence_mappingUnit)

noncomputable section

namespace FurtherTheory.OverLink

variable {n : ℕ}

/-- The singular complex is a weak homotopy equivalence on the space of maps from a framed manifold
to a locally compact space. -/
theorem isWeakEquivalence_push_singular (P : Piece n) (Y : LCObj) :
    HigherCat.IsWeakEquivalence (push (CoherentNerve.mapOfEnriched singularFunctor)
      (CoherentNerve.mapOfEnriched_vertexOf singularFunctor (lcPoints P))
      (CoherentNerve.mapOfEnriched_vertexOf singularFunctor Y)) := by
  have h : HigherCat.IsWeakEquivalence (singularFunctor.map (lcPoints P) Y) :=
    FurtherNotions.OverLink.isWeakEquivalence_familyMap_piece P Y.space.carrier
  refine (isWeakEquivalence_mappingUnit (lcPoints P) Y).of_comp_left ?_
  rw [mappingUnit_push]
  exact (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map h).comp
    (isWeakEquivalence_mappingUnit _ _)

/-- Every object of the infinity-category of framed manifolds is a framed manifold. -/
theorem exists_toLCNerve_eq (c : (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋0⦌) :
    ∃ P : Piece n, (toLCNerve n).app _ c = CoherentNerve.vertexOf (lcPoints P) := by
  obtain ⟨P, hP⟩ := CoherentNerve.exists_eq_vertexOf ((inv (toFramed n)).app _ c)
  refine ⟨P.down.1, ?_⟩
  change (CoherentNerve.mapOfEnriched (lcPointsFunctor n)).app _ ((inv (toFramed n)).app _ c) = _
  rw [hP]
  exact CoherentNerve.mapOfEnriched_vertexOf (lcPointsFunctor n) P

/-- The singular complex as a functor on the framed manifolds over the link. -/
def toSpacesOver (d n : ℕ) :
    overObjects (toLCNerve n) (CoherentNerve.vertexOf (lcLink d n)) ⟶
      overObjects (points n) (link d n) :=
  overObjects.mapSquare (𝟙 _) (CoherentNerve.mapOfEnriched singularFunctor)
    ((toLCNerve_comp_singular n).trans (Category.id_comp _).symm)
    (mapOfEnriched_singularFunctor_lcLink d n)

/-- The singular complex keeps the framed manifold. -/
theorem toSpacesOver_comp_base (d n : ℕ) :
    toSpacesOver d n ≫ overObjects.base _ _ = overObjects.base _ _ := by
  rw [toSpacesOver, overObjects.mapSquare, overObjects.mk_base, Category.comp_id]

/-- **Locally compact spaces or singular complexes.**  The framed manifolds over the link as a
locally compact space are those over its singular complex, up to equivalence. -/
theorem isEquivalence_toSpacesOver (d n : ℕ) : IsEquivalence (toSpacesOver d n) := by
  have : ∀ a b : EmbClass.Obj.{1} (EmbClass.all n), SSet.KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : ∀ a b : LCObj, SSet.KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : SSet.Quasicategory (underlying (FrOp.proj.{1} n) : SSet.{1}) :=
    quasicategory_of_iso (asIso (toFramed n))
  have : SSet.Quasicategory LCNerve := CoherentNerve.quasicategory_simplicialNerve
  refine overObjects.isEquivalence_mapSquare _ _ fun c hc => ?_
  obtain ⟨P, hP⟩ := exists_toLCNerve_eq c
  have key : ∀ {a : LCNerve _⦋0⦌} {a' : SSet.infinityCategoryOfSpaces.{0} _⦋0⦌}
      (_ : a = CoherentNerve.vertexOf (lcPoints P))
      (ha : (CoherentNerve.mapOfEnriched singularFunctor).app _ a = a'),
        HigherCat.IsWeakEquivalence (push (CoherentNerve.mapOfEnriched singularFunctor) ha
          (mapOfEnriched_singularFunctor_lcLink d n)) := by
    rintro _ a' rfl ha
    obtain rfl := (CoherentNerve.mapOfEnriched_vertexOf singularFunctor (lcPoints P)).symm.trans ha
    exact isWeakEquivalence_push_singular P (lcLink d n)
  exact key hP hc

end FurtherTheory.OverLink
