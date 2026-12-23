import Canon.Lemmas.HigherCat.HomotopyColimitFinal
import Canon.Lemmas.HigherCat.HomotopyColimitResolution
import Canon.Lemmas.SSet.FilteredContractible
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Canon.Lemmas.CobordismProgram.WeakEquivalenceClasses
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Homotopy colimits of filtered diagrams

The homotopy colimit of a filtered diagram of simplicial sets is weakly equivalent to its colimit.
In each degree the homotopy colimit is the nerve of the category of elements of a filtered diagram
of sets, and the elements of one class in the colimit form a filtered category, whose nerve is
weakly contractible.

## Main results

* `HigherCat.homotopyColimit.isWeakEquivalence_of_isColimit`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet

namespace HigherCat

/-- The nerve of a filtered category is weakly contractible. -/
theorem isWeakEquivalence_nerve_of_isFiltered (C : Type u) [SmallCategory C] [IsFiltered C] :
    IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve C)) :=
  CobordismProgram.isWeakEquivalence_of_sSet (isContractible_of_finite_nullhomotopic
    fun S _ s => exists_homotopy_const_nerve_of_isFiltered S s)

namespace homotopyColimit

variable {J : Type u} [SmallCategory J]

section

variable {P : J ⥤ Type u} (c : Cocone P)

/-- The class of an element of a diagram of sets in a cocone. -/
def classFunctor : P.Elements ⥤ Discrete c.pt where
  obj e := ⟨c.ι.app e.1 e.2⟩
  map {e e'} f := Discrete.eqToHom (by
    rw [← f.2]
    exact (ConcreteCategory.congr_hom (c.w f.1) e.2).symm)

variable {c}

/-- In a filtered diagram of sets the elements of one class in the colimit form a filtered
category. -/
theorem isFiltered_structuredArrow [IsFiltered J] (hc : IsColimit c) (s : Discrete c.pt) :
    IsFiltered (StructuredArrow s (classFunctor c)) where
  cocone_objs X Y := by
    have h : c.ι.app X.right.1 X.right.2 = c.ι.app Y.right.1 Y.right.2 :=
      (Discrete.eq_of_hom X.hom).symm.trans (Discrete.eq_of_hom Y.hom)
    obtain ⟨k, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff P hc).1 h
    let Z : StructuredArrow s (classFunctor c) := StructuredArrow.mk (Y := P.elementsMk k
      (P.map f X.right.2)) (X.hom ≫ (classFunctor c).map ⟨f, rfl⟩)
    exact ⟨Z, StructuredArrow.homMk ⟨f, rfl⟩, StructuredArrow.homMk ⟨g, e.symm⟩, trivial⟩
  cocone_maps X Y f g := by
    let Z : StructuredArrow s (classFunctor c) := StructuredArrow.mk (Y := P.elementsMk _
      (P.map (IsFiltered.coeqHom f.right.1 g.right.1) Y.right.2))
        (Y.hom ≫ (classFunctor c).map ⟨IsFiltered.coeqHom f.right.1 g.right.1, rfl⟩)
    exact ⟨Z, StructuredArrow.homMk ⟨IsFiltered.coeqHom f.right.1 g.right.1, rfl⟩,
      StructuredArrow.hom_ext _ _ (Subtype.ext (IsFiltered.coeq_condition f.right.1 g.right.1))⟩
  nonempty := by
    obtain ⟨j, x, h⟩ := Types.jointly_surjective P hc s.as
    exact ⟨StructuredArrow.mk (Y := P.elementsMk j x) (Discrete.eqToHom h.symm)⟩

/-- The nerve of a discrete category is discrete. -/
def nerveDiscrete (S : Type u) : nerve (Discrete S) ≅ discrete.obj S :=
  NatIso.ofComponents (fun k =>
    { hom := ↾fun x => (x.obj 0).as
      inv := ↾fun s => (Functor.const _).obj ⟨s⟩
      hom_inv_id := by
        ext x i
        exact Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le (n := k.unop.len + 1) i)))
      inv_hom_id := rfl }) fun {k l} θ => by
    ext x
    exact (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le _)))).symm

end

/-- **Filtered colimits of simplicial sets are homotopy colimits**: the map from the homotopy
colimit of a filtered diagram to its colimit is a weak equivalence. -/
theorem isWeakEquivalence_of_isColimit [IsFiltered J] {F : J ⥤ SSet.{u}} {c : Cocone F}
    (hc : IsColimit c) :
    IsWeakEquivalence ((homotopyColimit J).map c.ι ≫ toConst c.pt) := by
  let ck (k : SimplexCategoryᵒᵖ) : Cocone (F.flip.obj k) := ((evaluation _ _).obj k).mapCocone c
  let α : F.flip ⋙ Functor.elementsFunctor ⋙ nerveFunctor ⟶ c.pt ⋙ discrete :=
    { app := fun k => nerveMap (classFunctor (ck k)) ≫ (nerveDiscrete (c.pt.obj k)).hom
      naturality := fun k l θ => by
        ext m x
        exact (ConcreteCategory.congr_hom ((c.ι.app (x.obj 0).1).naturality θ) (x.obj 0).2) }
  exact CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map α fun k =>
    (FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal
      (FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence
        (classFunctor (ck k)) fun s =>
          @isWeakEquivalence_nerve_of_isFiltered _ _ (isFiltered_structuredArrow
            (isColimitOfPreserves ((evaluation _ _).obj k) hc) s))).comp
      (isWeakEquivalence_of_isIso (nerveDiscrete (c.pt.obj k)).hom)

end homotopyColimit

end HigherCat
