import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanEdges

/-!
# The largest Kan complex in a quasicategory

By Joyal's theorem the core of a quasicategory is a Kan complex, and it contains every other Kan
complex in the quasicategory.  So the mapping objects of the simplicial category whose nerve is the
infinity-category of infinity-categories are the largest Kan complexes in the infinity-categories of
functors.

## Main results

* `InfinityCat.isGreatest_core`: the core of a quasicategory is the largest Kan complex in it.
* `InfinityCat.CatInfty.eq_nerve_isGreatest`: the infinity-category of infinity-categories by
  largest Kan complexes.
-/

universe u

open CategoryTheory SimplicialCategory SSet

namespace InfinityCat

/-- The core of a quasicategory is the largest Kan complex contained in it. -/
theorem isGreatest_core (X : SSet.{u}) [Quasicategory X] :
    IsGreatest {A : X.Subcomplex | KanComplex (A : SSet.{u})} (core X) :=
  ⟨kanComplex_core_of_innerHorns X, fun A (_ : KanComplex (A : SSet.{u})) => by
    simpa using range_le_core_of_kanComplex A.ι⟩

/-- The infinity-category of infinity-categories is the homotopy coherent nerve of the simplicial
category whose objects are the quasicategories and whose mapping object from `C` to `D` is the
largest Kan complex contained in the infinity-category of functors from `C` to `D`. -/
theorem CatInfty.eq_nerve_isGreatest :
    CatInfty.{u} = SimplicialNerve CatObj.{u} ∧ ∀ C D : CatObj.{u},
      ∃ K : (sHom C.carrier D.carrier).Subcomplex, (C ⟶[SSet.{u}] D) = (K : SSet.{u}) ∧
        IsGreatest {A : (sHom C.carrier D.carrier).Subcomplex | KanComplex (A : SSet.{u})} K :=
  ⟨rfl, fun C D => ⟨CatObj.mappingSpace C D, rfl,
    have : Quasicategory (sHom C.carrier D.carrier) :=
      inferInstanceAs (Quasicategory ((ihom C.carrier).obj D.carrier))
    isGreatest_core _⟩⟩

end InfinityCat
