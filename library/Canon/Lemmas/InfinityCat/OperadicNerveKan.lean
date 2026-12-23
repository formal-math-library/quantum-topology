/-
The operadic nerve of a topological category is a quasicategory.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The operadic nerve is a quasicategory

The mapping objects of the simplicial category of finite families of objects of a topological
category are singular simplicial sets of spaces of morphisms, hence Kan complexes
(`OperadicNerve.Fam.kanComplex_sHom`).  So its coherent nerve, the operadic nerve, is a
quasicategory (`OperadicNerve.quasicategory`).
-/

universe u

open CategoryTheory Simplicial SimplicialCategory SSet

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

variable {U hC} in
/-- The mapping objects of the simplicial category of finite families are Kan complexes: they
are singular simplicial sets of topological spaces. -/
instance Fam.kanComplex_sHom (X Y : Fam U hC) : KanComplex (sHom X Y) :=
  TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))

/-- The operadic nerve is a quasicategory: it is the coherent nerve of a simplicial category
whose mapping objects are Kan complexes. -/
instance quasicategory : Quasicategory (OperadicNerve U hC) :=
  inferInstanceAs (Quasicategory (SimplicialNerve (Fam U hC)))

end OperadicNerve

end InfinityCat
