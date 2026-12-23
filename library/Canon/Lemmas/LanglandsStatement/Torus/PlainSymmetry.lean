/-
The plain symmetry on the Satake category of a torus.
-/
import Canon.Lemmas.LanglandsStatement.Torus.GradedVecEquivalence

/-!
# The plain symmetry on the Satake category of a torus

The exchange `v ⊗ w ↦ w ⊗ v` of stalks, without signs, is a symmetry of the Satake category of a
torus for convolution.  For it the stalks and the equivalence with graded vector spaces are
braided.

## Main definitions

* `LanglandsStatement.TorusSatakeCat.plainSymmetric`: the symmetric category.
* `LanglandsStatement.TorusSatakeCat.stalksBraided`: the stalks respect it.
* `LanglandsStatement.TorusSatakeCat.toGradedVecBraided`: so does the equivalence with graded
  vector spaces.
-/

noncomputable section

-- the commutative monoid of points of `Gr_T` needs nested instance searches
set_option maxSynthPendingDepth 4

universe u

open CategoryTheory MonoidalCategory Limits

namespace LanglandsStatement.TorusSatakeCat

open scoped Classical
open Functor.LaxMonoidal Functor.Monoidal

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The Satake category of a torus with the exchange of the stalks. -/
@[implicit_reducible]
def plainSymmetric : SymmetricCategory (TorusSatakeCat k M) :=
  SymmetricCategory.ofFullyFaithful
    (D := GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)) (stalks (k := k) (M := M))

/-- The exchange of two objects is the exchange of their stalks. -/
theorem stalks_map_plainBraiding (A B : TorusSatakeCat k M) :
    letI := plainSymmetric k M
    μ (stalks (k := k) (M := M)) A B ≫ (stalks (k := k) (M := M)).map (β_ A B).hom =
      (β_ ((stalks (k := k) (M := M)).obj A : GradedObject (TorusGrassmannianPoints k M)
          (ModuleCat.{u} k)) ((stalks (k := k) (M := M)).obj B)).hom ≫
        μ (stalks (k := k) (M := M)) B A := by
  simp +instances [plainSymmetric, SymmetricCategory.ofFullyFaithful,
    SymmetricCategory.ofFaithful, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful]

set_option maxHeartbeats 1600000 in
/-- The stalks respect the exchange. -/
@[implicit_reducible]
def stalksBraided :
    letI := plainSymmetric k M
    (stalks (k := k) (M := M)).Braided :=
  letI := plainSymmetric k M
  { braided := fun A B => stalks_map_plainBraiding k M A B }

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The stalks at the points `t^λ` respect the exchange. -/
@[implicit_reducible]
def cocharacterStalksBraided :
    letI := plainSymmetric k M
    (cocharacterStalks (k := k) (M := M)).Braided :=
  letI := plainSymmetric k M
  letI := stalksBraided k M
  letI : (GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M) :
      GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k) ⥤
        GradedObject (M →+ ℤ) (ModuleCat.{u} k)).Braided :=
    GradedObject.reindexBraided (k := k) (I := M →+ ℤ) (J := TorusGrassmannianPoints k M)
      (cocharacterEquiv k M)
  inferInstanceAs (stalks (k := k) (M := M) ⋙
    GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M)).Braided

/-- The equivalence with graded vector spaces respects the exchange. -/
@[implicit_reducible]
def toGradedVecBraided :
    letI := plainSymmetric k M
    (toGradedVec (k := k) (M := M)).Braided :=
  letI := plainSymmetric k M
  letI := cocharacterStalksBraided k M
  { braided := fun A B => ObjectProperty.hom_ext _
      (Functor.LaxBraided.braided (F := cocharacterStalks (k := k) (M := M)) A B) }

end LanglandsStatement.TorusSatakeCat
