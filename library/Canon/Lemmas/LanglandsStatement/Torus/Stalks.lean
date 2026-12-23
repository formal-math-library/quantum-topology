/-
The Satake category of a torus as a category of families of stalks.
-/
import Canon.LanglandsStatement.Satake.Torus

/-!
# Stalks on the Satake category of a torus

Taking stalks identifies the Satake category of a torus, with convolution, with the families of
finite-dimensional vector spaces indexed by the rational points of `Gr_T` that vanish at all but
finitely many points, with the graded tensor product.  The condition on the arc group is empty,
the loop group being commutative.  A delta module goes to a family concentrated at its point.

## Main results

* `LanglandsStatement.isTorusSatakeFamily_iff`: the condition on a family.
* `LanglandsStatement.TorusSatakeCat.essImage_stalks`: the families that occur.
* `LanglandsStatement.TorusSatakeCat.stalksDeltaIso`: the stalks of a delta module.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits

namespace LanglandsStatement

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A family is that of the stalks of an object of the Satake category as soon as its members are
finite-dimensional and almost all zero. -/
theorem isTorusSatakeFamily_iff
    (A : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)) :
    IsTorusSatakeFamily A ↔
      (∀ y, Module.Finite k (A y)) ∧ {y | Nontrivial (A y)}.Finite :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun y _ g => arc_smul_eq g y⟩⟩

instance : (familyEquivalence k M).inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (familyEquivalence k M)).inverse.Monoidal

namespace TorusSatakeCat

instance : (stalks (k := k) (M := M)).Monoidal :=
  inferInstanceAs ((familyEquivalence k M).inverse ⋙ (IsTorusSatakeFamily (k := k) (M := M)).ι).Monoidal

instance : (stalks (k := k) (M := M)).Full :=
  inferInstanceAs ((familyEquivalence k M).inverse ⋙ (IsTorusSatakeFamily (k := k) (M := M)).ι).Full

instance : (stalks (k := k) (M := M)).Faithful :=
  inferInstanceAs ((familyEquivalence k M).inverse ⋙ (IsTorusSatakeFamily (k := k) (M := M)).ι).Faithful

/-- The families of stalks are the finite families of finite-dimensional spaces. -/
theorem essImage_stalks :
    (stalks (k := k) (M := M)).essImage = IsTorusSatakeFamily (k := k) (M := M) := by
  ext A
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    exact (IsTorusSatakeFamily (k := k) (M := M)).prop_of_iso e ((familyEquivalence k M).inverse.obj F).property
  · exact fun h => ⟨(familyEquivalence k M).functor.obj ⟨A, h⟩,
      ⟨(IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso ((familyEquivalence k M).unitIso.app ⟨A, h⟩).symm⟩⟩

/-- The stalks of the delta module at a point are the ground field at that point and zero
elsewhere. -/
def stalksDeltaIso (y : TorusGrassmannianPoints k M) :
    (stalks (k := k) (M := M)).obj (delta y) ≅
      (GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k)) :=
  (IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso ((familyEquivalence k M).unitIso.app
    ⟨_, isTorusSatakeFamily_single y⟩).symm

end TorusSatakeCat

end LanglandsStatement
