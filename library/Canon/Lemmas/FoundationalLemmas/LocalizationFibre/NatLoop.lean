import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.SSet.UliftUniverse
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# The monoid of natural numbers over `⟨1⟩`

The monoid of natural numbers is a category with one object, here placed over `⟨1⟩`, with the
class of its identity morphism.

## Main results

* `FoundationalLemmas.LocalizationFibre.natLoopProj`, `IdentityClass`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- The monoid of natural numbers as a category with one object. -/
abbrev NatLoop : Type := SingleObj (Multiplicative ℕ)

/-- The functor to `⟨1⟩`. -/
abbrev natLoopIndex : NatLoop ⥤ FinPointed := (Functor.const NatLoop).obj (FinPointed.of 1)

/-- The nerve of the monoid over `N(Fin∗)`. -/
abbrev natLoopProj : SSet.uliftFunctor.{0}.obj (nerve NatLoop) ⟶ finPointedNerve.{0} :=
  SSet.uliftFunctor.{0}.map (nerveMap natLoopIndex)

/-- The object. -/
abbrev loopPt : NatLoop := SingleObj.star (Multiplicative ℕ)

/-- The morphism of a natural number. -/
abbrev loopHom (k : Multiplicative ℕ) : loopPt ⟶ loopPt := k

/-- The edge of a natural number. -/
abbrev loopEdge (k : Multiplicative ℕ) : (SSet.uliftFunctor.{0}.obj (nerve NatLoop)) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (X₀ := loopPt) (X₁ := loopPt) (loopHom k))

/-- The class of the identity morphism. -/
def IdentityClass (w : (underlyingCategory natLoopProj) _⦋1⦌) : Prop :=
  (underlyingι natLoopProj).app _ w = loopEdge 1

/-- The nerve of the monoid lies over `N(Fin∗)` by an inner fibration. -/
theorem innerFibrations_natLoopProj : innerFibrations natLoopProj :=
  (InfinityCat.quasicategory_iff_innerFibrations
    (ψ := Iso.refl (SSet.uliftFunctor.{0}.obj (nerve NatLoop))) (p := natLoopProj)
    (q := natLoopProj ≫ InfinityCat.nfinIso.inv) (by simp)).1 inferInstance

/-- The monoid has one object, so its nerve has one vertex. -/
theorem subsingleton_natLoop_vertices :
    Subsingleton ((SSet.uliftFunctor.{0}.obj (nerve NatLoop)) _⦋0⦌) :=
  ⟨fun _ _ => ULift.ext _ _ (ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit) _ _))⟩

end FoundationalLemmas.LocalizationFibre
