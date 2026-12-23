/-
Restriction of representations preserves colimits.
-/
import Canon.Lemmas.Links2.GroupFunctor.Colimits
import Canon.Published2.GroupFunctor.Restrict
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Restriction of representations and colimits

Colimits of representations are computed on the modules, which restriction along a morphism of
group functors does not change.
-/

universe u

open CategoryTheory Limits

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The category of representations of a group functor has all small colimits. -/
instance hasColimits : HasColimits (Rep G) :=
  hasColimits_of_hasColimits_createsColimits (forget G)

/-- Restriction along a morphism of group functors preserves colimits. -/
instance preservesColimits_restrict (α : H ⟶ G) : PreservesColimits (restrict α) :=
  have : PreservesColimits (restrict α ⋙ forget H) :=
    inferInstanceAs (PreservesColimits (forget G))
  preservesColimits_of_reflects_of_preserves (restrict α) (forget H)

end Published2.GroupFunctor.Rep
