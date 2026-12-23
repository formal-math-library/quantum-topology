import Canon.InfinityCat.RightComplete.Completion
import Mathlib.Order.WithBot

/-!
# Towers of covers with a last term

The covers of an object of a stable infinity-category with a t-structure make up a tower on the
integers with a greatest element adjoined, whose term there is the object.

## Main definitions

* `InfinityCat.coverTowers C P Q`: the towers of covers with a last term.
* `InfinityCat.integersToTop`: the inclusion of the integers, along which the last term is
  forgotten.
-/

universe u

open CategoryTheory MonoidalClosed SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The towers with a last term: functors on the integers with a greatest element `⊤` adjoined,
whose terms make up a tower of the right completion and exhibit themselves as the covers of the
term at `⊤`. -/
def coverTowers (C : SSet.{u}) (P Q : Set (C _⦋0⦌)) :
    ((ihom (nerve (ULift.{u} (WithTop ℤ)))).obj C).Subcomplex :=
  fullSubcomplex _ {G |
    (∀ (k l : ℤ) (h : k ≤ l), IsTruncationEdge C P Q k
      (orderEdge (show ULift.up.{u} (k : WithTop ℤ) ≤ ULift.up.{u} (l : WithTop ℤ) from
        WithTop.coe_le_coe.2 h) ≫ homOfVertex G)) ∧
    ∀ k : ℤ, IsTruncationEdge C P Q k
      (orderEdge (show ULift.up.{u} (k : WithTop ℤ) ≤ ULift.up.{u} ⊤ from le_top) ≫ homOfVertex G)}

/-- The inclusion of the integers into the integers with a greatest element adjoined. -/
def integersToTop : nerve (ULift.{u} ℤ) ⟶ nerve (ULift.{u} (WithTop ℤ)) :=
  nerveMap ((show Monotone fun k : ULift.{u} ℤ => ULift.up.{u} (k.down : WithTop ℤ) from
    fun _ _ h => ULift.up_le.2 (WithTop.coe_le_coe.2 h)).functor)

end InfinityCat

end
