import Canon.Lemmas.InfinityCat.CatInftyTimes.MemberMaps
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeFunctor
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletionInvariance

/-!
# Free cocompletions of families

If each member of a family of infinity-categories on the left has a free cocompletion among the
presentable infinity-categories on the right, these maps make a free morphism of families.

## Main result

* `InfinityCat.PresentableFamily.isFreeHom_of_members`
-/

universe w u v

open CategoryTheory SimplicialCategory Simplicial SSet
open Supplements (IsFreeCocompletion)

noncomputable section

namespace InfinityCat

/-- Free cocompletions of the members make a free morphism of families. -/
theorem PresentableFamily.isFreeHom_of_members {m : ℕ} {X : Fin m → CatObj.{u}}
    {Y : Fin m → PresentableObj.{w, u}} {j : ∀ i, (X i).carrier ⟶ (Y i).carrier}
    (hj : ∀ i, IsFreeCocompletion.{w} (j i)) : IsFreeHom.{w} (Y := ⟨m, Y⟩)
      (CatFamily.homOfMembers (X := X) (Y := (toCatFamily ⟨m, Y⟩).2) j) := by
  intro (i : Fin m)
  refine (congrArg (fun r => IsFreeCocompletion.{w} r) (CatFamily.operation_homMk
    (Y := toCatFamily ⟨m, Y⟩) _ _ i)).mpr ?_
  exact (IsFreeCocompletion.comp_left_iff (isEquivalence_of_isIso
    (FurtherNotions.CartesianTuples.toMember (X := ⟨X⟩) i))).2 (hj i)

namespace FreeFamily

open PresentableFamily (named toCatFamily)

variable {A J : Type u} {L : A → CatFamily.{u}} {o : J → PresentableObj.{w, u}}
  {c : ∀ x, Fin (L x).card → J} (y : ∀ x i, (L x).member i ⟶ (o (c x i)).carrier)

/-- The morphism of families given by a map out of each member. -/
def homOfMembers (x : A) :
    onLeft L (named o) x ⟶ onRight L (named o) ⟨(L x).card, c x⟩ :=
  ⟨CatFamily.homOfMembers (X := (L x).2) (Y := (toCatFamily (named o ⟨(L x).card, c x⟩)).2) (y x),
    trivial⟩

/-- It is free if the maps are free cocompletions. -/
theorem isFreeHom_homOfMembers (x : A) (hy : ∀ i, IsFreeCocompletion.{w} (y x i)) :
    PresentableFamily.IsFreeHom.{w} (Y := named o ⟨(L x).card, c x⟩) (homOfMembers y x).1 :=
  PresentableFamily.isFreeHom_of_members hy

end FreeFamily

end InfinityCat
