import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The identity of a complete fold Segal space is a completion

Every object of an uple simplicial space is equivalent to itself, so the identity map is a
Dwyer–Kan equivalence, and the identity of a complete fold Segal space exhibits it as its own
completion.

## Main results

* `HigherCat.isEquivalentObj_self`: every object is equivalent to itself.
* `HigherCat.isDwyerKanEquivalence_id_hom`: the identity is a Dwyer–Kan equivalence.
* `HigherCat.isCompletion_id_hom`: the identity of a complete fold Segal space is a completion.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- Every object is equivalent to itself: the identity arrow is its own inverse. -/
theorem isEquivalentObj_self : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj),
    IsEquivalentObj X x x
  | 0, _, _ => rfl
  | _ + 1, X, x =>
    ⟨Quot.mk _ (X.idHom x), Quot.mk _ (X.idHom x),
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩,
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩⟩

/-- The identity map of an uple simplicial space is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_id_hom : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n),
    IsDwyerKanEquivalence (𝟙 X)
  | 0, X => isWeakEquivalence_of_isIso ((𝟙 X : X ⟶ X).app (op (zeroIndex 0)))
  | _ + 1, _ => ⟨fun y => ⟨y, isEquivalentObj_self _ _⟩, fun x x' => by
      rw [homSpaceMap_id]
      exact isDwyerKanEquivalence_id_hom _⟩

/-- The identity of a complete fold Segal space exhibits it as its own completion. -/
theorem isCompletion_id_hom {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) : IsCompletion (𝟙 X) :=
  ⟨h.1, h, isDwyerKanEquivalence_id_hom X⟩

end HigherCat
