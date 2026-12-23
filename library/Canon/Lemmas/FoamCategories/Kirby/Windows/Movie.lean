/-
Sequences of maps of towers as movies.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow

/-!
# Movies of chain maps

A movie of chain maps along a sequence of towers is one of arrows between numbers of points.

## Main results

* `FoamCat.seqComp_towerObj`: a movie of chain maps as one of arrows between numbers of points.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b : ℕ}

/-- A movie of chain maps as one of arrows between numbers of points. -/
theorem seqComp_towerObj {S : ℕ → List TowerStage} {hS : ∀ t, towerAfter n (S t) = b}
    (f : ∀ t, towerArrow k n (S t) (hS t) ⟶ towerArrow k n (S (t + 1)) (hS (t + 1))) :
    ∀ L, seqComp (X := fun t => towerObj k n (S t) (hS t)) f L =
      seqComp (X := fun t => towerArrow k n (S t) (hS t)) f L
  | 0 => rfl
  | L + 1 => congrArg (· ≫ f L) (seqComp_towerObj f L)

end FoamCat

end
