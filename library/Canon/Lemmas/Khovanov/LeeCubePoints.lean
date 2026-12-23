/-
Lee's incidence matrix of a cube of resolutions does not depend on the set of points.
-/
import Canon.Lemmas.Khovanov.LeeCube

/-!
# Change of the points of a cube of resolutions

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`.  The incidence matrix of an abstract cube of
resolutions uses the points of the diagram only to compare circles, so it is unchanged when the
set of points is replaced by a set that maps onto it:

* `KhovanovB.LeeCube.leeMatrix_comp`: Lee's incidence matrix for the points `X'`, through a
  surjection `π : X' → X`, is the matrix for the points `X`;
* `KhovanovB.CubeCommutes.MergeOrSplit.comp`: merges and splits pull back along any map of points.
-/

namespace KhovanovB

namespace CubeCommutes

variable {X X' A B : Type*}

/-- A merge of two circles, read on another set of points. -/
theorem Refines.comp {f : X → A} {g : X → B} (π : X' → X) {p q : X'}
    (h : Refines f g (π p) (π q)) : Refines (fun z => f (π z)) (fun z => g (π z)) p q :=
  ⟨h.1, h.2.1, fun u v => h.2.2 (π u) (π v)⟩

/-- A merge or a split, read on another set of points. -/
theorem MergeOrSplit.comp {f : X → A} {g : X → B} (π : X' → X) {p q : X'}
    (h : MergeOrSplit f g (π p) (π q)) :
    MergeOrSplit (fun z => f (π z)) (fun z => g (π z)) p q :=
  h.imp (Refines.comp π) (Refines.comp π)

end CubeCommutes

namespace LeeCube

open Finset CubeCommutes

variable {n : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

omit [∀ s, Fintype (Circ s)] in
/-- Lee's incidence matrix of a cube of resolutions is unchanged when the points of the diagram
are replaced by a set that maps onto them. -/
theorem leeMatrix_comp (circleOf : ∀ s, X → Circ s) (π : X' → X) (hπ : Function.Surjective π)
    (p q : Fin n → X') :
    leeMatrix (fun s z => circleOf s (π z)) p q =
      leeMatrix circleOf (fun c => π (p c)) (fun c => π (q c)) := by
  funext x y
  unfold leeMatrix cubeIncidence
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : (∀ z : X', circleOf x.1 (π z) ≠ circleOf x.1 (π (p c)) →
        circleOf x.1 (π z) ≠ circleOf x.1 (π (q c)) →
        y.2 (circleOf y.1 (π z)) = x.2 (circleOf x.1 (π z))) ↔
      ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (π (p c)) →
        circleOf x.1 z ≠ circleOf x.1 (π (q c)) → y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) :=
    (hπ.forall (p := fun z => circleOf x.1 z ≠ circleOf x.1 (π (p c)) →
        circleOf x.1 z ≠ circleOf x.1 (π (q c)) →
        y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z))).symm
  simp only [hiff]

end LeeCube

end KhovanovB
