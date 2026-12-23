/-
The skein triple at a letter of a closed braid.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.FurtherProofs.RationalSurgery.Braid.ClosureDiagram.Letter
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.ResolveInduced
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SkeinTriples

/-!
# The skein triple at a letter of a closed braid

Let `u` and `t` be braid words on `n` strands and `(i, b)` a letter. In the closure diagram of
the word `u ++ (i, b) :: t`, changing the crossing of the letter `(i, b)` gives the closure
diagram of `u ++ (i, !b) :: t`, and smoothing it along the two strands, so that each of them
passes straight down, gives the closure diagram of `u ++ t`
(`Braid.isIsoVia_crossingChange_mid`, `Braid.isIsoVia_resolve_mid`). Here the relabellings are
shown to carry the directions of the strands along the braid. Hence the closure diagrams of
`u ++ (i, true) :: t`, `u ++ (i, false) :: t` and `u ++ t` are, up to relabelling, the three
diagrams of a skein triple.

## Main results

* `Braid.isoCarrying_crossingChange_mid`: the crossing change of a letter, with directions.
* `Braid.orientedState_midLetter`: the smoothing along the strands is the one that respects the
  directions.
* `Braid.isoCarrying_resolve_mid`: the smoothing of a letter along the strands, with directions.
* `Braid.exists_isSkeinTriple_closureDiagram_mid`: the skein triple of planar diagrams at any
  letter of the word.
-/

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid
open FurtherProofs.RationalSurgery
open _root_.Diagram FurtherProofs.RationalSurgery.Diagram

variable {n : ℕ}

/-- The closure diagram of `u ++ (i, b) :: t` with the crossing of the letter `(i, b)` changed
and the closure diagram of `u ++ (i, !b) :: t` differ by a relabelling that carries the
directions of the strands along the braid. -/
theorem isoCarrying_crossingChange_mid (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))
    (b : Bool) :
    PD.IsoCarrying ((closureDiagram (u ++ (i, b) :: t)).crossingChange (midLetter u (i, b) t))
      (closureDiagram (u ++ (i, !b) :: t))
      ((closureOrientation (u ++ (i, b) :: t)).crossingChange (midLetter u (i, b) t)).out
      (closureOrientation (u ++ (i, !b) :: t)).out := by
  have h := isIsoVia_crossingChange_mid u t i b
  have hdir : ∀ (m : Fin (u ++ (i, b) :: t).length) (s : ZMod 4),
      decide (s + 0 = 0 ∨ s + 0 = 3) = decide (s = 0 ∨ s = 3) := by
    intro m s
    rw [add_zero]
  exact ⟨h.1, _, fun _ => 0, h.2.1, h.2.2, hdir⟩

/-- With the strands directed down the braid, the smoothing of a crossing that respects the
directions is the `A`-smoothing for a generator and the `B`-smoothing for the inverse of a
generator. -/
theorem orientedState_midLetter (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (b : Bool) :
    (closureDiagram (u ++ (i, b) :: t)).orientedState (closureOrientation (u ++ (i, b) :: t))
      (midLetter u (i, b) t) = !b := by
  refine ((closureDiagram (u ++ (i, b) :: t)).orientedState_apply
    (closureOrientation (u ++ (i, b) :: t)) (midLetter u (i, b) t)).trans ?_
  change ((true == false) == (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) ==
    ((u ++ (i, b) :: t).get (midLetter u (i, b) t)).2)) = !b
  rw [get_midLetter]
  cases b <;> rfl

/-- The closure diagram of `u ++ (i, b) :: t` with the crossing of the letter `(i, b)` smoothed
along the strands, with any orientation induced by the orientation along the braid, and the
closure diagram of `u ++ t` differ by a relabelling that carries the directions of the strands
along the braid. -/
theorem isoCarrying_resolve_mid (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (b : Bool)
    (o' : ((closureDiagram (u ++ (i, b) :: t)).resolve (midLetter u (i, b) t) (!b)).Orientation)
    (ho' : (closureOrientation (u ++ (i, b) :: t)).IsInduced (midLetter u (i, b) t) (!b) o') :
    PD.IsoCarrying ((closureDiagram (u ++ (i, b) :: t)).resolve (midLetter u (i, b) t) (!b))
      (closureDiagram (u ++ t)) o'.out (closureOrientation (u ++ t)).out := by
  have h := isIsoVia_resolve_mid u t i b
  refine ⟨h.1, _, fun _ => 0, h.2.1, h.2.2, fun c s => ?_⟩
  rw [ho'.1]
  change decide (s + 0 = 0 ∨ s + 0 = 3) = decide (s = 0 ∨ s = 3)
  rw [add_zero]

/-- A code that differs from a planar code by a relabelling is planar. -/
theorem isPlanar_of_isoCarrying {D D' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : PD.IsoCarrying D D' dir dir') (h' : D'.IsPlanar) : D.IsPlanar := by
  obtain ⟨e, r, hvia⟩ := (PD.iso_iff _ _).1 h.iso
  exact hvia.isPlanar_iff.2 h'

/-- **The skein triple at a letter of a closed braid.** For braid words `x` and `y` and a
generator index `i` there is a skein triple of planar oriented diagrams `(L₊, L₋, L₀)` which
are, up to relabellings that carry the directions of the strands along the braid, the closure
diagrams of the words `x ++ (i, true) :: y`, `x ++ (i, false) :: y` and `x ++ y`. -/
theorem exists_isSkeinTriple_closureDiagram_mid (x y : List (Fin (n - 1) × Bool))
    (i : Fin (n - 1)) :
    ∃ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z ∧
      P.1.IsPlanar ∧ M.1.IsPlanar ∧ Z.1.IsPlanar ∧
      PD.IsoCarrying P.1 (closureDiagram (x ++ (i, true) :: y)) P.2.out
        (closureOrientation (x ++ (i, true) :: y)).out ∧
      PD.IsoCarrying M.1 (closureDiagram (x ++ (i, false) :: y)) M.2.out
        (closureOrientation (x ++ (i, false) :: y)).out ∧
      PD.IsoCarrying Z.1 (closureDiagram (x ++ y)) Z.2.out (closureOrientation (x ++ y)).out := by
  have hs : (closureDiagram (x ++ (i, true) :: y)).sign
      (closureOrientation (x ++ (i, true) :: y)) (midLetter x (i, true) y) = 1 :=
    (sign_closureOrientation_eq_one_iff _ _).2 (by rw [get_midLetter])
  have h := (closureDiagram (x ++ (i, true) :: y)).exists_isInduced
    (closureOrientation (x ++ (i, true) :: y)) (midLetter x (i, true) y)
  rw [orientedState_midLetter] at h
  obtain ⟨o', ho'⟩ := h
  have hM := isoCarrying_crossingChange_mid x y i true
  have hZ := isoCarrying_resolve_mid x y i true o' ho'
  exact ⟨⟨closureDiagram (x ++ (i, true) :: y), closureOrientation (x ++ (i, true) :: y)⟩,
    _, _, PD.isSkeinTriple_of_pos _ _ _ _ hs (orientedState_midLetter x y i true) o' ho',
    isPlanar_closureDiagram _, isPlanar_of_isoCarrying hM (isPlanar_closureDiagram _),
    isPlanar_of_isoCarrying hZ (isPlanar_closureDiagram _), PD.IsoCarrying.refl _ _, hM, hZ⟩

end FurtherProofs.RationalSurgery.Braid
