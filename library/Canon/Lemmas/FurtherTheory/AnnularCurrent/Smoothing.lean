/-
An annular diagram with one crossing smoothed, and its chains inside those of the diagram.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Lemmas.Khovanov.SaddleMap

/-!
# Smoothing a crossing of an annular diagram

A smoothing of a crossing of an annular diagram is an annular diagram again: the path from one
boundary of the annulus to the other avoids a disc around the crossing, so it meets the same
circles of every state.  The annular degrees and the operators of `sl₂` on the chains of the
smoothed diagram are those on the chains of the diagram.

## Main definitions and results

* `FurtherTheory.AnnularCurrent.Smoothing`: the annular codes of a diagram with a crossing smoothed.
* `FurtherTheory.AnnularCurrent.Smoothing.kDegree_lift`: the annular degree.
* `FurtherTheory.AnnularCurrent.Smoothing.evenMatrix_restrict`: the operators of `sl₂`.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram

/-- An annular code of the diagram `A` with the crossing `c` smoothed: the path of the smoothed
diagram is the path of `A`, so in every state the two paths meet the same circles in the same
order. -/
structure Smoothing (A : AnnularPD) (c : A.toPD.Crossing) (e : Bool) where
  /-- The sides from which the path reaches the arcs of the smoothed diagram. -/
  gamma : List (A.toPD.resolve c e).Side
  /-- The list is the record of a path. -/
  isPuncturePath : (A.toPD.resolve c e).IsPuncturePath gamma
  /-- The path has as many meetings with the smoothed diagram as with the diagram. -/
  length_eq : gamma.length = A.gamma.length
  /-- The path meets the same circles. -/
  circle_eq : ∀ s : A.toPD.State, s c = e → ∀ i : Fin gamma.length,
    resolveCircle A.toPD c e s ((A.toPD.resolve c e).circleOf _
      ((A.toPD.resolve c e).sideEdge (gamma.get i))) = A.meetingCircle s (Fin.cast length_eq i)

namespace Smoothing

variable {A : AnnularPD} {c : A.toPD.Crossing} {e : Bool} (P : Smoothing A c e)

/-- The annular diagram with the crossing smoothed. -/
abbrev diagram : AnnularPD := ⟨A.toPD.resolve c e, P.gamma, P.isPuncturePath⟩

/-- The circles of a state of the smoothed diagram are the circles of the state of the diagram. -/
def circleEquiv (_ : Smoothing A c e) (s : A.toPD.State) (hs : s c = e) :
    (A.toPD.resolve c e).Circle (fun k => s (PD.skip c k)) ≃ A.toPD.Circle s :=
  Equiv.ofBijective (resolveCircle A.toPD c e s)
    ⟨resolveCircle_injective hs, resolveCircle_surjective hs⟩

/-- The path meets corresponding circles. -/
theorem meetingCircle_eq (s : A.toPD.State) (hs : s c = e) (i : Fin P.gamma.length) :
    P.circleEquiv s hs (P.diagram.meetingCircle _ i) =
      A.meetingCircle s (finCongr P.length_eq i) :=
  P.circle_eq s hs i

/-- A circle of the smoothed diagram is essential exactly if it is so in the diagram. -/
theorem isEssential_iff (s : A.toPD.State) (hs : s c = e)
    (C : (A.toPD.resolve c e).Circle (fun k => s (PD.skip c k))) :
    P.diagram.IsEssential _ C ↔ A.IsEssential s (P.circleEquiv s hs C) := by
  unfold AnnularPD.IsEssential
  rw [Finset.card_equiv (finCongr P.length_eq) (t := Finset.univ.filter fun i =>
    A.meetingCircle s i = P.circleEquiv s hs C) fun i => ?_]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← P.meetingCircle_eq s hs, EmbeddingLike.apply_eq_iff_eq]

/-- An essential circle has the same sign in the smoothed diagram. -/
theorem circleSign_eq (s : A.toPD.State) (hs : s c = e)
    (C : (A.toPD.resolve c e).Circle (fun k => s (PD.skip c k))) :
    P.diagram.circleSign _ C = A.circleSign s (P.circleEquiv s hs C) := by
  unfold AnnularPD.circleSign AnnularPD.innerEssentialCircles
  refine congrArg _ (Finset.card_equiv (P.circleEquiv s hs) fun C' => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.isEssential_iff s hs,
    ne_eq, EmbeddingLike.apply_eq_iff_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine (finCongr P.length_eq).exists_congr fun i => and_congr ?_ ?_
  · rw [← P.meetingCircle_eq s hs, EmbeddingLike.apply_eq_iff_eq]
  · refine (finCongr P.length_eq).forall_congr fun j => ?_
    rw [← P.meetingCircle_eq s hs, EmbeddingLike.apply_eq_iff_eq]
    exact Iff.rfl

/-- A generator has the same annular degree in the smoothed diagram. -/
theorem kDegree_restrict (S : EnhancedState A.toPD) (hS : S.state c = e) :
    kDegree P.diagram (S.restrict c e) = kDegree A S := by
  unfold kDegree
  refine congrArg₂ (fun m n : ℕ => (m : ℤ) - n) ?_ ?_ <;>
  · refine Finset.card_equiv (P.circleEquiv S.state hS) fun C => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_left fun _ => P.isEssential_iff S.state hS C

/-- A generator of the smoothed diagram has the annular degree of its lift. -/
theorem kDegree_lift (x : EnhancedState P.diagram.toPD) :
    kDegree A (EnhancedState.lift (D := A.toPD) (c := c) (e := e) x) = kDegree P.diagram x := by
  rw [← P.kDegree_restrict _ (EnhancedState.lift_state_self x), EnhancedState.restrict_lift]

/-- The operators of `sl₂` have the same matrix on the chains of the smoothed diagram. -/
theorem evenMatrix_restrict (R : Type*) [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (S T : EnhancedState A.toPD) (hS : S.state c = e) (hT : T.state c = e) :
    evenMatrix R P.diagram M (S.restrict c e) (T.restrict c e) = evenMatrix R A M S T := by
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  refine (Finset.sum_equiv (P.circleEquiv S.state hS) (by simp) fun C _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  refine if_congr (and_congr (P.isEssential_iff S.state hS C) ?_) ?_ rfl
  · have h : (⟨(S.restrict c e).state, Function.update (S.restrict c e).label C b⟩ :
        EnhancedState P.diagram.toPD) =
        EnhancedState.restrict ⟨S.state, Function.update S.label (P.circleEquiv S.state hS C) b⟩
          c e :=
      congrArg (EnhancedState.mk _) (Function.update_comp_eq_of_injective S.label
        (resolveCircle_injective hS) C b).symm
    rw [h]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    rw [← T.lift_restrict hT, h]
    exact EnhancedState.lift_restrict ⟨S.state, _⟩ hS
  · exact congrArg (fun ε => circleEntry R ε b (S.label (P.circleEquiv S.state hS C)) M)
      (P.circleSign_eq S.state hS C)

end Smoothing

end FurtherTheory.AnnularCurrent

end
