import Canon.Bridge.Proofs.Diagram.Code
import Canon.Diagram.Resolve
import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Intersection
import Canon.Published3.Diagram.HeightState
import Canon.Published3.Diagram.PartialState

/-!
# States of a link diagram that keep some of the crossings

The proof that Kauffman's polynomial exists runs over the resolutions of a code: a map `π` to
`{0, 1, 2}` smooths each crossing in one of two ways or keeps it, and a pattern `o` tells at which
crossings the strand through the slots `1` and `3` is the lower one.  On a planar code the pattern
gives the official diagram `withPattern`, and the resolution its official state `state`.

## Main results

* `Published3.Links.PartialState.resolveSetoid_eq`, `componentEquiv`: the components of a state.
* `Published3.Links.PartialState.isOrientation_iff`: the orientations of a state.
* `Published3.Links.PartialState.stateWrithe_eq`: the writhe of a state.
* `Published3.Links.PartialState.smooth_orientedState`, `smooth_orientedState_withPattern`: the
  smoothing that respects an orientation.
* `Published3.Links.PartialState.diagram_eq`, `exists_heightFunction`: the diagram given by heights.
-/

open Diagram Diagram.PD

namespace Published3.Links.PartialState

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar) (o : Fin D.numCrossings → Bool)

/-- The official diagram with the plane curves of a planar code in which the strand through the
slots `1` and `3` passes under at the crossings where `o` holds and over at the others. -/
def withPattern : PD :=
  { ofUnoriented D h with
    isOver := overOfOdd fun c => !o c
    isOver_rot := overOfOdd_rot _ }

/-- If the slots `1` and `3` are everywhere the upper ones, this is the official diagram that is
read from the code. -/
theorem withPattern_false : withPattern D h (fun _ => false) = ofUnoriented D h := rfl

variable (π : Fin D.numCrossings → Fin 3)

/-- The official state that keeps the crossings where `π` is `2` and replaces each of the others by
the smoothing that joins the slots in the way with the number `π c`. -/
def state : Published3.PartialState (withPattern D h o) := fun c =>
  if π c = 2 then none else some (decide (π c = 1) ^^ o c)

/-- A resolution joins the slots as the official state connects the ends of strands. -/
theorem connect_state (x : Fin D.numCrossings × Fin 4) :
    (state D h o π).connect x = D.resolve π x := by
  obtain ⟨c, s⟩ := x
  by_cases hc : π c = 2
  · have h1 : (state D h o π).connect (c, s) = (c, s + 2) := by
      rw [PartialState.connect, show state D h o π c = none from if_pos hc]
      rfl
    have key : ∀ s : Fin 4, s + 2 = Canon.UnorientedDiagram.pairing 2 s := by decide
    exact h1.trans (congrArg (Prod.mk c) ((key s).trans
      (congrArg (Canon.UnorientedDiagram.pairing · s) hc.symm)))
  · have h1 : (state D h o π).connect (c, s) =
        (withPattern D h o).smooth (fun _ => decide (π c = 1) ^^ o c) (c, s) := by
      rw [PartialState.connect, show state D h o π c = some _ from if_neg hc]
      rfl
    have key : ∀ (b : Bool) (j : Fin 3) (s : Fin 4), j ≠ 2 →
        (if (decide (s = 1 ∨ s = 3) == !b) = (decide (j = 1) ^^ b) then s + 1 else s - 1) =
          Canon.UnorientedDiagram.pairing j s := by decide
    exact h1.trans ((apply_ite (Prod.mk c) _ _ _).symm.trans
      (congrArg (Prod.mk c) (key (o c) (π c) s hc)))

/-- **Components of a state.**  Two slots lie on one circle of a resolution exactly when they lie on
one component of the official state. -/
theorem resolveSetoid_eq : D.resolveSetoid π = (state D h o π).componentSetoid := by
  have hr : (state D h o π).connect = D.resolve π := funext (connect_state D h o π)
  rw [PartialState.componentSetoid, hr]
  simp only [Canon.UnorientedDiagram.resolveSetoid, Canon.generatedSetoid, eq_comm]
  rfl

/-- **The components** of the official state are the circles of the resolution: the classes of slots
and the free circles of the code. -/
def componentEquiv :
    Quotient (D.resolveSetoid π) ⊕ Fin D.numFreeCircles ≃ (state D h o π).Component :=
  (Quotient.congrRight fun x y => by rw [resolveSetoid_eq D h o π]).sumCongr (Equiv.refl _)

/-- The component of a slot is its class. -/
theorem componentEquiv_mk (x : Fin D.numCrossings × Fin 4) :
    componentEquiv D h o π (Sum.inl ⟦x⟧) = (state D h o π).componentOf x :=
  rfl

/-- **Orientations of a state.**  The orientations of a resolution are the directions, at the ends
of strands, of the orientations of the official state. -/
theorem isOrientation_iff (col : Fin D.numCrossings × Fin 4 → Bool) :
    D.IsOrientation π col ↔ ∃ ω : (state D h o π).Orientation, ω.out = col := by
  constructor
  · intro hcol
    exact ⟨⟨col, hcol.edge, fun x =>
      (congrArg col (connect_state D h o π x)).trans (hcol.resolve x), fun _ => false⟩, rfl⟩
  · rintro ⟨ω, rfl⟩ x
    exact ⟨ω.out_edge x, (congrArg ω.out (connect_state D h o π x)).symm.trans (ω.out_connect x)⟩

/-- **The writhe of a state** of a code with the pattern `o` is that of the official state. -/
theorem stateWrithe_eq (ω : (state D h o π).Orientation) :
    D.stateWrithe π ω.out o = (state D h o π).writhe ω := by
  have hs (c : Fin D.numCrossings) : state D h o π c = none ↔ π c = 2 := by simp [state]
  refine (Finset.sum_filter (π · = 2) (D.crossingSign ω.out o)).trans (Eq.trans ?_
    (Finset.sum_filter (fun c => state D h o π c = none) _).symm)
  refine Finset.sum_congr rfl fun c _ => if_congr (hs c).symm ?_ rfl
  have key : ∀ a b t : Bool, (if (a ^^ b) ^^ t then (1 : ℤ) else -1) =
      if (a == b) != (true == !t) then 1 else -1 := by decide
  exact key _ _ _

/-- **The oriented smoothing** of a crossing `c` of a code depends on the colours of its slots `0`
and `1`.  If they are the directions of the strands at the ends `0` and `1` of a crossing of an
official oriented diagram, it joins the ends as the official smoothing that respects the
orientation. -/
theorem smooth_orientedState (P : PD) (ω : P.Orientation) (c' : P.Crossing)
    (col : Fin D.numCrossings × Fin 4 → Bool) (c : Fin D.numCrossings)
    (h₀ : ω.out (c', 0) = col (c, 0)) (h₁ : ω.out (c', 1) = col (c, 1)) (s : Fin 4) :
    P.smooth (P.orientedState ω) (c', s) =
      (c', Canon.UnorientedDiagram.pairing (D.orientedPairing col c) s) := by
  have key : ∀ (a b t : Bool) (s : Fin 4),
      (if (decide (s = 1 ∨ s = 3) == t) = ((a == b) == t) then s + 1 else s - 1) =
        Canon.UnorientedDiagram.pairing (if a = b then 1 else 0) s := by decide
  have ho : P.orientedState ω c' = ((col (c, 0) == col (c, 1)) == P.oddOver c') := by
    rw [P.orientedState_apply, h₀, h₁]
  refine (P.smooth_apply _ c' s).trans (congrArg (Prod.mk c') ?_)
  rw [ho]
  exact key _ _ _ s

/-- **The oriented smoothings** of all crossings of an oriented diagram are the official state that
respects the orientation. -/
theorem smooth_orientedState_withPattern (ω : (withPattern D h o).Orientation)
    (x : Fin D.numCrossings × Fin 4) :
    (withPattern D h o).smooth ((withPattern D h o).orientedState ω) x =
      D.resolve (D.orientedPairing ω.out) x :=
  smooth_orientedState D _ ω x.1 ω.out x.1 rfl rfl x.2

/-- **The diagram given by heights.**  For a height function on the official diagram of a planar
code, the diagram in which the higher strands pass over is the one with the pattern of the
heights. -/
theorem diagram_eq (H : HeightFunction (ofUnoriented D h) ℕ) :
    H.diagram = withPattern D h (D.heightPattern H.height) := by
  have hov : H.diagram.isOver = (withPattern D h (D.heightPattern H.height)).isOver := by
    funext ⟨c, i⟩
    refine (H.diagram.isOver_eq c i).trans (congrArg (decide (i = 1 ∨ i = 3) == ·) ?_)
    have h2 : H.height (c, 2) = H.height (c, 0) := H.height_opp (c, 0)
    have h1 : H.height (c, 1) ≠ H.height (c, 0) := H.height_rot (c, 0)
    show decide (H.height (c, 2) < H.height (c, 1)) = !decide (H.height (c, 1) < H.height (c, 0))
    rw [h2, ← decide_not, decide_eq_decide]
    omega
  exact PD.ext' rfl (fun _ => rfl) (fun d => (congrFun hov d).symm) rfl

/-- The heights of the passages of a resolution are, at the crossings that it keeps, those of an
official height function. -/
theorem exists_heightFunction {k : Fin D.numCrossings × Fin 4 → ℕ}
    (hk : D.IsUnimodalOn π Finset.univ k) : ∃ H : HeightFunction (ofUnoriented D h) ℕ,
      ∀ c, π c = 2 → ∀ s : Fin 4, H.height (c, s) = k (c, s) := by
  have hp : ∀ s : Fin 4, Canon.UnorientedDiagram.pairing 2 s = s + 2 := by decide
  have hopp : ∀ c, π c = 2 → ∀ s : Fin 4, k (c, s + 2) = k (c, s) := fun c hc s => by
    rw [← hk.resolve (c, s) (Finset.mem_univ _), Canon.UnorientedDiagram.resolve, hc, hp]
  have hne : ∀ s : Fin 4, ¬ (s + 1 = s ∨ s + 1 = s + 2) := by decide
  have hrot : ∀ c, π c = 2 → ∀ s : Fin 4, k (c, s + 1) ≠ k (c, s) := fun c hc s he => by
    have h1 := hk.eq_or (c, s) (Finset.mem_univ _) (c, s + 1) (Finset.mem_univ _) he.symm
    rw [Canon.UnorientedDiagram.resolve, hc, hp, Prod.mk.injEq, Prod.mk.injEq] at h1
    exact hne s (h1.imp And.right And.right)
  refine ⟨⟨fun x => if π x.1 = 2 then k x else if x.2 = 0 ∨ x.2 = 2 then 0 else 1, ?_, ?_⟩,
    fun c hc s => if_pos hc⟩
  · rintro ⟨c, s⟩
    have key : ∀ s : ZMod 4, (if s + 2 = 0 ∨ s + 2 = 2 then 0 else 1) =
      if s = 0 ∨ s = 2 then 0 else 1 := by decide
    exact if_ctx_congr Iff.rfl (fun hc => hopp c hc s) fun _ => key s
  · rintro ⟨c, s⟩
    have key : ∀ s : ZMod 4, (if s + 1 = 0 ∨ s + 1 = 2 then 0 else 1) ≠
      if s = 0 ∨ s = 2 then 0 else 1 := by decide
    by_cases hc : π c = 2
    · exact fun he => hrot c hc s ((if_pos hc).symm.trans (he.trans (if_pos hc)))
    · exact fun he => key s ((if_neg hc).symm.trans (he.trans (if_neg hc)))

end Published3.Links.PartialState
