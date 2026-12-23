/-
The cube of circles of a tangle code closed up by a crossingless pairing.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedMoves
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.MoveCubes

/-!
# The cube of circles of a closed tangle code

Let `κ` be a crossingless pairing of the end points of a planar tangle code `D`.  The cube of
`D` closed by `κ` has the crossings of `D` as its crossings, the darts of `D` and its components
without crossings as its points, and at a state `s` the circles of the closed code at the state
that makes every kink a plain arc.  The points and the marked points do not depend on `κ`, so
moves of tangle codes give data of the moves of cubes of circles that are the same for every
closing: in Khovanov's bimodule of a tangle, one summand for each pair of matchings, they are
then compatible with the actions of the arc algebras.

## Main definitions and results

* `TangleB.RawPD.Point`, `TangleB.RawPD.closedCircle`, `TangleB.RawPD.markFirst`,
  `TangleB.RawPD.markSecond`: the cube of circles of the closed code.
* `TangleB.RawPD.closedCircle_inl_eq_iff`, `TangleB.RawPD.closedCircle_inl_ne_inr`,
  `TangleB.RawPD.closedCircle_inr_eq_iff`: when two points lie on one circle.
* `TangleB.RawPD.mergeOrSplit_closedCircle`: every edge of the cube merges or splits.
* `TangleB.RawPD.isFace_closedCircle_of_closeWith`: faces of the closed codes give faces of these
  cubes.
* `TangleB.RawPD.extendState`: a state extended to the crossings of a larger code.
-/

open Equiv TemperleyLiebB Function

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- The points of a code: its darts and its components without crossings. -/
abbrev Point (D : RawPD a b) : Type := D.Dart ⊕ Fin D.loops

/-- The first marked point at a crossing. -/
def markFirst (D : RawPD a b) (c : D.Crossing) : D.Point := Sum.inl (Sum.inl (c, 0))

/-- The second marked point at a crossing. -/
def markSecond (D : RawPD a b) (c : D.Crossing) : D.Point := Sum.inl (Sum.inl (c, 2))

/-- The state `t` of a code with fewer crossings extended to the crossings of a larger one: a
crossing in the image of `f` keeps its value, the others get the value given by `σ`. -/
noncomputable def extendState {D D' : RawPD a b} (f : D.Crossing → D'.Crossing) (σ : D'.State)
    (t : D.State) : D'.State :=
  Function.extend f t σ

variable {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hκ : IsDiagram κ)

/-- The arc of the closed code through a point. -/
noncomputable def closedPoint (D : RawPD a b) (hκ : IsDiagram κ) (hD : D.IsPlanar) :
    D.Point → (D.closeWith hκ hD).Edge :=
  Sum.elim (fun d => (D.closeWith hκ hD).edgeOf (D.closedDart hκ (Sum.inl d))) Sum.inr

/-- The circle through a point in a state of the code closed up by `κ`. -/
noncomputable def closedCircle (D : RawPD a b) (hκ : IsDiagram κ) (hD : D.IsPlanar) (s : D.State)
    (x : D.Point) : (D.closeWith hκ hD).Circle (D.closedState κ s) :=
  (D.closeWith hκ hD).circleOf (D.closedState κ s) (D.closedPoint hκ hD x)

variable (D : RawPD a b) (hD : D.IsPlanar)

/-- Two darts lie on one circle exactly when they are joined by the arcs of the code, the
smoothing and the closing pairing. -/
theorem closedCircle_inl_eq_iff (s : D.State) (d d' : D.Dart) :
    D.closedCircle hκ hD s (Sum.inl d) = D.closedCircle hκ hD s (Sum.inl d') ↔
      Diagram.Linked D.edge (Sum.map (D.smooth s) κ) d d' :=
  D.dartCircle_closeWith_eq_iff hκ hD s d d'

/-- A dart does not lie on a component without crossings. -/
theorem closedCircle_inl_ne_inr (s : D.State) (d : D.Dart) (l : Fin D.loops) :
    D.closedCircle hκ hD s (Sum.inl d) ≠ D.closedCircle hκ hD s (Sum.inr l) :=
  Diagram.PD.dartCircle_ne_loopCircle _ _ _ _

/-- The components without crossings are circles of their own. -/
theorem closedCircle_inr_eq_iff (s : D.State) (l l' : Fin D.loops) :
    D.closedCircle hκ hD s (Sum.inr l) = D.closedCircle hκ hD s (Sum.inr l') ↔ l = l' :=
  ((D.closeWith hκ hD).loopCircle_injective _).eq_iff

/-- Every arc of the closed code lies, in a closed state, on the circle of a point. -/
theorem exists_closedPoint_circleOf (s : D.State) (x : (D.closeWith hκ hD).Edge) :
    ∃ y : D.Point, (D.closeWith hκ hD).circleOf (D.closedState κ s) x =
      D.closedCircle hκ hD s y := by
  induction x using Diagram.PD.edge_cases with
  | dart d =>
    obtain ⟨d', hd'⟩ := D.exists_dartCircle_closeWith hκ hD s d
    exact ⟨Sum.inl d', hd'⟩
  | loop l => exact ⟨Sum.inr l, rfl⟩

/-- Every circle of the closed code passes through a point. -/
theorem closedCircle_surjective (s : D.State) : Surjective (D.closedCircle hκ hD s) := by
  intro C
  obtain ⟨x, rfl⟩ := (D.closeWith hκ hD).circleOf_surjective _ C
  obtain ⟨y, hy⟩ := D.exists_closedPoint_circleOf hκ hD s x
  exact ⟨y, hy.symm⟩

/-- The closed state of a state with one crossing changed. -/
theorem closedState_update (s : D.State) (c : D.Crossing) (v : Bool) :
    D.closedState κ (update s c v) =
      update (D.closedState κ s) (Fin.castAdd (capCount κ) c) v := by
  funext x
  induction x using Fin.addCases with
  | left x =>
    rcases eq_or_ne x c with rfl | h
    · simp [closedState]
    · simp [closedState, update_of_ne h,
        update_of_ne (fun e => h (Fin.castAdd_injective _ _ e))]
  | right x =>
    have hne : (Fin.natAdd D.numCrossings x : Fin (D.numCrossings + capCount κ)) ≠
        Fin.castAdd (capCount κ) c := fun e => by
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e
      omega
    simp [closedState, update_of_ne hne]

/-- **Every edge of the cube of a closed planar code merges or splits.** -/
theorem mergeOrSplit_closedCircle (s : D.State) (c : D.Crossing) (hs : s c = false) :
    KhovanovB.CubeCommutes.MergeOrSplit (D.closedCircle hκ hD s)
      (D.closedCircle hκ hD (update s c true)) (D.markFirst c) (D.markSecond c) := by
  have h := KhovanovB.isMergeSplit_of_isPlanar (D.closeWith hκ hD).isPlanar (D.closedState κ s)
    (Fin.castAdd _ c) (by simpa [closedState] using hs)
  rw [← D.closedState_update] at h
  rcases h with h | h
  · exact Or.inl ⟨h.1, h.2.1, fun u v => h.2.2 _ _⟩
  · exact Or.inr ⟨h.1, h.2.1, fun u v => h.2.2 _ _⟩

variable {D} {D' : RawPD a b} (hD' : D'.IsPlanar)

/-- Extending a state to the larger code and closing agree on the kinks and at the crossings of
the image. -/
theorem closedState_extendState {f : D.Crossing → D'.Crossing} (hf : Injective f) (σ : D'.State)
    (t : D.State) (c : Fin (D.numCrossings + capCount κ)) :
    D'.closedState κ (extendState f σ t) (closedCrossing κ f c) = D.closedState κ t c := by
  induction c using Fin.addCases with
  | left c => simp [closedState, closedCrossing, extendState, hf.extend_apply]
  | right c => simp [closedState, closedCrossing]

open KhovanovB.CubeFace in
/-- **A face of the closed codes gives a face of the cubes of the closed tangle codes**: the map
of points only has to send every point to the circle of its image under the map of arcs, and the
extension of states to agree with that of the closed codes. -/
theorem isFace_closedCircle_of_closeWith {f : D.Crossing → D'.Crossing}
    {ext : (D.closeWith hκ hD).State → (D'.closeWith hκ hD').State}
    {φ : (D.closeWith hκ hD).Edge → (D'.closeWith hκ hD').Edge}
    (hF : IsFace (D.closeWith hκ hD).circleOf (fun c => (D.closeWith hκ hD).edgeOf (c, 0))
      (fun c => (D.closeWith hκ hD).edgeOf (c, 2)) (D'.closeWith hκ hD').circleOf
      (fun c => (D'.closeWith hκ hD').edgeOf (c, 0))
      (fun c => (D'.closeWith hκ hD').edgeOf (c, 2)) (closedCrossing κ f) ext φ ∅)
    (hf : Injective f) {σ : D'.State}
    (hext : ∀ t, ext (D.closedState κ t) = D'.closedState κ (extendState f σ t))
    (φ₀ : D.Point → D'.Point)
    (hφ : ∀ t x, (D'.closeWith hκ hD').circleOf (ext (D.closedState κ t))
        (φ (D.closedPoint hκ hD x)) =
      (D'.closeWith hκ hD').circleOf (ext (D.closedState κ t)) (D'.closedPoint hκ hD' (φ₀ x))) :
    IsFace (D.closedCircle hκ hD) D.markFirst D.markSecond (D'.closedCircle hκ hD') D'.markFirst
      D'.markSecond f (extendState f σ) φ₀ ∅ := by
  have transport : ∀ {t : D.State} {x y : (D'.closeWith hκ hD').Edge},
      (D'.closeWith hκ hD').circleOf (ext (D.closedState κ t)) x =
          (D'.closeWith hκ hD').circleOf (ext (D.closedState κ t)) y →
        (D'.closeWith hκ hD').circleOf (D'.closedState κ (extendState f σ t)) x =
          (D'.closeWith hκ hD').circleOf (D'.closedState κ (extendState f σ t)) y := by
    intro t x y h
    rwa [← hext t]
  refine
    { surj := D.closedCircle_surjective hκ hD
      surj' := fun s => D'.closedCircle_surjective hκ hD' _
      inj := hf
      ext_apply := fun s c => hf.extend_apply _ _ _
      ext_update := fun s c v => ?_
      ext_off := fun s t c' hc' => ?_
      iff := fun t x y => ?_
      cover := fun t x' _ => ?_
      spect := fun _ w hw => absurd hw (Set.notMem_empty w)
      notMem := fun x => Set.notMem_empty _
      marked := fun t c => ?_ }
  · funext c'
    by_cases h : ∃ x, f x = c'
    · obtain ⟨x, rfl⟩ := h
      rcases eq_or_ne x c with rfl | hx
      · simp [extendState, hf.extend_apply]
      · simp [extendState, hf.extend_apply, update_of_ne hx, update_of_ne (hf.ne hx)]
    · rw [update_of_ne fun e => h ⟨c, e.symm⟩, extendState, extend_apply' _ _ _ h, extendState,
        extend_apply' _ _ _ h]
  · have h : ¬∃ x, f x = c' := fun ⟨x, hx⟩ => hc' x hx
    rw [extendState, extend_apply' _ _ _ h, extendState, extend_apply' _ _ _ h]
  · constructor
    · intro h
      refine (hF.iff (D.closedState κ t) _ _).1 ?_
      rw [hφ, hφ, hext]
      exact h
    · intro h
      have h1 := (hF.iff (D.closedState κ t) _ _).2 h
      rw [hφ, hφ] at h1
      exact transport h1
  · obtain ⟨e, he⟩ := hF.cover (D.closedState κ t) (D'.closedPoint hκ hD' x') (Set.notMem_empty _)
    obtain ⟨x, hx⟩ := D.exists_closedPoint_circleOf hκ hD t e
    exact ⟨x, transport (he.trans (((hF.iff _ _ _).2 hx).trans (hφ t x)))⟩
  · rcases hF.marked (D.closedState κ t) (Fin.castAdd _ c) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : closedCrossing κ f (Fin.castAdd _ c) = Fin.castAdd _ (f c) := by
        simp [closedCrossing]
      simp only [e1] at h1 h2
      exact Or.inl ⟨transport (h1.trans (hφ t (D.markFirst c))),
        transport (h2.trans (hφ t (D.markSecond c)))⟩
    · have e1 : closedCrossing κ f (Fin.castAdd _ c) = Fin.castAdd _ (f c) := by
        simp [closedCrossing]
      simp only [e1] at h1 h2
      exact Or.inr ⟨transport (h1.trans (hφ t (D.markSecond c))),
        transport (h2.trans (hφ t (D.markFirst c)))⟩

end RawPD

end TangleB
