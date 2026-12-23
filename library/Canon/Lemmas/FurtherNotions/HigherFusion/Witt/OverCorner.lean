/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.TransportEquivalence
import Canon.Lemmas.ShortProofs.WittVertices.PiZero

/-!
# Witt equivalences out of a given context

Contexts on two objects whose corner at the first object maps to a context `z` on one object are the
Witt equivalences out of `z`.  Two of them are restrictions of one context on three objects, over
`z` and up to weak equivalence, and they can be carried back along weak equivalences out of complete
contexts.

## Main definitions and results

* `BimoduleContext.OverCorner z`: the category of these contexts.
* `BimoduleContext.exists_common`: two of them are restrictions of one context.
* `BimoduleContext.exists_zigzag_map`: they are carried back along weak equivalences.
-/

universe u

open CategoryTheory HigherFusion

variable {k : Type u} [Field k]

namespace FurtherProofs.MultifusionClassification.BimoduleContext

open Algebroid (ofFrames)

/-- The contexts on two objects whose corner at the first object maps to `z`. -/
abbrev OverCorner (z : BimoduleContext k 0) : Type (u + 1) :=
  CostructuredArrow (corner (k := k) (n := 1) 0) z

variable {z z' : BimoduleContext k 0}

/-- Contexts whose corners map to `z` are connected over `z` if frames of their objects have the
same algebroid. -/
theorem zigzag_of_frames_over {X Y : OverCorner z} {G : Type u} [Nonempty G]
    {x : G → Frame (gray X.left) 1 0} {y : G → Frame (gray Y.left) 1 0}
    (h : (ofFrames (gray X.left) 0 x).map X.hom.1.functor =
      (ofFrames (gray Y.left) 0 y).map Y.hom.1.functor) : Zigzag X Y := by
  let m : Fin 1 → RealizedAlgebroid z := fun _ =>
    ⟨G, ‹_›, (ofFrames (gray X.left) 0 x).map X.hom.1.functor, .map X.hom (.ofFrames X.left x)⟩
  let V : Representation m := ⟨X.left, X.hom, fun | 0 => x, fun | 0 => rfl⟩
  let W : Representation m := ⟨Y.left, Y.hom, fun | 0 => y, fun | 0 => h⟩
  let F : Representation m ⥤ OverCorner z :=
    { obj V := .mk V.corner, map f := CostructuredArrow.homMk f.hom f.map_corner }
  have := (wordModel m).contracts.isConnected
  exact zigzag_obj_of_zigzag F (isPreconnected_zigzag V W)

/-- The algebroid in `z` of all frames of a context whose corner maps to `z`. -/
def algebroidOf (X : OverCorner z) : RealizedAlgebroid z :=
  (RealizedAlgebroid.transport X.hom).obj
    (((toAlgebroids (fun _ : Unit => 1) 0).obj X.left).algebroid ())

/-- The restriction of a context whose corner maps to `z` to the first object and another one. -/
def restrictOver {n : ℕ} (T : BimoduleContext k n) (τ : (corner 0).obj T ⟶ z) (i : Fin (n + 1)) :
    OverCorner z where
  left := (reindex ![0, i]).obj T
  right := ⟨⟨⟩⟩
  hom := τ

/-- **Two Witt equivalences out of one context** are restrictions of a context on three objects, up
to weak equivalence over the common object. -/
theorem exists_common (X Y : OverCorner z) :
    ∃ (T : BimoduleContext k 2) (τ : (corner 0).obj T ⟶ z),
      Zigzag (restrictOver T τ 1) X ∧ Zigzag (restrictOver T τ 2) Y := by
  obtain ⟨W⟩ : Nonempty (Representation ![algebroidOf X, algebroidOf Y]) := ⟨wordRepresentation _⟩
  have := nonempty_frame X.left 1 0
  have := nonempty_frame Y.left 1 0
  exact ⟨W.context, W.corner,
    zigzag_of_frames_over (G := Frame (gray X.left) 1 0) (x := W.frame 0) (y := id)
      (W.toAlgebroid_eq 0).symm,
    zigzag_of_frames_over (G := Frame (gray Y.left) 1 0) (x := W.frame 1) (y := id)
      (W.toAlgebroid_eq 1).symm⟩

/-- Connected algebroids have connected representations. -/
theorem zigzag_of_eqvGen {A B : RealizedAlgebroid z}
    (h : Relation.EqvGen (fun a b : RealizedAlgebroid z => Nonempty (a ⟶ b)) A B)
    (V : Representation (n := 1) ![A]) (W : Representation (n := 1) ![B]) :
    Zigzag (CostructuredArrow.mk V.corner : OverCorner z) (CostructuredArrow.mk W.corner) := by
  induction h with
  | rel A B h =>
    obtain ⟨φ, hφ⟩ := h
    have := A.nonempty
    exact zigzag_of_frames_over (G := A.index) (x := V.frame 0) (y := fun g => W.frame 0 (φ g))
      ((V.toAlgebroid_eq 0).symm.trans
        (hφ.trans (congrArg (Algebroid.restrict φ) (W.toAlgebroid_eq 0))))
  | refl A =>
    have := A.nonempty
    exact zigzag_of_frames_over (G := A.index) (x := V.frame 0) (y := W.frame 0)
      ((V.toAlgebroid_eq 0).symm.trans (W.toAlgebroid_eq 0))
  | symm A B _ ih => exact (ih W V).symm
  | trans A B C _ _ ih ih' => exact (ih V (wordRepresentation _)).trans (ih' _ W)

/-- **Witt equivalences are carried back** along weak equivalences out of complete contexts. -/
theorem exists_zigzag_map (θ : z ⟶ z') (hz : isComplete z) (Y : OverCorner z') :
    ∃ X : OverCorner z, Zigzag ((CostructuredArrow.map θ).obj X) Y := by
  obtain ⟨p, hp⟩ := (isWeakEquivalence_transport θ hz).bijective_mapπ₀.2
    (SSet.π₀.mk (ComposableArrows.mk₀ (algebroidOf Y)))
  obtain ⟨A, rfl⟩ := SSet.π₀.mk_surjective p
  have h := (ShortProofs.HigherFusion.WittVertices.π₀_nerve_mk_eq_iff _ _).1
    ((SSet.mapπ₀_mk _ _).symm.trans hp)
  let V := wordRepresentation ![(A.obj 0 : RealizedAlgebroid z)]
  exact ⟨.mk V.corner, zigzag_of_eqvGen h
    ⟨V.context, V.corner ≫ θ, fun | 0 => V.frame 0, fun
      | 0 => congrArg (Algebroid.map θ.1.functor) (V.toAlgebroid_eq 0)⟩
    ⟨Y.left, Y.hom, fun | 0 => id, fun | 0 => rfl⟩⟩

end FurtherProofs.MultifusionClassification.BimoduleContext
