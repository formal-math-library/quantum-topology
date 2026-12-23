/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Contraction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordModel
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroNerves
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.ContractibleSlices

/-!
# Composites of Witt equivalences

Two contexts on two objects with a common object are, up to weak equivalence, restrictions of one on
three objects.  So Witt equivalences with a common end are two sides of a triangle.

* `BimoduleContext.exists_composite`: the statement for contexts of invertible bimodules.
* `HigherFusion.WittContext.exists_composite`: the statement for strings of Witt equivalences.
-/

universe u

open CategoryTheory HigherFusion

variable {k : Type u} [Field k]

namespace FurtherProofs.MultifusionClassification.BimoduleContext

open Algebroid (ofFrames)

/-- Contexts on two objects are connected if frames of their objects have the same algebroid. -/
theorem zigzag_of_frames {X Y : BimoduleContext k 1} {z : BimoduleContext k 0}
    (Φ : (corner 0).obj X ⟶ z) (Ψ : (corner 0).obj Y ⟶ z) {G : Type u} [Nonempty G]
    {x : G → Frame (gray X) 1 0} {y : G → Frame (gray Y) 1 0}
    (h : (ofFrames (gray X) 0 x).map Φ.1.functor = (ofFrames (gray Y) 0 y).map Ψ.1.functor) :
    Zigzag X Y := by
  let m : Fin 1 → RealizedAlgebroid z := fun _ =>
    ⟨G, ‹_›, (ofFrames (gray X) 0 x).map Φ.1.functor, .map Φ (.ofFrames X x)⟩
  let V : Representation m := ⟨X, Φ, fun | 0 => x, fun | 0 => rfl⟩
  let W : Representation m := ⟨Y, Ψ, fun | 0 => y, fun | 0 => h⟩
  let F : Representation m ⥤ BimoduleContext k 1 := { obj V := V.context, map f := f.hom }
  have := (wordModel m).contracts.isConnected
  exact zigzag_obj_of_zigzag F (isPreconnected_zigzag V W)

/-- Restrictions along maps with the same values are equal. -/
theorem reindex_congr {m n : ℕ} (X : BimoduleContext k n) {f g : Fin (m + 1) → Fin (n + 1)}
    (h : ∀ i, f i = g i) : (reindex f).obj X = (reindex g).obj X := by rw [funext h]

/-- **Contexts on two objects with a common one** are restrictions of a context on three objects, up
to weak equivalence. -/
theorem exists_composite (X Y : BimoduleContext k 1) (Φ : (corner 1).obj X ⟶ (corner 0).obj Y) :
    ∃ Z : BimoduleContext k 2,
      Zigzag ((reindex ![0, 1]).obj Z) X ∧ Zigzag ((reindex ![1, 2]).obj Z) Y := by
  let X' := (reindex ![1, 0]).obj X
  let A (X : BimoduleContext k 1) := ((toAlgebroids (fun _ : Unit => 1) 0).obj X).algebroid ()
  obtain ⟨W⟩ : Nonempty (Representation ![(RealizedAlgebroid.transport Φ).obj (A X'), A Y]) :=
    ⟨wordRepresentation _⟩
  have := nonempty_frame X' 1 0
  have := nonempty_frame Y 1 0
  have h₁ : Zigzag ((reindex ![0, 1]).obj W.context) X' :=
    zigzag_of_frames (z := (corner 0).obj Y) W.corner Φ (G := Frame (gray X') 1 0)
      (x := W.frame 0) (y := id) (W.toAlgebroid_eq 0).symm
  have h₂ : Zigzag ((reindex ![0, 2]).obj W.context) Y :=
    zigzag_of_frames W.corner (𝟙 _) (G := Frame (gray Y) 1 0)
      (x := W.frame 1) (y := id) (W.toAlgebroid_eq 1).symm
  refine ⟨(reindex ![1, 0, 2]).obj W.context, (congrArg₂ Zigzag ?_ ?_).mp
    (zigzag_obj_of_zigzag (reindex ![1, 0]) h₁), (congrArg (Zigzag · Y) ?_).mp h₂⟩
  · exact W.context.reindex_congr (f := ![0, 1] ∘ ![1, 0]) (g := ![1, 0, 2] ∘ ![0, 1]) (by decide)
  · exact X.reindex_congr (f := ![1, 0] ∘ ![1, 0]) (g := id) (by decide)
  · exact W.context.reindex_congr (f := ![0, 2]) (g := ![1, 0, 2] ∘ ![1, 2]) (by decide)

end FurtherProofs.MultifusionClassification.BimoduleContext

namespace HigherFusion.WittContext

open FurtherProofs.MultifusionClassification

/-- **Witt equivalences compose.** Two Witt equivalences with a common end are two sides of a
triangle of the Witt space, up to weak equivalence. -/
theorem exists_composite (X Y : WittContext.{u, u} k 1)
    (Φ : (reindex fun _ : Fin 1 => 1).obj X ⟶ (reindex fun _ : Fin 1 => 0).obj Y) :
    ∃ Z : WittContext.{u, u} k 2,
      Zigzag ((reindex ![0, 1]).obj Z) X ∧ Zigzag ((reindex ![1, 2]).obj Z) Y := by
  obtain ⟨Z, h₁, h₂⟩ := BimoduleContext.exists_composite ((BimoduleContext.ofWitt k 1).obj X)
    ((BimoduleContext.ofWitt k 1).obj Y) ⟨Φ.1, isWeakEquivalence Φ⟩
  have h (f : Fin 2 → Fin 3) (X : WittContext.{u, u} k 1)
      (h : Zigzag ((BimoduleContext.reindex f).obj Z) ((BimoduleContext.ofWitt k 1).obj X)) :
      Zigzag ((reindex f).obj Z.nonzeroPart) X :=
    (Zigzag.of_inv (BimoduleContext.nonzeroMap (Y := Z) (f := f) (𝟙 _))).trans
      ((zigzag_obj_of_zigzag (BimoduleContext.toWitt k 1) h).trans
        (.of_hom ⟨_, isEquivalence_endMap
          ((BimoduleContext.ofWitt k 1).obj X).isWeakEquivalence_nonzero⟩))
  exact ⟨Z.nonzeroPart, h _ X h₁, h _ Y h₂⟩

end HigherFusion.WittContext
