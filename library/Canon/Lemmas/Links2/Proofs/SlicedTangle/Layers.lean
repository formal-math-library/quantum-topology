import Canon.Diagram.RegularIsotopy
import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Mathlib.Logic.Equiv.Basic

/-!
# Slices and layers of tangle diagrams

The proofs cut a tangle diagram into slices (`Canon.SlicedTangle.Slice`), the official regular
isotopy cuts it into layers (`Diagram.Layered.Layer`). Both hold one crossing, cup, cap or box
between straight strands, and both are read from the bottom to the top. So a slice is a layer whose
strands are labelled by a colour and a direction and whose nodes are the coupons.

The labels of the layers may be any copy `Λ` of the ends of the slices, and their nodes any copy `N`
of the coupons, since the official notions use several of them.

## Main definitions

* `Published2.Links.SlicedTangle.layerEquiv`: the slices are the layers.
* `Published2.Links.SlicedTangle.diagramEquiv`: the sliced diagrams between two lines of ends are
  the layered diagrams between their words.

## Main results

* `Published2.Links.SlicedTangle.layerEquiv_whisker`: the two ways to add straight strands on both
  sides, `Slice.whisker` and `Layer.whisker`, agree.
* `Published2.Links.SlicedTangle.dom_layerEquiv`, `cod_layerEquiv`: so do the strands that enter and
  that leave.
-/

namespace Published2.Links.SlicedTangle

open Diagram.Layered (Piece Layer)
open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice)

universe u v w x

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {Λ : Type w}
  {N : Type x}

/-- The elementary tangles are the pieces of layers. A maximum is named by its left end, a cap by
its right leg. -/
def pieceEquiv (φ : TangleEnd κ ≃ Λ) (e : (Σ s t, Coupon s t) ≃ N) :
    Generator κ Coupon ≃ Piece Λ N where
  toFun
    | .crossing a b o => .cross (φ a) (φ b) o
    | .cup a => .cup (φ a)
    | .cap a => .cap (φ a.flip)
    | .coupon box => .node (e ⟨_, _, box⟩)
  invFun
    | .inl f => .coupon (e.symm f).2.2
    | .inr (.inl x) => .cap (φ.symm x).flip
    | .inr (.inr (.inl x)) => .cup (φ.symm x)
    | .inr (.inr (.inr (x, y, o))) => .crossing (φ.symm x) (φ.symm y) o
  left_inv := by
    rintro (_ | _ | _ | box)
    · simp [Piece.cross]
    · simp [Piece.cup]
    · simp [Piece.cap]
    · exact congrArg (fun p : Σ s t, Coupon s t => Generator.coupon p.2.2)
        (e.symm_apply_apply ⟨_, _, box⟩)
  right_inv := by
    rintro (f | x | x | ⟨x, y, o⟩) <;> simp [Piece.cross, Piece.cup, Piece.cap, Piece.node]

/-- **Slices are layers.** -/
def layerEquiv (φ : TangleEnd κ ≃ Λ) (e : (Σ s t, Coupon s t) ≃ N) :
    Slice κ Coupon ≃ Layer Λ N where
  toFun x := (x.left.map φ, pieceEquiv φ e x.gen, x.right.map φ)
  invFun l := ⟨l.1.map φ.symm, (pieceEquiv φ e).symm l.2.1, l.2.2.map φ.symm⟩
  left_inv x := by simp [Function.comp_def]
  right_inv l := by simp [Function.comp_def]

variable (φ : TangleEnd κ ≃ Λ) (e : (Σ s t, Coupon s t) ≃ N)

/-- **Straight strands on both sides of a slice are straight strands on both sides of its
layer.** -/
theorem layerEquiv_whisker (x : Slice κ Coupon) (l r : List (TangleEnd κ)) :
    layerEquiv φ e (x.whisker l r) = (layerEquiv φ e x).whisker (l.map φ) (r.map φ) := by
  simp [layerEquiv, Slice.whisker, Layer.whisker]

variable {φ e} {τ : Λ → Λ} {d c : N → List Λ}

/-- The ends of an elementary tangle on its bottom line are the strands that enter its piece. -/
theorem dom_pieceEquiv (hτ : ∀ a, φ a.flip = τ (φ a)) (hd : ∀ p, d (e p) = p.1.map φ)
    (g : Generator κ Coupon) : (pieceEquiv φ e g).dom τ d = g.src.map φ := by
  cases g <;> simp [pieceEquiv, Piece.dom, Generator.src, Piece.cross, Piece.cup, Piece.cap,
    Piece.node, hd, ← hτ]

/-- The ends of an elementary tangle on its top line are the strands that leave its piece. -/
theorem cod_pieceEquiv (hτ : ∀ a, φ a.flip = τ (φ a)) (hc : ∀ p, c (e p) = p.2.1.map φ)
    (g : Generator κ Coupon) : (pieceEquiv φ e g).cod τ c = g.tgt.map φ := by
  cases g <;> simp [pieceEquiv, Piece.cod, Generator.tgt, Piece.cross, Piece.cup, Piece.cap,
    Piece.node, hc, ← hτ]

/-- The strands that enter a slice are those that enter its layer. -/
theorem dom_layerEquiv (hτ : ∀ a, φ a.flip = τ (φ a)) (hd : ∀ p, d (e p) = p.1.map φ)
    (x : Slice κ Coupon) : (layerEquiv φ e x).dom τ d = x.src.map φ := by
  simp [layerEquiv, Layer.dom, dom_pieceEquiv hτ hd, Slice.src]

/-- The strands that leave a slice are those that leave its layer. -/
theorem cod_layerEquiv (hτ : ∀ a, φ a.flip = τ (φ a)) (hc : ∀ p, c (e p) = p.2.1.map φ)
    (x : Slice κ Coupon) : (layerEquiv φ e x).cod τ c = x.tgt.map φ := by
  simp [layerEquiv, Layer.cod, cod_pieceEquiv hτ hc, Slice.tgt]

/-- A word of slices leads from one line to another exactly when its layers do. -/
theorem isPath_map_layerEquiv (hτ : ∀ a, φ a.flip = τ (φ a)) (hd : ∀ p, d (e p) = p.1.map φ)
    (hc : ∀ p, c (e p) = p.2.1.map φ) {t : List (TangleEnd κ)} :
    ∀ {s : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
      Diagram.Layered.IsPath τ d c (s.map φ) (w.map (layerEquiv φ e)) (t.map φ) ↔
        Canon.SlicedTangle.IsPath s w t
  | _, [] => φ.injective.list_map.eq_iff
  | s, x :: w => by
    refine and_congr ?_ ?_
    · rw [dom_layerEquiv hτ hd, φ.injective.list_map.eq_iff, eq_comm]
    · rw [cod_layerEquiv hτ hc]
      exact isPath_map_layerEquiv hτ hd hc

/-- **Sliced diagrams are layered diagrams.** -/
def diagramEquiv (hτ : ∀ a, φ a.flip = τ (φ a)) (hd : ∀ p, d (e p) = p.1.map φ)
    (hc : ∀ p, c (e p) = p.2.1.map φ) (s t : List (TangleEnd κ)) :
    Canon.SlicedTangle κ Coupon s t ≃
      {ls : List (Layer Λ N) // Diagram.Layered.IsPath τ d c (s.map φ) ls (t.map φ)} where
  toFun D := ⟨D.slices.map (layerEquiv φ e), (isPath_map_layerEquiv hτ hd hc).2 D.isPath⟩
  invFun D := ⟨D.1.map (layerEquiv φ e).symm, (isPath_map_layerEquiv hτ hd hc).1 <| by
    simpa [Function.comp_def] using D.2⟩
  left_inv D := by ext1; simp [Function.comp_def]
  right_inv D := by ext1; simp [Function.comp_def]

end Published2.Links.SlicedTangle
