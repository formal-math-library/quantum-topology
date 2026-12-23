/-
The kinds of constituents of claspers: those of the proofs and the official ones.
-/
import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Topology.Knot.Clasper.Basic

/-!
# Constituents of claspers

`Canon.Clasper.Constituent` lists the kinds of constituents of graph claspers: nodes, leaves and
disk-leaves.  The official `Clasper.ConstituentKind` lists those of all claspers, with boxes as a
fourth kind.

## Main results

* `Published2.Links.GraphClasper.kindEquiv`: the first type is the second one without the boxes.
* `Published2.Links.GraphClasper.ends_kindEquiv`, `Published2.Links.GraphClasper.model_kindEquiv`:
  both types give a constituent the same number of ends and the same surface.
-/

open Set

namespace Published2.Links.GraphClasper

/-- The kinds of constituents of graph claspers, `Canon.Clasper.Constituent`, are the official kinds
of constituents of claspers, `Clasper.ConstituentKind`, except the boxes. -/
def kindEquiv : Canon.Clasper.Constituent ≃ {k : Clasper.ConstituentKind // k ≠ .box} where
  toFun
    | .node => ⟨.node, by decide⟩
    | .leaf => ⟨.leaf, by decide⟩
    | .diskLeaf => ⟨.diskLeaf, by decide⟩
  invFun
    | ⟨.node, _⟩ => .node
    | ⟨.leaf, _⟩ => .leaf
    | ⟨.diskLeaf, _⟩ => .diskLeaf
    | ⟨.box, h⟩ => absurd rfl h
  left_inv k := by cases k <;> rfl
  right_inv := by rintro ⟨k, hk⟩; cases k <;> first | rfl | exact absurd rfl hk

/-- A constituent has as many ends in both parts of the library. -/
theorem ends_kindEquiv (k : Canon.Clasper.Constituent) : (kindEquiv k).1.ends = k.numEnds := by
  cases k <;> rfl

/-- The surface of a constituent is the same in both parts of the library: the official model, an annulus for
a leaf and a disc otherwise, is the part of the regular neighbourhood of the constituent in the
closed unit disc of the horizontal plane. -/
theorem model_kindEquiv (k : Canon.Clasper.Constituent) :
    (kindEquiv k).1.model = {z | ‖z‖ ≤ 1 ∧ !₂[z.re, z.im, (0 : ℝ)] ∈ k.region} := by
  have hslab : ∀ z : ℂ, ‖z‖ ≤ 1 → !₂[z.re, z.im, (0 : ℝ)] ∈ Canon.Clasper.slab := fun z hz => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  ext z
  cases k with
  | node =>
    have hz : ‖z‖ ≤ 1 → !₂[z.re, z.im, (0 : ℝ)] ∈ Canon.Clasper.Constituent.node.region := fun h =>
      mem_iUnion.2 ⟨0, _, hslab z h, by
        ext i
        simp [Canon.Clasper.nodeTurn]⟩
    simpa [kindEquiv, Clasper.ConstituentKind.model] using hz
  | leaf =>
    have hn : 1 / 2 ≤ ‖z‖ ↔ 1 / 4 ≤ z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re z]
      constructor <;> intro h <;> nlinarith [norm_nonneg z]
    have : ‖z‖ ≤ 1 → (!₂[z.re, z.im, (0 : ℝ)] ∈ Canon.Clasper.Constituent.leaf.region ↔
        1 / 2 ≤ ‖z‖) := fun h => by
      rw [hn]
      exact ⟨fun h' => by simpa using h'.2, fun h' => ⟨hslab z h, by simpa using h'⟩⟩
    simp only [kindEquiv, Clasper.ConstituentKind.model, Equiv.coe_fn_mk, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.2, (this h.2).2 h.1⟩, fun h => ⟨(this h.1).1 h.2, h.1⟩⟩
  | diskLeaf =>
    have hz : ‖z‖ ≤ 1 → !₂[z.re, z.im, (0 : ℝ)] ∈ Canon.Clasper.Constituent.diskLeaf.region :=
      hslab z
    simpa [kindEquiv, Clasper.ConstituentKind.model] using hz

end Published2.Links.GraphClasper
