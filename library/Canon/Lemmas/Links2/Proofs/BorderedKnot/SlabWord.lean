import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord
import Canon.Published2.SlicedLayers

/-!
# The word of slabs of a marked sliced diagram

The proofs on bordered knot algebras read a marked sliced diagram as a word of slabs in the
presentation of the ribbon category of tangles.  Officially an oriented sliced diagram gives a word
of layers.  A slab is a layer with the labels of its strands exchanged.

* `Published2.Links.BorderedKnot.slabEquiv`: slabs and layers.
* `Published2.Links.BorderedKnot.slabWord_eq`: the words agree.
-/

open Diagram Diagram.Sliced Diagram.Layered Autonomous.WordCat TangleB
open _root_.BorderedKnot Published2.SlicedLayers

namespace Published2.Links.BorderedKnot

/-- Pieces without nodes correspond to generators of the ribbon category. -/
def pieceEquiv : Piece Bool PEmpty.{1} ≃ Gen RibbonCat.sig where
  toFun
    | .inr (.inl x) => .cap !x
    | .inr (.inr (.inl x)) => .cup !x
    | .inr (.inr (.inr (x, y, p))) => .box (p, !x, !y)
  invFun
    | .cap x => .cap !x
    | .cup x => .cup !x
    | .box (p, x, y) => .cross (!x) (!y) p
  left_inv
    | .inr (.inl x) => by simp [Piece.cap]
    | .inr (.inr (.inl x)) => by simp [Piece.cup]
    | .inr (.inr (.inr (x, y, p))) => by simp [Piece.cross]
  right_inv
    | .cap x => by simp [Piece.cap]
    | .cup x => by simp [Piece.cup]
    | .box (p, x, y) => by simp [Piece.cross]

/-- Layers without nodes correspond to slabs of the ribbon category.  The label `true` of a strand
means upwards in a layer and downwards in a slab. -/
def slabEquiv : Layer Bool PEmpty.{1} ≃ Slab RibbonCat.sig where
  toFun l := ⟨l.1.map not, pieceEquiv l.2.1, l.2.2.map not⟩
  invFun s := (s.left.map not, pieceEquiv.symm s.gen, s.right.map not)
  left_inv l := by simp [Function.comp_def]
  right_inv s := by simp [Function.comp_def]

/-- Vertical strands have no layers. -/
private theorem rowLayers_replicate (p : List Bool) (r : ℕ) (t b : List Bool) :
    rowLayers p (List.replicate r .id) t b = [] := by
  induction r generalizing p t b with
  | zero => rfl
  | succ r ih =>
    rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> try rfl
    exact ih _ _ _

/-- A directed row with one piece other than a vertical strand gives one layer and one slab. -/
private theorem map_rowLayers : ∀ (p : List Bool) {s : List Elementary} {t b : List Bool},
    s.countP (fun e => e ≠ Elementary.id) = 1 → orientedRow s t b = true →
      (rowLayers p s t b).map slabEquiv = (rowSlabs s t b).map (Slab.addLeft (p.map not))
  | _, [], _, _, hc, _ => by simp at hc
  | p, e :: s, t, b, hc, h => by
    by_cases he : e = Elementary.id
    · subst he
      rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [orientedRow] at h
      obtain ⟨rfl, h⟩ := h
      have hc' : s.countP (fun e => e ≠ Elementary.id) = 1 := by simpa using hc
      rw [rowSlabs_id_cons, List.map_map]
      refine (map_rowLayers (p ++ [x]) hc' h).trans (List.map_congr_left fun l _ => ?_)
      simp [Slab.addLeft]
    · obtain ⟨r, rfl⟩ : ∃ r, s = List.replicate r Elementary.id := by
        refine ⟨s.length, List.eq_replicate_iff.2 ⟨rfl, fun a ha => ?_⟩⟩
        simp [he, List.countP_eq_zero] at hc
        exact hc a ha
      have hk : pieceKind (e :: List.replicate r .id) = e := by simp [pieceKind, he]
      have hi : pieceIndex (e :: List.replicate r .id) = 1 := by
        simp [pieceIndex, List.findIdx_cons, he]
      cases e
      case id => exact absurd rfl he
      all_goals
        rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
          simp [orientedRow] at h
        all_goals
          simp [rowLayers, rowLayers_replicate, rowSlabs, slabGen, hk, hi, slabEquiv, pieceEquiv,
            Piece.cross, Piece.cap, Piece.cup, Slab.addLeft, Elementary.ends, h.1]
        all_goals exact Bool.eq_not.2 (Ne.symm h.1)

/-- The slabs and the layers of directed rows. -/
private theorem map_layers : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    (∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) → IsOrientation w o →
      (layers w o).map slabEquiv = slabsOf w o
  | [], [t], _, _ => rfl
  | [], [], _, h => absurd h (by simp [IsOrientation])
  | [], _ :: _ :: _, _, h => absurd h (by simp [IsOrientation])
  | _ :: _, [], _, h => absurd h (by simp [IsOrientation])
  | _ :: _, [_], _, h => absurd h (by simp [IsOrientation])
  | s :: w, t :: b :: o, hc, h => by
    rw [layers, slabsOf, List.map_append, map_layers (fun r hr => hc r (.tail _ hr)) h.2,
      map_rowLayers [] (hc s (.head _)) h.1]
    exact congrArg _ (List.map_id _)

/-- **The word of slabs** of a marked sliced diagram is the official word of layers of the diagram,
with slabs and layers identified, for every marked sliced diagram. -/
theorem slabWord_eq (D : MarkedSlicedDiagram) :
    D.slabWord = (layers D.word D.dir).map slabEquiv :=
  (map_layers D.closed.2 D.oriented).symm

end Published2.Links.BorderedKnot
