/-
The boxes of a diagram, read off the labels of a page.
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.Supplements.GraphHQFT.ListedOnce

/-!
# Boxes and labels

The place of a box on the page of a diagram depends on the numbers of slots of the boxes.  On a
labelled page these are the numbers of labels.

## Main definitions

* `FurtherTheory.GraphHQFT.firstSlot`: the first slot of a box on a labelled page.
* `FurtherTheory.GraphHQFT.pageBox`: the drawn box on a labelled page.

## Main results

* `Supplements.drawnBox_labels`: the two drawings of a box agree.
-/

open Set FieldTheoryResults.SurgeryHQFT

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

section Page

variable {α κ : Type*} [DecidableEq κ] (l : κ → List α) (page : List (κ ⊕ α)) (c : κ)

/-- What stands to the left of the box `c` on a page of boxes and strands. -/
def leftOf : List (κ ⊕ α) :=
  page.takeWhile fun a => a.getLeft? ≠ some c

/-- The first slot of the box `c` on a page, where `l c` are the labels of its slots. -/
def firstSlot : ℕ :=
  (pageLabels l (leftOf page c)).length

/-- The edge of the box `c` on a page: over its slots, or in the gap before the next slot if it has
none.  Such edges stand in their order in a gap. -/
def labelEdge (s : ℝ) : ℝ :=
  firstSlot l page c + match (l c).length with
    | 0 => ((leftOf page c).length + s / 2) / (4 * page.length) - 5 / 8
    | r + 1 => s * (r + 3 / 4) - 3 / 8

/-- The drawn box `c` on a page, from its lower edge with the labels `l false` to its upper edge
with the labels `l true`. -/
def pageBox (n : ℕ) (l : Bool → κ → List α) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint n ((AffineMap.lineMap (labelEdge (l false) page c q.1) (labelEdge (l true) page c q.1)
    (Real.smoothTransition (3 * q.2.1 - 1)) : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
      (Real.pi / 4 * (1 - 2 * q.2.1))

end Page

end FurtherTheory.GraphHQFT

namespace Supplements

open FurtherTheory.GraphHQFT

section Page

variable {α κ : Type*} [DecidableEq κ] (l : κ → List α) (page : List (κ ⊕ α)) (c : κ)

/-- The number of labels on an edge of a page. -/
theorem sum_map_length {α κ : Type*} (l : κ → List α) (page : List (κ ⊕ α)) {w : κ → ℕ}
    (h : ∀ c, (l c).length = w c) :
    ((page.map Sum.getLeft?).map fun a => a.elim 1 w).sum = (pageLabels l page).length := by
  rw [pageLabels, List.length_flatMap, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  cases a <;> simp [h]

theorem leftBoxes_map : leftBoxes (page.map Sum.getLeft?) c = (leftOf page c).map Sum.getLeft? := by
  rw [leftBoxes, leftOf, List.takeWhile_map]
  rfl

theorem slotsBefore_eq_firstSlot {w : κ → ℕ} (h : ∀ c, (l c).length = w c) :
    slotsBefore w (page.map Sum.getLeft?) c = firstSlot l page c := by
  rw [slotsBefore, leftBoxes_map, sum_map_length l _ h, firstSlot]

theorem boxEdge_eq_labelEdge {w : κ → ℕ} (h : ∀ c, (l c).length = w c) (s : ℝ) :
    boxEdge w (page.map Sum.getLeft?) c s = labelEdge l page c s := by
  rw [boxEdge, labelEdge, slotsBefore_eq_firstSlot l page c h, leftBoxes_map, List.length_map,
    List.length_map, h]
  cases w c <;> rfl

/-- The box drawn over slots is the one drawn over labels. -/
theorem drawnBox_eq_pageBox (n : ℕ) (l : Bool → κ → List α) {w : Bool → κ → ℕ}
    (h : ∀ top c, (l top c).length = w top c) (q : ℝ × ℝ × ℝ) :
    drawnBox (page.map Sum.getLeft?) c n w q = pageBox page c n l q := by
  rw [drawnBox, pageBox, boxEdge_eq_labelEdge _ _ _ (h false), boxEdge_eq_labelEdge _ _ _ (h true)]

end Page

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} (t : P.TrackSystem)
  (turn : P.graph.Turn → G × Bool) {l : ℕ}

/-- A box has a label for each of its slots. -/
theorem length_labels_eq_width (top : Bool) (c : P.Box l) :
    (GGraph.labels φ t turn top c).length = boxWidth P top c := by
  rcases c with (c | a) | i
  · exact List.length_ofFn
  · rw [GGraph.labels, boxWidth]
    cases a.1.2 == top <;> rfl
  · rfl

variable (top : Bool) (page : List (P.Box l ⊕ (G × (Fin P.graph.arcs ⊕ Fin l) × Bool)))
  (c : P.Box l)

theorem drawnBox_labels (n : ℕ) (q : ℝ × ℝ × ℝ) :
    drawnBox (page.map Sum.getLeft?) c n (boxWidth P) q =
      pageBox page c n (GGraph.labels φ t turn) q :=
  drawnBox_eq_pageBox _ _ _ _ (length_labels_eq_width t turn) q

theorem slotsBefore_labels : slotsBefore (boxWidth P top) (page.map Sum.getLeft?) c =
    firstSlot (GGraph.labels φ t turn top) page c :=
  slotsBefore_eq_firstSlot _ _ _ (length_labels_eq_width t turn top)

theorem sum_width_labels : ((page.map Sum.getLeft?).map fun a => a.elim 1 (boxWidth P top)).sum =
    (pageLabels (GGraph.labels φ t turn top) page).length :=
  sum_map_length _ _ (length_labels_eq_width t turn top)

end Supplements

namespace FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing

open Supplements

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} {Q : SurgeryPresentation P}
  (D : Q.Drawing φ)

theorem drawnBox_eq (c) (q : ℝ × ℝ × ℝ) : drawnBox D.boxes c D.slots (boxWidth P) q =
    pageBox D.page c D.slots (GGraph.labels φ D.tracks D.turn) q :=
  D.page_eq ▸ drawnBox_labels D.tracks D.turn D.page c D.slots q

theorem slotsBefore_eq (top : Bool) (c) : slotsBefore (boxWidth P top) D.boxes c =
    firstSlot (GGraph.labels φ D.tracks D.turn top) D.page c :=
  D.page_eq ▸ slotsBefore_labels D.tracks D.turn top D.page c

theorem nodup_page : (D.page.filterMap Sum.getLeft?).Nodup :=
  (nodup_and_mem D.page_eq D.existsUnique_boxes).1

theorem mem_page (c) : .inl c ∈ D.page :=
  (nodup_and_mem D.page_eq D.existsUnique_boxes).2 c

end FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing

end
