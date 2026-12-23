/-
A polygon with integer vertices that draws the diagram of Piccirillo's knot.
-/
import Canon.Knot.PiccirilloKnot
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.IntegerPolygon
import Canon.Lemmas.Diagram.PolygonFamilies

/-!
# A polygon for the diagram of Piccirillo's knot

The shadow of the polygon lies on the lines parallel to the axes in an orthogonal drawing of the
diagram: every crossing is the midpoint of two edges of length two, the vertices of the upper one
at height `1`, those of the lower one at height `-1`, and the bends are at height `0`.  The
polygon with the negated heights draws the mirror code.

## Main results

* `Knot.PiccirilloPolygon.draws`: the polygon draws `Knot.piccirilloKnotDiagram`.
* `Knot.PiccirilloPolygon.isDiagramOfPolygons_mirror`: with negated heights it draws the mirror.
-/

open Diagram

noncomputable section

namespace Knot

namespace PiccirilloPolygon

/-- The vertices, eight in each row. -/
def vertexRows : Fin 33 → Fin 8 → ℤ × ℤ × ℤ :=
  ![![(48, 73, -1), (48, 71, -1), (48, 69, 1), (48, 67, 1), (48, 65, 1), (48, 63, 1), (48, 61, -1),
      (48, 59, -1)],
    ![(48, 49, 1), (48, 47, 1), (48, 45, 1), (48, 43, 1), (48, 36, 0), (55, 36, -1), (57, 36, -1),
      (59, 36, 1)],
    ![(61, 36, 1), (63, 36, -1), (65, 36, -1), (68, 36, 0), (68, 44, 0), (65, 44, 1), (63, 44, 1),
      (49, 44, -1)],
    ![(47, 44, -1), (45, 44, -1), (43, 44, -1), (41, 44, 1), (39, 44, 1), (37, 44, -1),
      (35, 44, -1), (29, 44, -1)],
    ![(27, 44, -1), (24, 44, 0), (24, 47, -1), (24, 49, -1), (24, 52, 0), (20, 52, 0), (20, 49, 1),
      (20, 47, 1)],
    ![(20, 29, 1), (20, 27, 1), (20, 25, -1), (20, 23, -1), (20, 21, -1), (20, 19, -1),
      (20, 17, -1), (20, 15, -1)],
    ![(20, 12, 0), (27, 12, 1), (29, 12, 1), (31, 12, 1), (33, 12, 1), (52, 12, 0), (52, 15, 1),
      (52, 17, 1)],
    ![(52, 23, 1), (52, 25, 1), (52, 28, 0), (55, 28, -1), (57, 28, -1), (59, 28, 1), (61, 28, 1),
      (64, 28, 0)],
    ![(64, 35, 1), (64, 37, 1), (64, 43, -1), (64, 45, -1), (64, 63, -1), (64, 65, -1),
      (64, 67, -1), (64, 69, -1)],
    ![(64, 72, 0), (49, 72, 1), (47, 72, 1), (44, 72, 0), (44, 69, -1), (44, 67, -1), (44, 65, 1),
      (44, 63, 1)],
    ![(44, 61, -1), (44, 59, -1), (44, 49, 1), (44, 47, 1), (44, 45, 1), (44, 43, 1), (44, 32, 0),
      (40, 32, 0)],
    ![(40, 43, -1), (40, 45, -1), (40, 47, -1), (40, 49, -1), (40, 56, 0), (37, 56, -1),
      (35, 56, -1), (29, 56, -1)],
    ![(27, 56, -1), (12, 56, 0), (12, 29, 1), (12, 27, 1), (12, 21, -1), (12, 19, -1), (12, 16, 0),
      (19, 16, 1)],
    ![(21, 16, 1), (27, 16, 1), (29, 16, 1), (31, 16, 1), (33, 16, 1), (51, 16, -1), (53, 16, -1),
      (55, 16, -1)],
    ![(57, 16, -1), (59, 16, 1), (61, 16, 1), (76, 16, 0), (76, 68, 0), (65, 68, 1), (63, 68, 1),
      (49, 68, -1)],
    ![(47, 68, -1), (45, 68, 1), (43, 68, 1), (37, 68, 1), (35, 68, 1), (32, 68, 0), (32, 64, 0),
      (35, 64, -1)],
    ![(37, 64, -1), (43, 64, -1), (45, 64, -1), (47, 64, -1), (49, 64, -1), (63, 64, 1),
      (65, 64, 1), (72, 64, 0)],
    ![(72, 24, 0), (61, 24, 1), (59, 24, 1), (57, 24, -1), (55, 24, -1), (53, 24, -1),
      (51, 24, -1), (29, 24, 1)],
    ![(27, 24, 1), (21, 24, 1), (19, 24, 1), (16, 24, 0), (16, 27, 1), (16, 29, 1), (16, 48, 0),
      (19, 48, -1)],
    ![(21, 48, -1), (23, 48, 1), (25, 48, 1), (27, 48, -1), (29, 48, -1), (35, 48, -1),
      (37, 48, -1), (39, 48, 1)],
    ![(41, 48, 1), (43, 48, -1), (45, 48, -1), (47, 48, -1), (49, 48, -1), (52, 48, 0),
      (52, 60, 0), (49, 60, 1)],
    ![(47, 60, 1), (45, 60, 1), (43, 60, 1), (37, 60, 1), (35, 60, 1), (29, 60, 1), (27, 60, 1),
      (4, 60, 0)],
    ![(4, 8, 0), (27, 8, -1), (29, 8, -1), (32, 8, 0), (32, 11, -1), (32, 13, -1), (32, 15, -1),
      (32, 17, -1)],
    ![(32, 20, 0), (29, 20, 1), (27, 20, 1), (21, 20, 1), (19, 20, 1), (13, 20, 1), (11, 20, 1),
      (8, 20, 0)],
    ![(8, 28, 0), (11, 28, -1), (13, 28, -1), (15, 28, -1), (17, 28, -1), (19, 28, -1),
      (21, 28, -1), (27, 28, -1)],
    ![(29, 28, -1), (36, 28, 0), (36, 43, 1), (36, 45, 1), (36, 47, 1), (36, 49, 1), (36, 55, 1),
      (36, 57, 1)],
    ![(36, 59, -1), (36, 61, -1), (36, 63, 1), (36, 65, 1), (36, 67, -1), (36, 69, -1),
      (36, 76, 0), (47, 76, 1)],
    ![(49, 76, 1), (80, 76, 0), (80, 8, 0), (60, 8, 0), (60, 15, -1), (60, 17, -1), (60, 23, -1),
      (60, 25, -1)],
    ![(60, 27, -1), (60, 29, -1), (60, 35, -1), (60, 37, -1), (60, 40, 0), (56, 40, 0),
      (56, 37, 1), (56, 35, 1)],
    ![(56, 29, 1), (56, 27, 1), (56, 25, 1), (56, 23, 1), (56, 17, 1), (56, 15, 1), (56, 4, 0),
      (28, 4, 0)],
    ![(28, 7, 1), (28, 9, 1), (28, 11, -1), (28, 13, -1), (28, 15, -1), (28, 17, -1), (28, 19, -1),
      (28, 21, -1)],
    ![(28, 23, -1), (28, 25, -1), (28, 27, 1), (28, 29, 1), (28, 43, 1), (28, 45, 1), (28, 47, 1),
      (28, 49, 1)],
    ![(28, 55, 1), (28, 57, 1), (28, 59, -1), (28, 61, -1), (28, 80, 0), (48, 80, 0), (48, 77, -1),
      (48, 75, -1)]]

/-- The vertices of the polygon. -/
def vertex (i : Fin (263 + 1)) : ℤ × ℤ × ℤ :=
  vertexRows ⟨i.val / 8, by omega⟩ ⟨i.val % 8, by omega⟩

/-- For an edge through a crossing the other edge through it, for the others the edge itself,
eight in each row. -/
def partnerRows : Fin 33 → Fin 8 → Fin (263 + 1) :=
  ![![73, 1, 119, 3, 131, 5, 167, 7],
    ![163, 9, 23, 11, 12, 230, 14, 226],
    ![16, 64, 18, 19, 20, 66, 22, 10],
    ![24, 84, 26, 88, 28, 202, 30, 252],
    ![32, 33, 153, 35, 36, 37, 151, 39],
    ![197, 41, 145, 43, 187, 45, 103, 47],
    ![48, 242, 50, 180, 52, 53, 109, 55],
    ![141, 57, 58, 232, 60, 224, 62, 63],
    ![17, 65, 21, 67, 133, 69, 117, 71],
    ![72, 0, 74, 75, 121, 77, 129, 79],
    ![169, 81, 161, 83, 25, 85, 86, 87],
    ![27, 89, 159, 91, 92, 206, 94, 256],
    ![96, 97, 193, 99, 189, 101, 102, 46],
    ![104, 244, 106, 182, 108, 54, 110, 236],
    ![112, 220, 114, 115, 116, 70, 118, 2],
    ![120, 76, 122, 212, 124, 125, 126, 210],
    ![128, 78, 130, 4, 132, 68, 134, 135],
    ![136, 222, 138, 234, 140, 56, 142, 248],
    ![144, 42, 146, 147, 195, 149, 150, 38],
    ![152, 34, 154, 254, 156, 204, 158, 90],
    ![160, 82, 162, 8, 164, 165, 166, 6],
    ![168, 80, 170, 208, 172, 258, 174, 175],
    ![176, 240, 178, 179, 51, 181, 107, 183],
    ![184, 246, 186, 44, 188, 100, 190, 191],
    ![192, 98, 194, 148, 196, 40, 198, 250],
    ![200, 201, 29, 203, 157, 205, 93, 207],
    ![171, 209, 127, 211, 123, 213, 214, 262],
    ![216, 217, 218, 219, 113, 221, 137, 223],
    ![61, 225, 15, 227, 228, 229, 13, 231],
    ![59, 233, 139, 235, 111, 237, 238, 239],
    ![177, 241, 49, 243, 105, 245, 185, 247],
    ![143, 249, 199, 251, 31, 253, 155, 255],
    ![95, 257, 173, 259, 260, 261, 215, 263]]

/-- The other edge at the crossing of an edge. -/
def partner (i : Fin (263 + 1)) : Fin (263 + 1) :=
  partnerRows ⟨i.val / 8, by omega⟩ ⟨i.val % 8, by omega⟩

/-- The edges with the lower passages. -/
def lowerEdge : Fin piccirilloKnotDiagram.numCrossings → Fin (263 + 1) :=
  ![0, 6, 13, 17, 23, 25, 29, 31, 34, 42, 44, 46, 59, 66, 68, 70, 76, 80, 88, 90, 93, 95, 100, 109,
    111, 119, 127, 129, 131, 139, 141, 151, 155, 157, 161, 163, 177, 180, 182, 193, 195, 197, 199,
    208, 212, 220, 222, 224, 226, 242, 244, 246, 248, 258, 262]

/-- The edges with the upper passages. -/
def upperEdge : Fin piccirilloKnotDiagram.numCrossings → Fin (263 + 1) :=
  ![73, 167, 230, 64, 10, 84, 202, 252, 153, 145, 187, 103, 232, 21, 133, 117, 121, 169, 27, 159,
    206, 256, 189, 54, 236, 2, 210, 78, 4, 234, 56, 38, 254, 204, 82, 8, 240, 51, 107, 98, 148, 40,
    250, 171, 123, 113, 137, 61, 15, 49, 105, 185, 143, 173, 215]

/-- The directions of the lower passages. -/
def lowerDirection : Fin piccirilloKnotDiagram.numCrossings → ℤˣ := fun _ => -1

set_option maxRecDepth 100000 in
/-- An edge with a partner goes through a crossing with it. -/
theorem partner_spec : ∀ i, partner i = i ∨ ∃ c,
    (lowerEdge c = i ∧ upperEdge c = partner i) ∨
      (lowerEdge c = partner i ∧ upperEdge c = i) := by
  decide +kernel

/-- Two edges are apart, follow one another or are partners. -/
abbrev ApartOrPartner (i j : Fin (263 + 1)) : Prop :=
  IntPolygon.SegmentsApart (vertex i) (vertex (i + 1)) (vertex j) (vertex (j + 1)) ∨
    (j = i + 1 ∧ IntPolygon.Corner vertex i) ∨ (i = j + 1 ∧ IntPolygon.Corner vertex j) ∨
    partner i = j

set_option maxRecDepth 100000 in
/-- The first edges are apart from the later ones, follow them or are their partners. -/
theorem apartOrPartner_low : ∀ i : Fin (263 + 1), (i : ℕ) < 40 → ∀ j, i < j →
    ApartOrPartner i j := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The middle edges are apart from the later ones, follow them or are their partners. -/
theorem apartOrPartner_middle : ∀ i : Fin (263 + 1), 40 ≤ (i : ℕ) ∧ (i : ℕ) < 100 → ∀ j, i < j →
    ApartOrPartner i j := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The last edges are apart from the later ones, follow them or are their partners. -/
theorem apartOrPartner_high : ∀ i : Fin (263 + 1), 100 ≤ (i : ℕ) → ∀ j, i < j →
    ApartOrPartner i j := by
  decide +kernel

/-- Two edges are apart, follow one another or are partners. -/
theorem apart_or_partner (i j : Fin (263 + 1)) (h : i < j) : ApartOrPartner i j :=
  if h1 : (i : ℕ) < 40 then apartOrPartner_low i h1 j h
  else if h2 : (i : ℕ) < 100 then apartOrPartner_middle i ⟨le_of_not_gt h1, h2⟩ j h
  else apartOrPartner_high i (le_of_not_gt h2) j h

set_option maxRecDepth 100000 in
/-- The polygon draws the diagram of Piccirillo's knot. -/
theorem draws :
    IntPolygon.Draws piccirilloKnotDiagram vertex lowerEdge upperEdge lowerDirection where
  horizontal := by decide +kernel
  apart i j hij := by
    rcases apart_or_partner i j hij with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases partner_spec i with h' | ⟨c, h'⟩
      · exact absurd (h'.symm.trans h) hij.ne
      · exact Or.inl ⟨c, h ▸ h'⟩
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := by decide +kernel
  pos := by decide +kernel
  loops := rfl

/-- The vertices with negated heights. -/
def mirrorVertex (i : Fin (263 + 1)) : ℤ × ℤ × ℤ :=
  ((vertex i).1, (vertex i).2.1, -(vertex i).2.2)

/-- The polygon with negated heights draws the mirror code of Piccirillo's knot. -/
theorem isDiagramOfPolygons_mirror {s : ℝ} (hs : 0 < s) :
    piccirilloKnotDiagram.mirror.IsDiagramOfPolygons
      fun _ : Fin 1 => IntPolygon.vertices s mirrorVertex := by
  have e : (fun _ : Fin 1 => IntPolygon.vertices s mirrorVertex) =
      fun j i => Knot.mirrorMap ((fun _ : Fin 1 => IntPolygon.vertices s vertex) j i) := by
    funext _ i
    have h : ∀ x : EuclideanSpace ℝ (Fin 3), Knot.mirrorMap x = !₂[x 0, x 1, -x 2] :=
      fun _ => rfl
    ext k
    rw [h]
    fin_cases k <;> simp [IntPolygon.vertices, mirrorVertex]
  exact e ▸ (draws.isDiagramOfPolygons hs).mirror

end PiccirilloPolygon

end Knot

end
