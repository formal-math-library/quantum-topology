/-
Flat steps of drawn diagrams round a polygon in a disc.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions

/-!
# Flat steps round a polygon

Two diagrams with crossings only outside a disc differ inside it by the flow round a strictly
convex polygon in its interior: a birth or a death when one of them is empty there, a saddle when
the polygon is the square between two strands.

* `FloerLinks.edgeFlow`: the segments from a point to another, less those back.
* `FloerLinks.discSegments`: the segments in the disc.
* `FloerLinks.IsFlatStep`: the hypotheses.
* `FloerLinks.netFlow_resolution_eq`: the resolutions differ by the same flow.
-/

namespace FloerLinks

open GlFoam FoamCat

variable {n : ℕ} [NeZero n]

/-- The number of segments of a diagram from `p` to `q`, less that of those from `q` to `p`. -/
noncomputable def edgeFlow (D : DrawnDiagram) (p q : ℝ × ℝ) : ℤ :=
  ∑ e, ((if D.tail e = p ∧ D.head e = q then 1 else 0) -
    if D.tail e = q ∧ D.head e = p then 1 else 0)

/-- The segments of a diagram in a set, as pairs of ends. -/
def discSegments (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | ∃ e, InDisc D U e ∧ x = (D.tail e, D.head e)}

/-- The uncoloured diagrams `D` and `D'` have the same crossings, all outside the disc `U`, and
differ inside by the flow round the strictly convex polygon `P` with inner point `C`, which lies in
the interior and is met by the segments only in sides and corners.  Segments that reach the rim
are in both diagrams. -/
structure IsFlatStep (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) :
    Prop where
  /-- The diagrams agree outside, all crossings being there. -/
  agree : AgreeOutside D D' U D.numCrossings
  /-- They have as many crossings. -/
  card : D'.numCrossings = D.numCrossings
  /-- The corners are in the interior. -/
  corner_mem : ∀ j, P j ∈ interior U
  /-- The inner point is in the disc. -/
  centre_mem : C ∈ U
  /-- The polygon is strictly convex. -/
  convex : ∃ σ, IsConvexFan P C σ ∧ ∀ j, 0 < σ * det2 (P (j + 1) - P j) (P (j - 1) - P j)
  /-- The diagrams differ by the flow round the polygon. -/
  step : ∀ p q, edgeFlow D' p q = edgeFlow D p q + polygonTurns P p q
  /-- Segments of the two diagrams in the disc coincide or meet in common ends. -/
  meet : ∀ s ∈ discSegments D U, ∀ t ∈ discSegments D' U,
    ({s.1, s.2} : Set (ℝ × ℝ)) = {t.1, t.2} ∨
      segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆ ({s.1, s.2} : Set (ℝ × ℝ)) ∩ {t.1, t.2}
  /-- A segment in the disc is a side or meets the polygon at most in corners. -/
  polygon : ∀ s ∈ discSegments D U ∪ discSegments D' U,
    (∃ j, ({s.1, s.2} : Set (ℝ × ℝ)) = {P j, P (j + 1)}) ∨
      convexHull ℝ (Set.range P) ∩ segment ℝ s.1 s.2 ⊆ Set.range P ∩ {s.1, s.2}
  /-- At most three segments leave an interior point. -/
  valence : ∀ p ∈ interior U, Set.ncard {q | (p, q) ∈ discSegments D U ∪ discSegments D' U ∨
    (q, p) ∈ discSegments D U ∪ discSegments D' U} ≤ 3
  /-- A segment in the disc with an end on the rim is in both diagrams. -/
  rim : ∀ s ∈ discSegments D U ∪ discSegments D' U, s.1 ∉ interior U ∨ s.2 ∉ interior U →
    s ∈ discSegments D U ∧ s ∈ discSegments D' U
  /-- A side along which the first diagram does not run forward. -/
  exit_first : ∃ j, edgeFlow D (P j) (P (j + 1)) ≤ 0
  /-- A side along which the second diagram does not run backward. -/
  exit_second : ∃ j, 0 ≤ edgeFlow D' (P j) (P (j + 1))
  /-- A side along which not both run, the first backward and the second forward. -/
  exit_both : ∃ j, 0 ≤ edgeFlow D (P j) (P (j + 1)) ∨ edgeFlow D' (P j) (P (j + 1)) ≤ 0

/-- The flow of a resolution: the segments of the diagram, less those at crossings, and the
ladders. -/
theorem netFlow_resolution_split {D : DrawnDiagram} (hD : D.IsUncoloured) (r : D.State)
    (p q : ℝ × ℝ) :
    (D.resolution r).netFlow p q + ∑ x : Fin D.numCrossings ⊕ Fin D.numCrossings,
        ((if D.tail (Sum.elim D.overEdge D.underEdge x) = p ∧
            D.head (Sum.elim D.overEdge D.underEdge x) = q then 1 else 0) -
          if D.tail (Sum.elim D.overEdge D.underEdge x) = q ∧
            D.head (Sum.elim D.overEdge D.underEdge x) = p then (1 : ℤ) else 0) =
      edgeFlow D p q + ∑ x : Fin D.numCrossings × Fin 8, (D.pieceThickness r (.inr x) : ℤ) *
        ((if D.pieceTail (.inr x) = p ∧ D.pieceHead (.inr x) = q then 1 else 0) -
          if D.pieceTail (.inr x) = q ∧ D.pieceHead (.inr x) = p then 1 else 0) := by
  classical
  rw [D.netFlow_resolution, Fintype.sum_sum_type, edgeFlow, add_right_comm]
  congr 1
  rw [Fintype.sum_of_injective _ D.crossing_injective _
    (fun e => if D.IsPlain e then 0 else (if D.tail e = p ∧ D.head e = q then (1 : ℤ) else 0) -
      if D.tail e = q ∧ D.head e = p then 1 else 0)
    (fun e he => if_pos fun c => ⟨fun h => he ⟨.inl c, h⟩, fun h => he ⟨.inr c, h⟩⟩) ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : D.IsPlain e <;>
      (simp [DrawnDiagram.pieceThickness, DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, he,
        hD e]; try congr 2)
  · rintro (c | c)
    · exact (if_neg fun h : D.IsPlain (D.overEdge c) => (h c).1 rfl).symm
    · exact (if_neg fun h : D.IsPlain (D.underEdge c) => (h c).2 rfl).symm

namespace IsFlatStep

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  (h : IsFlatStep D D' U P C)
include h

/-- The crossings correspond with their ends. -/
theorem corners_eq (c : Fin D.numCrossings) :
    D.tail (D.overEdge c) = D'.tail (D'.overEdge (Fin.cast h.card.symm c)) ∧
    D.head (D.overEdge c) = D'.head (D'.overEdge (Fin.cast h.card.symm c)) ∧
    D.tail (D.underEdge c) = D'.tail (D'.underEdge (Fin.cast h.card.symm c)) ∧
    D.head (D.underEdge c) = D'.head (D'.underEdge (Fin.cast h.card.symm c)) :=
  h.agree.2.2.2.2.2.2.2.2 c _ rfl c.isLt

/-- Corresponding crossings have the same ladders and signs. -/
theorem node_eq (c : Fin D.numCrossings) :
    D.node c = D'.node (Fin.cast h.card.symm c) ∧
      (D.IsPositive c ↔ D'.IsPositive (Fin.cast h.card.symm c)) :=
  node_congr (h.corners_eq c).1 (h.corners_eq c).2.1 (h.corners_eq c).2.2.1 (h.corners_eq c).2.2.2

/-- Resolutions with the same choices have ladders of the same thicknesses. -/
theorem pieceThickness_ladder_eq {r : D.State} {s : D'.State}
    (hrs : SameOuter D D' D.numCrossings r s) (c : Fin D.numCrossings) (i : Fin 8) :
    D'.pieceThickness s (.inr (Fin.cast h.card.symm c, i)) =
      D.pieceThickness r (.inr (c, i)) := by
  rw [pieceThickness_ladder h.agree.2.2.2.2.1, pieceThickness_ladder h.agree.2.2.2.1,
    hrs c (Fin.cast h.card.symm c) rfl c.isLt]

/-- **Resolutions with the same choices differ by the flow round the polygon.** -/
theorem netFlow_resolution_eq {r : D.State} {s : D'.State}
    (hrs : SameOuter D D' D.numCrossings r s) (p q : ℝ × ℝ) :
    (D'.resolution s).netFlow p q = (D.resolution r).netFlow p q + polygonTurns P p q := by
  classical
  have e₁ := netFlow_resolution_split h.agree.2.2.2.1 r p q
  have e₂ := netFlow_resolution_split h.agree.2.2.2.2.1 s p q
  rw [← (Equiv.sumCongr (finCongr h.card.symm) (finCongr h.card.symm)).sum_comp,
    ← (Equiv.prodCongr (finCongr h.card.symm) (Equiv.refl (Fin 8))).sum_comp] at e₂
  have c₁ : ∀ x : Fin D.numCrossings ⊕ Fin D.numCrossings,
      D'.tail (Sum.elim D'.overEdge D'.underEdge
          (Equiv.sumCongr (finCongr h.card.symm) (finCongr h.card.symm) x)) =
        D.tail (Sum.elim D.overEdge D.underEdge x) ∧
      D'.head (Sum.elim D'.overEdge D'.underEdge
          (Equiv.sumCongr (finCongr h.card.symm) (finCongr h.card.symm) x)) =
        D.head (Sum.elim D.overEdge D.underEdge x) := by
    rintro (c | c)
    · exact ⟨(h.corners_eq c).1.symm, (h.corners_eq c).2.1.symm⟩
    · exact ⟨(h.corners_eq c).2.2.1.symm, (h.corners_eq c).2.2.2.symm⟩
  have c₂ : ∀ x : Fin D.numCrossings × Fin 8,
      D'.pieceThickness s (.inr (Equiv.prodCongr (finCongr h.card.symm) (Equiv.refl _) x)) =
        D.pieceThickness r (.inr x) ∧
      D'.pieceTail (.inr (Equiv.prodCongr (finCongr h.card.symm) (Equiv.refl _) x)) =
        D.pieceTail (.inr x) ∧
      D'.pieceHead (.inr (Equiv.prodCongr (finCongr h.card.symm) (Equiv.refl _) x)) =
        D.pieceHead (.inr x) := fun ⟨c, i⟩ =>
    ⟨h.pieceThickness_ladder_eq hrs c i, (congrFun (h.node_eq c).1 _).symm,
      (congrFun (h.node_eq c).1 _).symm⟩
  simp only [fun x => (c₁ x).1, fun x => (c₁ x).2, fun x => (c₂ x).1, fun x => (c₂ x).2.1,
    fun x => (c₂ x).2.2] at e₂
  rw [h.step] at e₂
  linarith

end IsFlatStep

end FloerLinks
