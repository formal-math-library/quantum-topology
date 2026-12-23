/-
Drawn diagrams moved by an orientation preserving affine map of the plane.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatchStates
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap
import Canon.LinkPoly.FoamEvaluation.Resolution
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Diagrams moved by affine maps

An affine bijection of the plane with positive determinant takes a drawn diagram to a drawn
diagram with the same signs of crossings, and the resolutions of the one to the resolutions of the
other.

* `FloerLinks.OrientedAffine`: such maps.
* `FloerLinks.OrientedAffine.diagram`: the moved diagram.
* `FloerLinks.OrientedAffine.isRenaming_resolution`: the resolutions correspond.
-/

open GlFoam AffineMap

noncomputable section

namespace FloerLinks

/-- An affine bijection of the plane that keeps the orientation. -/
structure OrientedAffine where
  /-- The map. -/
  map : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)
  /-- The factor of areas. -/
  scale : ℝ
  /-- The factor is positive. -/
  scale_pos : 0 < scale
  /-- Areas are multiplied by the factor. -/
  det2_linear : ∀ u v, det2 (map.linear u) (map.linear v) = scale * det2 u v

namespace OrientedAffine

variable (A : OrientedAffine)

/-- The inverse map. -/
def symm : OrientedAffine where
  map := A.map.symm
  scale := A.scale⁻¹
  scale_pos := inv_pos.2 A.scale_pos
  det2_linear u v := by
    have h := A.det2_linear (A.map.symm.linear u) (A.map.symm.linear v)
    show det2 (A.map.linear.symm u) (A.map.linear.symm v) = _
    rw [show A.map.symm.linear = A.map.linear.symm from rfl, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ A.scale_pos.ne', one_mul]

/-- The map as a bijection. -/
abbrev perm : ℝ × ℝ ≃ ℝ × ℝ := A.map.toEquiv

/-- Differences of moved points are moved differences. -/
theorem map_diff (p q : ℝ × ℝ) : A.map p - A.map q = A.map.linear (p - q) :=
  (A.map.toAffineMap.linearMap_vsub p q).symm

/-- Areas of moved vectors. -/
theorem det2_map_diff (p q r s : ℝ × ℝ) :
    det2 (A.map p - A.map q) (A.map r - A.map s) = A.scale * det2 (p - q) (r - s) := by
  rw [A.map_diff, A.map_diff, A.det2_linear]

/-- The map keeps segments. -/
theorem image_segment (p q : ℝ × ℝ) :
    A.map '' segment ℝ p q = segment ℝ (A.map p) (A.map q) :=
  _root_.image_segment ℝ A.map.toAffineMap p q

/-- The map keeps convex hulls. -/
theorem image_convexHull (s : Set (ℝ × ℝ)) :
    A.map '' convexHull ℝ s = convexHull ℝ (A.map '' s) :=
  A.map.toAffineMap.image_convexHull s

/-- The map keeps open segments. -/
theorem image_openSegment (p q : ℝ × ℝ) :
    A.map '' openSegment ℝ p q = openSegment ℝ (A.map p) (A.map q) :=
  _root_.image_openSegment ℝ A.map.toAffineMap p q

/-- The map keeps points halfway between two. -/
theorem map_half (p q : ℝ × ℝ) :
    A.map ((1 / 2 : ℝ) • (p + q)) = (1 / 2 : ℝ) • (A.map p + A.map q) := by
  have h : ((1 / 2 : ℝ) • (p + q)) = AffineMap.lineMap p q (1 / 2 : ℝ) := by
    rw [lineMap_apply_module]; module
  rw [h, show A.map (AffineMap.lineMap p q (1 / 2 : ℝ)) =
    AffineMap.lineMap (A.map p) (A.map q) (1 / 2 : ℝ) from
      A.map.toAffineMap.apply_lineMap p q _, lineMap_apply_module]
  module

/-- The image of four points. -/
theorem image_four (a b c d : ℝ × ℝ) :
    A.map '' ({a, b, c, d} : Set (ℝ × ℝ)) = {A.map a, A.map b, A.map c, A.map d} := by
  simp only [Set.image_insert_eq, Set.image_singleton]

/-- The moved diagram. -/
abbrev diagram (D : DrawnDiagram) : DrawnDiagram where
  numEdges := D.numEdges
  tail e := A.map (D.tail e)
  head e := A.map (D.head e)
  colour := D.colour
  colour_pos := D.colour_pos
  tail_ne_head e h := D.tail_ne_head e (A.map.injective h)
  existsUnique_next e := by
    simpa only [A.map.injective.eq_iff] using D.existsUnique_next e
  existsUnique_prev e := by
    simpa only [A.map.injective.eq_iff] using D.existsUnique_prev e
  colour_next e e' h := D.colour_next e e' (A.map.injective h)
  numCrossings := D.numCrossings
  overEdge := D.overEdge
  underEdge := D.underEdge
  crossing_injective := D.crossing_injective
  crosses c := by
    obtain ⟨h₁, h₂⟩ := D.crosses c
    refine ⟨?_, ?_⟩
    · rw [A.det2_map_diff]
      exact mul_ne_zero A.scale_pos.ne' h₁
    · rw [← A.image_openSegment, ← A.image_openSegment, ← Set.image_inter A.map.injective]
      exact h₂.image _
  meet e e' hne h := by
    rw [← A.image_segment, ← A.image_segment, ← Set.image_inter A.map.injective]
    refine (Set.image_mono (D.meet e e' hne h)).trans ?_
    rw [Set.image_inter A.map.injective, Set.image_pair, Set.image_pair]
  quad_edge c e h h' := by
    rw [← A.image_segment, ← A.image_four, ← A.image_convexHull,
      ← Set.image_inter A.map.injective, ← Set.image_pair A.map,
      ← Set.image_inter A.map.injective]
    exact Set.image_mono (D.quad_edge c e h h')
  quad_quad c c' h := by
    rw [← A.image_four, ← A.image_four, ← A.image_convexHull, ← A.image_convexHull,
      ← Set.image_inter A.map.injective, ← Set.image_inter A.map.injective]
    exact Set.image_mono (D.quad_quad c c' h)

variable (D : DrawnDiagram)

/-- Two diagrams with the same segments and crossings are equal. -/
theorem diagram_congr {n m : ℕ} {col : Fin n → ℕ} {t t' h h' : Fin n → ℝ × ℝ}
    {o u : Fin m → Fin n} (ht : t = t') (hh : h = h') {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀}
    {q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ q₁₀} :
    (⟨n, t, h, col, p₁, p₂, p₃, p₄, p₅, m, o, u, p₆, p₇, p₈, p₉, p₁₀⟩ : DrawnDiagram) =
      ⟨n, t', h', col, q₁, q₂, q₃, q₄, q₅, m, o, u, q₆, q₇, q₈, q₉, q₁₀⟩ := by
  subst ht hh
  rfl

/-- Moving back undoes moving. -/
theorem diagram_symm_diagram : A.symm.diagram (A.diagram D) = D := by
  obtain ⟨n, t, h, col, _, _, _, _, _, m, o, u, _, _, _, _, _⟩ := D
  exact diagram_congr (funext fun e => A.map.symm_apply_apply _)
    (funext fun e => A.map.symm_apply_apply _)

/-- Moving undoes moving back. -/
theorem diagram_diagram_symm : A.diagram (A.symm.diagram D) = D := by
  obtain ⟨n, t, h, col, _, _, _, _, _, m, o, u, _, _, _, _, _⟩ := D
  exact diagram_congr (funext fun e => A.map.apply_symm_apply _)
    (funext fun e => A.map.apply_symm_apply _)

/-- The moved diagram is uncoloured with the diagram. -/
theorem isUncoloured_diagram : (A.diagram D).IsUncoloured ↔ D.IsUncoloured := Iff.rfl

/-- The signs stay. -/
theorem isPositive_diagram (c : Fin D.numCrossings) :
    (A.diagram D).IsPositive c ↔ D.IsPositive c := by
  show 0 < det2 (A.map (D.head _) - A.map (D.tail _)) (A.map (D.head _) - A.map (D.tail _)) ↔ _
  rw [A.det2_map_diff, mul_pos_iff_of_pos_left A.scale_pos]
  rfl

/-- Plain segments stay plain. -/
theorem isPlain_diagram (e : Fin D.numEdges) : (A.diagram D).IsPlain e ↔ D.IsPlain e := Iff.rfl

/-- The left strands stay. -/
theorem leftStrand_diagram (c : Fin D.numCrossings) :
    (A.diagram D).leftStrand c = D.leftStrand c := by
  classical
  exact if_congr (A.isPositive_diagram D c) rfl rfl

/-- The right strands stay. -/
theorem rightStrand_diagram (c : Fin D.numCrossings) :
    (A.diagram D).rightStrand c = D.rightStrand c := by
  classical
  exact if_congr (A.isPositive_diagram D c) rfl rfl

/-- The colours on the left stay. -/
theorem leftColour_diagram (c : Fin D.numCrossings) :
    (A.diagram D).leftColour c = D.leftColour c :=
  congrArg D.colour (A.leftStrand_diagram D c)

/-- The colours on the right stay. -/
theorem rightColour_diagram (c : Fin D.numCrossings) :
    (A.diagram D).rightColour c = D.rightColour c :=
  congrArg D.colour (A.rightStrand_diagram D c)

/-- The ladders are moved. -/
theorem node_diagram (c : Fin D.numCrossings) (j : Fin 8) :
    (A.diagram D).node c j = A.map (D.node c j) := by
  have hh : ∀ P Q : ℝ × ℝ, halfway P Q = (1 / 2 : ℝ) • (P + Q) := fun P Q => by
    ext <;> simp [halfway] <;> ring
  have hc : ∀ a b c d : ℝ × ℝ,
      ladderCentre a b c d = halfway (halfway a b) (halfway c d) := fun a b c d => by
    ext <;> simp [ladderCentre, halfway] <;> ring
  have h2 : ∀ P Q : ℝ × ℝ, halfway (A.map P) (A.map Q) = A.map (halfway P Q) := fun P Q => by
    rw [hh, hh, A.map_half]
  unfold DrawnDiagram.node
  rw [A.leftStrand_diagram, A.rightStrand_diagram]
  fin_cases j <;>
    simp [ladderNode, hc, h2]

/-- The correspondence of the states. -/
def stateEquiv : D.State ≃ (A.diagram D).State :=
  Equiv.piCongrRight fun c =>
    finCongr (by rw [A.leftColour_diagram, A.rightColour_diagram])

/-- Corresponding states make the same choices. -/
theorem val_stateEquiv (r : D.State) (c : Fin D.numCrossings) :
    (A.stateEquiv D r c : ℕ) = r c := rfl

/-- Pieces of corresponding resolutions correspond. -/
theorem piece_diagram (r : D.State) (x : D.Piece) :
    (A.diagram D).pieceTail x = A.map (D.pieceTail x) ∧
      (A.diagram D).pieceHead x = A.map (D.pieceHead x) ∧
      (A.diagram D).pieceThickness (A.stateEquiv D r) x = D.pieceThickness r x := by
  rcases x with e | ⟨c, i⟩
  · refine ⟨rfl, rfl, ?_⟩
    classical
    exact if_congr (A.isPlain_diagram D e) rfl rfl
  · refine ⟨A.node_diagram D c _, A.node_diagram D c _, ?_⟩
    show ladderLabel ((A.diagram D).leftColour c) ((A.diagram D).rightColour c)
      ((A.diagram D).rightColour c - (A.diagram D).leftColour c + (r c : ℕ)) i = _
    rw [A.leftColour_diagram, A.rightColour_diagram]
    rfl

/-- **The resolutions correspond**: the map takes a resolution to the resolution of the moved
diagram. -/
theorem isRenaming_resolution (r : D.State) :
    PlaneWeb.IsRenaming A.perm (D.resolution r)
      ((A.diagram D).resolution (A.stateEquiv D r)) := by
  have hsurj : ∀ (E : DrawnDiagram) (R : E.State) (x : E.Piece), E.pieceThickness R x ≠ 0 →
      ∃ i, E.pieceAt R i = x := by
    intro E R x hx
    have hmem : E.pieceNumber x ∈ E.present R := by
      simp [DrawnDiagram.present, hx]
    obtain ⟨i, hi⟩ : E.pieceNumber x ∈ Set.range ((E.present R).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact ⟨i, by rw [DrawnDiagram.pieceAt, hi, Equiv.symm_apply_apply]⟩
  refine ⟨fun e => ?_, fun e' => ?_, fun e => A.map_half _ _,
    fun p a b c _ _ _ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := A.piece_diagram D r (D.pieceAt r e)
    obtain ⟨i, hi⟩ := hsurj (A.diagram D) (A.stateEquiv D r) (D.pieceAt r e)
      (by rw [h₃]; exact D.pieceThickness_pieceAt r e)
    refine ⟨i, ?_, ?_, ?_⟩
    · show (A.diagram D).pieceTail _ = _
      rw [hi, h₁]; rfl
    · show (A.diagram D).pieceHead _ = _
      rw [hi, h₂]; rfl
    · show (A.diagram D).pieceThickness _ _ = _
      rw [hi, h₃]; rfl
  · set x := (A.diagram D).pieceAt (A.stateEquiv D r) e' with hx
    obtain ⟨h₁, h₂, h₃⟩ := A.piece_diagram D r x
    obtain ⟨i, hi⟩ := hsurj D r x
      (by rw [← h₃]; exact (A.diagram D).pieceThickness_pieceAt _ e')
    refine ⟨i, ?_, ?_, ?_⟩
    · show (A.diagram D).pieceTail x = A.map (D.pieceTail _)
      rw [h₁, hi]
    · show (A.diagram D).pieceHead x = A.map (D.pieceHead _)
      rw [h₂, hi]
    · show (A.diagram D).pieceThickness _ x = D.pieceThickness r _
      rw [h₃, hi]
  · show TurnsLeft _ _ _ ↔ TurnsLeft (A.map _ - A.map _) (A.map _ - A.map _) (A.map _ - A.map _)
    simp only [TurnsLeft, A.det2_map_diff, mul_pos_iff_of_pos_left A.scale_pos]

end OrientedAffine

end FloerLinks

end
