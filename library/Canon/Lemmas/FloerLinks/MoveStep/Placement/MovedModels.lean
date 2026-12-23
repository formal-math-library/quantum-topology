/-
Models scaled into another round disc.
-/
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Pictures

/-!
# Scaled models

A dilation of the plane takes tangles with maps of a move whatever lies outside to such tangles
in the image disc.

## Main definitions and results

* `FloerLinks.MovePlacement.dilation`: the dilation between two round discs.
* `FloerLinks.MovePlacement.HasLocalMaps.moved`: moved tangles have maps of the move.
* `FloerLinks.MovePlacement.IsArcIndex.moved`: the arcs of a moved tangle.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The dilation that takes the disc of radius `r` about `c` to that of radius `r'` about `c'`, as
an oriented affine map. -/
def dilation (c c' : ℝ × ℝ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : OrientedAffine where
  map := (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (-c)).trans
    ((LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) (r' / r) (div_pos hr' hr).ne').toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ (ℝ × ℝ) c'))
  scale := (r' / r) ^ 2
  scale_pos := pow_pos (div_pos hr' hr) 2
  det2_linear u v := by
    show det2 ((r' / r) • u) ((r' / r) • v) = _
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

variable {c c' : ℝ × ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')

theorem dilation_apply (x : ℝ × ℝ) :
    (dilation c c' hr hr').map x = dilate c c' r r' x := by
  show c' + (r' / r) • (-c + x) = _
  rw [dilate, neg_add_eq_sub]

/-- The dilation takes the one disc onto the other. -/
theorem image_dilation :
    (dilation c c' hr hr').map '' roundDisc c r = roundDisc c' r' := by
  ext y
  obtain ⟨x, rfl⟩ := (dilation c c' hr hr').map.surjective y
  rw [(dilation c c' hr hr').map.injective.mem_set_image, dilation_apply, mem_roundDisc_iff hr.le,
    mem_roundDisc_iff hr'.le, norm_planeVector_dilate hr hr', div_mul_eq_mul_div,
    div_le_iff₀ hr, mul_le_mul_iff_right₀ hr']

variable (A : OrientedAffine) {S S' : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- A point of a moved segment. -/
theorem edgePoint_diagram (e : Fin S.numEdges) (τ : ℝ) :
    edgePoint (A.diagram S) e τ = A.map (edgePoint S e τ) :=
  (A.map.toAffineMap.apply_lineMap _ _ _).symm

/-- Moved tangles have maps of the move. -/
theorem HasLocalMaps.moved {N : ℕ} (h : HasLocalMaps N S S' U) :
    HasLocalMaps N (A.diagram S) (A.diagram S') (A.map '' U) := by
  intro E E' m hag hs hs'
  obtain ⟨F, rfl⟩ : ∃ F, A.diagram F = E := ⟨A.symm.diagram E, A.diagram_diagram_symm E⟩
  obtain ⟨F', rfl⟩ : ∃ F', A.diagram F' = E' := ⟨A.symm.diagram E', A.diagram_diagram_symm E'⟩
  have hU : A.symm.map '' (A.map '' U) = U := by
    rw [image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, image_id']
  have h₁ := A.symm.agreeOutside_diagram hag
  have h₂ := A.symm.sameInside_diagram hs
  have h₃ := A.symm.sameInside_diagram hs'
  rw [hU] at h₁ h₂ h₃
  simp only [A.diagram_symm_diagram] at h₁ h₂ h₃
  obtain ⟨f, hf⟩ := h F F' m h₁ h₂ h₃
  exact ⟨A.chainMap f, A.isReidemeisterMap_chainMap hf⟩

/-- A moved diagram has its crossings apart. -/
theorem crossingsApart_diagram (h : CrossingsApart S) : CrossingsApart (A.diagram S) :=
  fun e e' he => h e e' (A.map.injective he)

/-- A moved tangle touches the rim only at its ends. -/
theorem touchesRimAtEnds_diagram (h : TouchesRimAtEnds S U) :
    TouchesRimAtEnds (A.diagram S) (A.map '' U) := by
  intro e he
  obtain ⟨h₁, h₂⟩ := h e ((A.inDisc_diagram (D := S) e).1 he)
  rw [A.interior_image]
  refine ⟨h₁.imp (fun h => mem_image_of_mem _ h) ?_, h₂.imp (fun h => mem_image_of_mem _ h) ?_⟩ <;>
    exact fun ⟨e', hn, he'⟩ =>
      ⟨e', fun q => hn ((A.inDisc_diagram (D := S) e').1 q), congrArg A.map he'⟩

/-- The arcs of a moved tangle. -/
theorem IsArcIndex.moved {a : ℕ} {L : Fin a → ℕ} {g : Fin a → ℕ → Fin S.numEdges}
    (h : IsArcIndex S U L g) : IsArcIndex (A.diagram S) (A.map '' U) L g where
  length_pos := h.length_pos
  inDisc i k hk := (A.inDisc_diagram (D := S) _).2 (h.inDisc i k hk)
  isEntry i := ⟨(A.inDisc_diagram (D := S) _).2 (h.isEntry i).1, fun e he q =>
    (h.isEntry i).2 e (A.map.injective he) ((A.inDisc_diagram (D := S) _).1 q)⟩
  next i k hk := congrArg A.map (h.next i k hk)
  isExit i := ⟨(A.inDisc_diagram (D := S) _).2 (h.isExit i).1, fun e he q =>
    (h.isExit i).2 e (A.map.injective he) ((A.inDisc_diagram (D := S) _).1 q)⟩
  cover e he := h.cover e ((A.inDisc_diagram (D := S) e).1 he)
  inj := h.inj

end FloerLinks.MovePlacement

end
