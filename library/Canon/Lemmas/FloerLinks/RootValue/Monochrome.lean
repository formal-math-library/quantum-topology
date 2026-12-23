/-
The coefficient of a chain at the oriented resolution coloured by one pigment.
-/
import Canon.Lemmas.FloerLinks.RootValue.Coordinates
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces

/-!
# The root value of a chain

At the oriented resolution of a diagram of strands of colour one all segments can carry one
pigment.  No step at a crossing reaches this colouring or leaves it, as the two strands at a thick
segment carry different pigments.  So the coefficient there vanishes on boundaries, and a class on
this colouring alone is a cycle.

## Main definitions

* `FloerLinks.RootValue.orientedState`: the oriented resolution at every crossing.
* `FloerLinks.RootValue.monochrome`: one pigment on every segment.
* `FloerLinks.RootValue.rootValue`: the coefficient there of a chain of degree zero.

## Main results

* `FloerLinks.RootValue.colourMatrix_stepFoam_into_monochrome`,
  `FloerLinks.RootValue.colourMatrix_stepFoam_from_monochrome`: the entries of steps vanish.
* `FloerLinks.RootValue.rootValue_differential`: the root value vanishes on boundaries.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram}

/-- The oriented resolution at every crossing. -/
noncomputable def orientedState (D : DrawnDiagram) : D.State := fun _ => 0

/-- The oriented resolution has degree zero. -/
theorem stateDegree_orientedState (D : DrawnDiagram) :
    D.stateDegree (orientedState D) = 0 := by
  simp [DrawnDiagram.stateDegree, orientedState]

/-- One pigment on every segment. -/
def monochrome {Γ : PlaneWeb} (a : Fin N) : Fin Γ.numEdges → Finset (Fin N) := fun _ => {a}

/-- The pieces of a crossing of strands of colour one. -/
theorem pieceThickness_ladder (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings)
    (k : Fin 8) : D.pieceThickness r (.inr (c, k)) = ladderLabel 1 1 (r c : ℕ) k := by
  simp [DrawnDiagram.pieceThickness, DrawnDiagram.rung, DrawnDiagram.leftColour,
    DrawnDiagram.rightColour, hD _]

/-- All segments of the oriented resolution have thickness one. -/
theorem thickness_orientedState (hD : D.IsUncoloured)
    (e : Fin (D.resolution (orientedState D)).numEdges) :
    (D.resolution (orientedState D)).thickness e = 1 := by
  show D.pieceThickness _ (D.pieceAt _ e) = 1
  have h := D.pieceThickness_pieceAt (orientedState D) e
  generalize D.pieceAt (orientedState D) e = x at h ⊢
  rcases x with f | ⟨c, k⟩
  · have hp := D.isPlain_of_present _ h
    simp [DrawnDiagram.pieceThickness, hp, hD f]
  · rw [pieceThickness_ladder hD] at h ⊢
    revert h
    fin_cases k <;> simp [orientedState, ladderLabel]

/-- One pigment is a colouring of a web of thickness one. -/
theorem isColouring_monochrome {Γ : PlaneWeb} (h : ∀ e, Γ.thickness e = 1) (a : Fin N) :
    Γ.IsColouring (monochrome a) := by
  classical
  rw [PlaneWeb.isColouring_iff_sum]
  refine ⟨fun e => by rw [h]; rfl, fun p i => ?_⟩
  by_cases hi : i = a
  · have hf := Γ.flow p
    simp only [h, Finset.sum_const, smul_eq_mul, mul_one] at hf
    simp [monochrome, hi, Finset.sum_sub_distrib, Finset.sum_boole, hf]
  · simp [monochrome, hi]

/-- The pigment of a piece present in a resolution coloured by one pigment. -/
theorem pieceColour_monochrome (r : D.State) (a : Fin N) {x : D.Piece}
    (hx : D.pieceThickness r x ≠ 0) : D.pieceColour r (monochrome a) x = {a} := by
  obtain ⟨e, rfl⟩ := D.exists_pieceAt hx
  exact D.pieceColour_pieceAt _ e

variable {r r' : D.State} {P : Fin 4 → ℝ × ℝ}

/-- A membrane colours no step from a thick to an oriented crossing whose strands carry one
pigment above. -/
theorem colourMatrix_membrane_into (hD : D.IsUncoloured)
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P) {c : Fin D.numCrossings}
    (h : (r c : ℕ) = 1) (h' : (r' c : ℕ) = 0)
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D.resolution r').numEdges → Finset (Fin N)} {a : Fin N}
    (h₂ : D.pieceColour r' γ' (.inr (c, 2)) = {a}) (h₃ : D.pieceColour r' γ' (.inr (c, 3)) = {a}) :
    colourMatrix N (membrane hs) γ γ' = 0 := by
  classical
  refine Finset.sum_eq_zero fun y hy => False.elim ?_
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hy
  obtain ⟨b, hb⟩ := exists_membranePigment hs y
  have s := D.isColourStep_of_membrane y hb
  have e₂ := s (.inr (c, 2)) a
  have e₃ := s (.inr (c, 3)) a
  rw [h₂, pieceThickness_ladder hD, pieceThickness_ladder hD, h, h'] at e₂
  rw [h₃, D.pieceColour_of_absent _ (by rw [pieceThickness_ladder hD, h]; rfl),
    pieceThickness_ladder hD, pieceThickness_ladder hD, h, h'] at e₃
  simp only [show ladderLabel 1 1 0 2 = 1 from rfl, show ladderLabel 1 1 1 2 = 2 from rfl,
    Finset.mem_singleton, if_true] at e₂
  simp only [show ladderLabel 1 1 0 3 = 1 from rfl, show ladderLabel 1 1 1 3 = 0 from rfl,
    Finset.mem_singleton, Finset.notMem_empty, if_true, if_false] at e₃
  by_cases hba : b = a
  · rw [if_pos hba] at e₂ e₃
    split_ifs at e₂ <;> omega
  · rw [if_neg hba] at e₃
    omega

/-- A membrane colours no step from an oriented crossing whose strands carry one pigment below to
a thick one. -/
theorem colourMatrix_membrane_from (hD : D.IsUncoloured)
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P) {c : Fin D.numCrossings}
    (h : (r c : ℕ) = 0) (h' : (r' c : ℕ) = 1)
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D.resolution r').numEdges → Finset (Fin N)} {a : Fin N}
    (h₂ : D.pieceColour r γ (.inr (c, 2)) = {a}) (h₃ : D.pieceColour r γ (.inr (c, 3)) = {a}) :
    colourMatrix N (membrane hs) γ γ' = 0 := by
  classical
  refine Finset.sum_eq_zero fun y hy => False.elim ?_
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hy
  obtain ⟨b, hb⟩ := exists_membranePigment hs y
  have s := D.isColourStep_of_membrane y hb
  have e₂ := s (.inr (c, 2)) a
  have e₃ := s (.inr (c, 3)) a
  rw [h₂, pieceThickness_ladder hD, pieceThickness_ladder hD, h, h'] at e₂
  rw [h₃, D.pieceColour_of_absent _ (r := r') (x := .inr (c, 3))
      (by rw [pieceThickness_ladder hD, h']; rfl),
    pieceThickness_ladder hD, pieceThickness_ladder hD, h, h'] at e₃
  simp only [show ladderLabel 1 1 0 2 = 1 from rfl, show ladderLabel 1 1 1 2 = 2 from rfl,
    Finset.mem_singleton, if_true] at e₂
  simp only [show ladderLabel 1 1 0 3 = 1 from rfl, show ladderLabel 1 1 1 3 = 0 from rfl,
    Finset.mem_singleton, Finset.notMem_empty, if_true, if_false] at e₃
  by_cases hba : b = a
  · rw [if_pos hba] at e₂ e₃
    split_ifs at e₂ <;> omega
  · rw [if_neg hba] at e₃
    omega

/-- No step leads to the oriented resolution coloured by one pigment. -/
theorem colourMatrix_stepFoam_into_monochrome (hD : D.IsUncoloured) (a : Fin N)
    {c : Fin D.numCrossings} (hs : D.IsStepAt c r (orientedState D))
    (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) :
    colourMatrix N (D.stepFoam hs) γ (monochrome a) = 0 := by
  by_cases hp : D.IsPositive c
  · have h := (if_pos hp).mp hs.2
    rw [DrawnDiagram.stepFoam, dif_pos hp]
    refine colourMatrix_membrane_into hD _ (c := c) (a := a) (by simpa [orientedState] using h)
      rfl ?_ ?_ <;> refine pieceColour_monochrome _ a ?_ <;>
      simp [pieceThickness_ladder hD, orientedState, ladderLabel]
  · have h := (if_neg hp).mp hs.2
    simp [orientedState] at h

/-- No step leads away from the oriented resolution coloured by one pigment. -/
theorem colourMatrix_stepFoam_from_monochrome (hD : D.IsUncoloured) (a : Fin N)
    {c : Fin D.numCrossings} (hs : D.IsStepAt c (orientedState D) r')
    (γ' : Fin (D.resolution r').numEdges → Finset (Fin N)) :
    colourMatrix N (D.stepFoam hs) (monochrome a) γ' = 0 := by
  by_cases hp : D.IsPositive c
  · have h := (if_pos hp).mp hs.2
    simp [orientedState] at h
  · have h := (if_neg hp).mp hs.2
    rw [DrawnDiagram.stepFoam, dif_neg hp]
    refine colourMatrix_membrane_from hD _ (c := c) (a := a) rfl (by simpa [orientedState] using h)
      ?_ ?_ <;> refine pieceColour_monochrome _ a ?_ <;>
      simp [pieceThickness_ladder hD, orientedState, ladderLabel]

variable (D) in
/-- The coefficient of a chain of degree zero at the oriented resolution coloured by `a`. -/
noncomputable def rootValue (a : Fin N) :
    D.Chain N ℤ 0 →ₗ[SymPoly N ℤ] FractionRing (MvPolynomial (Fin N) ℤ) :=
  chainCoefficient (orientedState D) (stateDegree_orientedState D) (monochrome a)

/-- The root value is an entry of the vector at the oriented resolution. -/
theorem rootValue_apply (a : Fin N) (x : D.Chain N ℤ 0) :
    rootValue D a x = stateVector N D (orientedState D)
      (x ⟨orientedState D, stateDegree_orientedState D⟩) (monochrome a) :=
  rfl

/-- The root value vanishes on boundaries. -/
theorem rootValue_differential (hD : D.IsUncoloured) (a : Fin N) (i : ℤ) (x : D.Chain N ℤ i) :
    rootValue D a (D.differential N ℤ i 0 x) = 0 :=
  chainCoefficient_differential _ (fun _ _ hs γ => colourMatrix_stepFoam_into_monochrome hD a hs γ) x

end FloerLinks.RootValue
