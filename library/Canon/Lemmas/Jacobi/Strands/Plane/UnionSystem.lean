/-
The line system of two diagrams next to each other.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Frame
import Canon.Lemmas.Jacobi.Strands.Plane.Basic
import Canon.Lemmas.Jacobi.Invariance.InsertBlock

/-!
# The line system of a disjoint union

The configurations of a union with given slopes are those of the two parts at common parameters
with one relative vertical translation.  So along its line only the differences of heights between
the parts change, and their rate is the determinant of the two pairs of rates of the parameters.

## Main definitions

* `Jacobi.Strands.unionDiagram`, `Jacobi.Strands.unionHalfEdge`: the union and its half-edges.
* `Jacobi.Strands.leftPart`, `Jacobi.Strands.rightPart`: the configurations of the parts.
* `Jacobi.Strands.unionShift`, `Jacobi.Strands.unionGap`: the relative translation.

## Main results

* `Jacobi.Strands.direction_union`
* `Jacobi.Strands.det_unionGap`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Module
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram TangleDiagram

/-- An affine map of functions on indices that selects the values at given indices. -/
def selectCoord {A B : Type*} (f : A → B) : (B → ℝ) →ᵃ[ℝ] (A → ℝ) :=
  (LinearMap.funLeft ℝ ℝ f).toAffineMap

theorem selectCoord_apply {A B : Type*} (f : A → B) (x : B → ℝ) (a : A) :
    selectCoord f x a = x (f a) := rfl

variable {t₁ s₁ t₂ s₂ n : ℕ}

/-- The half-edges of a union. -/
def unionHalfEdge : HalfEdge (Fin t₁) (Fin s₁) ⊕ HalfEdge (Fin t₂) (Fin s₂) ≃
    HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂)) :=
  (sumEquiv _ _ _ _).trans (halfEdgeEquiv finSumFinEquiv finSumFinEquiv)

/-- The union of two diagrams. -/
def unionDiagram (D₁ : Diagram (Fin t₁) (Fin s₁)) (D₂ : Diagram (Fin t₂) (Fin s₂)) :
    Diagram (Fin (t₁ + t₂)) (Fin (s₁ + s₂)) :=
  Invariance.insertBlock finSumFinEquiv finSumFinEquiv D₁ D₂

/-- A vertex of the first part in the union. -/
def leftVertex : Fin t₁ ⊕ Fin s₁ → Fin (t₁ + t₂) ⊕ Fin (s₁ + s₂) :=
  Sum.map (Fin.castAdd t₂) (Fin.castAdd s₂)

/-- A vertex of the second part in the union. -/
def rightVertex : Fin t₂ ⊕ Fin s₂ → Fin (t₁ + t₂) ⊕ Fin (s₁ + s₂) :=
  Sum.map (Fin.natAdd t₁) (Fin.natAdd s₁)

theorem vertexOf_unionHalfEdge_inl (h : HalfEdge (Fin t₁) (Fin s₁)) :
    vertexOf (unionHalfEdge (t₂ := t₂) (s₂ := s₂) (Sum.inl h)) = leftVertex (vertexOf h) := by
  rcases h with ⟨a, i⟩ | l <;> simp [unionHalfEdge, leftVertex, vertexOf]

theorem vertexOf_unionHalfEdge_inr (h : HalfEdge (Fin t₂) (Fin s₂)) :
    vertexOf (unionHalfEdge (t₁ := t₁) (s₁ := s₁) (Sum.inr h)) = rightVertex (vertexOf h) := by
  rcases h with ⟨a, i⟩ | l <;> simp [unionHalfEdge, rightVertex, vertexOf]

/-- The first part of a configuration of the union. -/
def leftPart : PlaneCoord (t₁ + t₂) (s₁ + s₂) →ᵃ[ℝ] PlaneCoord t₁ s₁ :=
  selectCoord (Sum.map (fun h => unionHalfEdge (Sum.inl h)) id)

/-- The second part of a configuration of the union. -/
def rightPart : PlaneCoord (t₁ + t₂) (s₁ + s₂) →ᵃ[ℝ] PlaneCoord t₂ s₂ :=
  selectCoord (Sum.map (fun h => unionHalfEdge (Sum.inr h)) id)

variable (p v w : Feet n) (col₁ : Fin s₁ → Fin n) (col₂ : Fin s₂ → Fin n)
  (D₁ : Diagram (Fin t₁) (Fin s₁)) (D₂ : Diagram (Fin t₂) (Fin s₂))

theorem unionDiagram_pair_inl (h : HalfEdge (Fin t₁) (Fin s₁)) :
    (unionDiagram D₁ D₂).pair (unionHalfEdge (Sum.inl h)) =
      unionHalfEdge (Sum.inl (D₁.pair h)) := by
  rw [unionDiagram, Invariance.insertBlock, unionHalfEdge, Equiv.trans_apply, map_pair_apply,
    sum_pair_inl]
  rfl

theorem unionDiagram_pair_inr (h : HalfEdge (Fin t₂) (Fin s₂)) :
    (unionDiagram D₁ D₂).pair (unionHalfEdge (Sum.inr h)) =
      unionHalfEdge (Sum.inr (D₂.pair h)) := by
  rw [unionDiagram, Invariance.insertBlock, unionHalfEdge, Equiv.trans_apply, map_pair_apply,
    sum_pair_inr]
  rfl

theorem planePoint_leftVertex (a : Fin t₁ ⊕ Fin s₁) (i : Fin 3) :
    planePoint p v w (Fin.append col₁ col₂) (leftVertex (t₂ := t₂) a) i =
      (planePoint p v w col₁ a i).comp leftPart := by
  ext x
  rcases a with a | l <;> fin_cases i <;>
    simp [planePoint, footMap, leftVertex, leftPart, selectCoord_apply, unionHalfEdge]

theorem planePoint_rightVertex (a : Fin t₂ ⊕ Fin s₂) (i : Fin 3) :
    planePoint p v w (Fin.append col₁ col₂) (rightVertex (t₁ := t₁) a) i =
      (planePoint p v w col₂ a i).comp rightPart := by
  ext x
  rcases a with a | l <;> fin_cases i <;>
    simp [planePoint, footMap, rightVertex, rightPart, selectCoord_apply, unionHalfEdge]

theorem planeDiff_union_inl (h : HalfEdge (Fin t₁) (Fin s₁)) (i : Fin 3) :
    planeDiff p v w (Fin.append col₁ col₂) (unionDiagram D₁ D₂) (unionHalfEdge (Sum.inl h)) i =
      (planeDiff p v w col₁ D₁ h i).comp leftPart := by
  simp only [planeDiff, unionDiagram_pair_inl, vertexOf_unionHalfEdge_inl, planePoint_leftVertex]
  rfl

theorem planeDiff_union_inr (h : HalfEdge (Fin t₂) (Fin s₂)) (i : Fin 3) :
    planeDiff p v w (Fin.append col₁ col₂) (unionDiagram D₁ D₂) (unionHalfEdge (Sum.inr h)) i =
      (planeDiff p v w col₂ D₂ h i).comp rightPart := by
  simp only [planeDiff, unionDiagram_pair_inr, vertexOf_unionHalfEdge_inr, planePoint_rightVertex]
  rfl

/-- The tails of the union. -/
def unionTails (T₁ : Finset (HalfEdge (Fin t₁) (Fin s₁)))
    (T₂ : Finset (HalfEdge (Fin t₂) (Fin s₂))) :
    Finset (HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂))) :=
  (T₁.disjSum T₂).map unionHalfEdge.toEmbedding

variable {T₁ : Finset (HalfEdge (Fin t₁) (Fin s₁))} {T₂ : Finset (HalfEdge (Fin t₂) (Fin s₂))}

theorem mem_unionTails_inl (h : HalfEdge (Fin t₁) (Fin s₁)) :
    unionHalfEdge (Sum.inl h) ∈ unionTails T₁ T₂ ↔ h ∈ T₁ := by
  simp [unionTails]

theorem mem_unionTails_inr (h : HalfEdge (Fin t₂) (Fin s₂)) :
    unionHalfEdge (Sum.inr h) ∈ unionTails T₁ T₂ ↔ h ∈ T₂ := by
  simp [unionTails]

theorem isEdgeDirection_unionTails (h₁ : D₁.IsEdgeDirection T₁) (h₂ : D₂.IsEdgeDirection T₂) :
    (unionDiagram D₁ D₂).IsEdgeDirection (unionTails T₁ T₂) := by
  intro x
  obtain ⟨h | h, rfl⟩ := unionHalfEdge.surjective x
  · rw [unionDiagram_pair_inl, mem_unionTails_inl, mem_unionTails_inl]
    exact h₁ h
  · rw [unionDiagram_pair_inr, mem_unionTails_inr, mem_unionTails_inr]
    exact h₂ h

variable (T₁ T₂)

/-- The line system of the first part. -/
abbrev leftSystem : LineSystem (HalfEdge (Fin t₁) (Fin s₁)) := planeSystem p v w col₁ D₁ T₁

/-- The line system of the second part. -/
abbrev rightSystem : LineSystem (HalfEdge (Fin t₂) (Fin s₂)) := planeSystem p v w col₂ D₂ T₂

/-- The line system of the union. -/
abbrev unionSystem : LineSystem (HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂))) :=
  planeSystem p v w (Fin.append col₁ col₂) (unionDiagram D₁ D₂) (unionTails T₁ T₂)

theorem num_den_union_inl (h : HalfEdge (Fin t₁) (Fin s₁)) :
    (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).num (unionHalfEdge (Sum.inl h)) =
        ((leftSystem p v w col₁ D₁ T₁).num h).comp leftPart ∧
      (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).den (unionHalfEdge (Sum.inl h)) =
        ((leftSystem p v w col₁ D₁ T₁).den h).comp leftPart := by
  simp only [planeSystem_num, planeSystem_den, tailIn, mem_unionTails_inl, unionDiagram_pair_inl]
  by_cases hh : h ∈ T₁ <;> simp [hh, planeDiff_union_inl]

theorem num_den_union_inr (h : HalfEdge (Fin t₂) (Fin s₂)) :
    (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).num (unionHalfEdge (Sum.inr h)) =
        ((rightSystem p v w col₂ D₂ T₂).num h).comp rightPart ∧
      (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).den (unionHalfEdge (Sum.inr h)) =
        ((rightSystem p v w col₂ D₂ T₂).den h).comp rightPart := by
  simp only [planeSystem_num, planeSystem_den, tailIn, mem_unionTails_inr, unionDiagram_pair_inr]
  by_cases hh : h ∈ T₂ <;> simp [hh, planeDiff_union_inr]

/-- The mean height of the second part over that of the first. -/
def unionGap : PlaneCoord (t₁ + t₂) (s₁ + s₂) →ᵃ[ℝ] ℝ :=
  ((rightSystem p v w col₂ D₂ T₂).norm).comp rightPart -
    ((leftSystem p v w col₁ D₁ T₁).norm).comp leftPart

/-- The first part down and the second up, at mean height zero and with gap one. -/
def unionShift : PlaneCoord (t₁ + t₂) (s₁ + s₂) :=
  Sum.elim (fun h => Sum.elim (fun h₁ => -(s₂ : ℝ) / (s₁ + s₂) * upShift t₁ s₁ (Sum.inl h₁))
    (fun h₂ => (s₁ : ℝ) / (s₁ + s₂) * upShift t₂ s₂ (Sum.inl h₂)) (unionHalfEdge.symm h)) 0

theorem linear_leftPart_unionShift :
    (leftPart (t₂ := t₂) (s₂ := s₂)).linear (unionShift (t₁ := t₁) (s₁ := s₁)) =
      (-(s₂ : ℝ) / (s₁ + s₂)) • upShift t₁ s₁ := by
  funext i
  rcases i with h | i
  · simp [leftPart, selectCoord, LinearMap.funLeft_apply, unionShift]
  · simp [leftPart, selectCoord, LinearMap.funLeft_apply, unionShift, upShift]

theorem linear_rightPart_unionShift :
    (rightPart (t₁ := t₁) (s₁ := s₁)).linear (unionShift (t₂ := t₂) (s₂ := s₂)) =
      ((s₁ : ℝ) / (s₁ + s₂)) • upShift t₂ s₂ := by
  funext i
  rcases i with h | i
  · simp [rightPart, selectCoord, LinearMap.funLeft_apply, unionShift]
  · simp [rightPart, selectCoord, LinearMap.funLeft_apply, unionShift, upShift]

theorem linear_leg_unionShift_left (l : Fin s₁) :
    unionShift (t₁ := t₁) (t₂ := t₂) (s₂ := s₂) (Sum.inl (Sum.inr (Fin.castAdd s₂ l))) =
      -(s₂ : ℝ) / (s₁ + s₂) := by
  have e : (Sum.inr (Fin.castAdd s₂ l) : HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂))) =
      unionHalfEdge (Sum.inl (Sum.inr l)) := by simp [unionHalfEdge]
  simp [unionShift, e, upShift]

theorem linear_leg_unionShift_right (l : Fin s₂) :
    unionShift (t₁ := t₁) (t₂ := t₂) (s₁ := s₁) (Sum.inl (Sum.inr (Fin.natAdd s₁ l))) =
      (s₁ : ℝ) / (s₁ + s₂) := by
  have e : (Sum.inr (Fin.natAdd s₁ l) : HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂))) =
      unionHalfEdge (Sum.inr (Sum.inr l)) := by simp [unionHalfEdge]
  simp [unionShift, e, upShift]

theorem norm_union_apply (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (x : PlaneCoord (t₁ + t₂) (s₁ + s₂)) :
    (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).norm x =
      (s₁ : ℝ) / (s₁ + s₂) * (leftSystem p v w col₁ D₁ T₁).norm (leftPart x) +
        (s₂ : ℝ) / (s₁ + s₂) * (rightSystem p v w col₂ D₂ T₂).norm (rightPart x) := by
  have e₁ : ∀ l : Fin s₁,
      leftPart x (Sum.inl (Sum.inr l) : LineIndex (HalfEdge (Fin t₁) (Fin s₁))) =
      x (Sum.inl (Sum.inr (Fin.castAdd s₂ l))) := fun l => by
    simp [leftPart, selectCoord_apply, unionHalfEdge]
  have e₂ : ∀ l : Fin s₂,
      rightPart x (Sum.inl (Sum.inr l) : LineIndex (HalfEdge (Fin t₂) (Fin s₂))) =
      x (Sum.inl (Sum.inr (Fin.natAdd s₁ l))) := fun l => by
    simp [rightPart, selectCoord_apply, unionHalfEdge]
  simp only [planeSystem_norm_apply, Fin.sum_univ_add, e₁, e₂]
  have h₁ : (s₁ : ℝ) ≠ 0 := by positivity
  have h₂ : (s₂ : ℝ) ≠ 0 := by positivity
  have h : (s₁ : ℝ) + s₂ ≠ 0 := by positivity
  push_cast
  field_simp

theorem linear_norm_union (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (y : PlaneCoord (t₁ + t₂) (s₁ + s₂)) :
    (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).norm.linear y =
      (s₁ : ℝ) / (s₁ + s₂) * (leftSystem p v w col₁ D₁ T₁).norm.linear (leftPart.linear y) +
        (s₂ : ℝ) / (s₁ + s₂) * (rightSystem p v w col₂ D₂ T₂).norm.linear (rightPart.linear y) :=
  norm_union_apply p v w col₁ col₂ D₁ D₂ T₁ T₂ hs₁ hs₂ y

theorem linear_unionGap_unionShift (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂).linear unionShift = 1 := by
  simp only [unionGap, AffineMap.sub_linear, AffineMap.comp_linear, LinearMap.sub_apply,
    LinearMap.comp_apply, linear_leftPart_unionShift, linear_rightPart_unionShift, map_smul,
    norm_upShift _ _ _ _ _ hs₁, norm_upShift _ _ _ _ _ hs₂, smul_eq_mul, mul_one]
  have h : (s₁ : ℝ) + s₂ ≠ 0 := by positivity
  field_simp
  ring

/-- **Along the line of a union only the relative translation moves.** -/
theorem direction_union (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (u : HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂)) → ℝ) :
    (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).direction u =
      ((unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).borderedMatrix
        (unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂) u).det • unionShift := by
  set L := unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂ with hL
  set c := unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂
  have hker : ∀ i, (L.borderedMatrix c u).mulVec unionShift i =
      if i = Sum.inr 1 then 1 else 0 := by
    intro i
    rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
    rcases i with h | i
    · obtain ⟨h | h, rfl⟩ := unionHalfEdge.surjective h
      · obtain ⟨e, e'⟩ := num_den_union_inl p v w col₁ col₂ D₁ D₂ T₁ T₂ h
        simp only [LineSystem.bordered, Sum.elim_inl, hL, e, e', AffineMap.comp_linear,
          LinearMap.comp_apply, linear_leftPart_unionShift, map_smul]
        simp [planeSystem_num, planeSystem_den, linear_planeDiff_upShift]
      · obtain ⟨e, e'⟩ := num_den_union_inr p v w col₁ col₂ D₁ D₂ T₁ T₂ h
        simp only [LineSystem.bordered, Sum.elim_inl, hL, e, e', AffineMap.comp_linear,
          LinearMap.comp_apply, linear_rightPart_unionShift, map_smul]
        simp [planeSystem_num, planeSystem_den, linear_planeDiff_upShift]
    · fin_cases i
      · simp only [LineSystem.bordered, LineSystem.extendSlopes, Fin.zero_eta, Sum.elim_inr,
          Matrix.cons_val_zero, Pi.zero_apply, zero_mul, sub_zero, hL,
          linear_norm_union p v w col₁ col₂ D₁ D₂ T₁ T₂ hs₁ hs₂, linear_leftPart_unionShift,
          linear_rightPart_unionShift, map_smul, norm_upShift _ _ _ _ _ hs₁,
          norm_upShift _ _ _ _ _ hs₂, smul_eq_mul]
        rw [if_neg (by simp)]
        ring
      · simp [LineSystem.bordered, LineSystem.extendSlopes, c,
          linear_unionGap_unionShift p v w col₁ col₂ D₁ D₂ T₁ T₂ hs₁ hs₂]
  have := congrArg ((L.borderedMatrix c u).adjugate.mulVec ·)
    (funext hker : (L.borderedMatrix c u).mulVec unionShift = _)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    at this
  rw [this, L.direction_eq c]
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- The rows and columns of the two parts, each with one of the two extra indices. -/
def unionIndex : (HalfEdge (Fin t₁) (Fin s₁) ⊕ Fin 1) ⊕ (HalfEdge (Fin t₂) (Fin s₂) ⊕ Fin 1) ≃
    LineIndex (HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂))) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr unionHalfEdge finSumFinEquiv)

/-- The index of a part with the second extra index last. -/
def partIndex {H : Type*} : (H ⊕ Fin 1) ⊕ Fin 1 ≃ LineIndex H :=
  (Equiv.sumAssoc H (Fin 1) (Fin 1)).trans (Equiv.sumCongr (Equiv.refl H) finSumFinEquiv)

theorem linear_leftPart_single :
    (∀ j : HalfEdge (Fin t₁) (Fin s₁), (leftPart (t₂ := t₂) (s₂ := s₂)).linear
        (Pi.single (Sum.inl (unionHalfEdge (Sum.inl j))) 1) = Pi.single (Sum.inl j) 1) ∧
    (∀ j : HalfEdge (Fin t₂) (Fin s₂), (leftPart (t₁ := t₁) (s₁ := s₁)).linear
        (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1) = 0) ∧
    ∀ k : Fin 2, (leftPart (t₁ := t₁) (s₁ := s₁) (t₂ := t₂) (s₂ := s₂)).linear
        (Pi.single (Sum.inr k) 1) = Pi.single (Sum.inr k) 1 := by
  refine ⟨fun j => ?_, fun j => ?_, fun k => ?_⟩ <;> funext i <;> rcases i with i | i <;>
    simp [leftPart, selectCoord, LinearMap.funLeft_apply, Pi.single_apply]

theorem linear_rightPart_single :
    (∀ j : HalfEdge (Fin t₂) (Fin s₂), (rightPart (t₁ := t₁) (s₁ := s₁)).linear
        (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1) = Pi.single (Sum.inl j) 1) ∧
    ∀ k : Fin 2, (rightPart (t₁ := t₁) (s₁ := s₁) (t₂ := t₂) (s₂ := s₂)).linear
        (Pi.single (Sum.inr k) 1) = Pi.single (Sum.inr k) 1 := by
  refine ⟨fun j => ?_, fun k => ?_⟩ <;> funext i <;> rcases i with i | i <;>
    simp [rightPart, selectCoord, LinearMap.funLeft_apply, Pi.single_apply]

variable (u₁ : HalfEdge (Fin t₁) (Fin s₁) → ℝ) (u₂ : HalfEdge (Fin t₂) (Fin s₂) → ℝ)

/-- The slopes of the union. -/
def unionSlopes : HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂)) → ℝ :=
  fun h => Sum.elim u₁ u₂ (unionHalfEdge.symm h)

/-- A configuration of the union from two parts with the same parameters. -/
def glueParts (y₁ : PlaneCoord t₁ s₁) (y₂ : PlaneCoord t₂ s₂) :
    PlaneCoord (t₁ + t₂) (s₁ + s₂) :=
  Sum.elim (fun h => Sum.elim (fun a => y₁ (Sum.inl a)) (fun a => y₂ (Sum.inl a))
    (unionHalfEdge.symm h)) fun k => y₁ (Sum.inr k)

theorem linear_leftPart_glueParts (y₁ : PlaneCoord t₁ s₁) (y₂ : PlaneCoord t₂ s₂) :
    (leftPart (t₂ := t₂) (s₂ := s₂)).linear (glueParts y₁ y₂) = y₁ := by
  funext i
  rcases i with h | i <;> simp [leftPart, selectCoord, LinearMap.funLeft_apply, glueParts]

theorem linear_rightPart_glueParts (y₁ : PlaneCoord t₁ s₁) {y₂ : PlaneCoord t₂ s₂}
    (h : ∀ k, y₁ (Sum.inr k) = y₂ (Sum.inr k)) :
    (rightPart (t₁ := t₁) (s₁ := s₁)).linear (glueParts y₁ y₂) = y₂ := by
  funext i
  rcases i with a | i
  · simp [rightPart, selectCoord, LinearMap.funLeft_apply, glueParts]
  · simpa [rightPart, selectCoord, LinearMap.funLeft_apply, glueParts] using h i

/-- The systems of the parts side by side: the two mean heights are the two last equations. -/
def splitMatrix : Matrix (LineIndex (HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂))))
    (LineIndex (HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂)))) ℝ :=
  ({ num := (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).num
     den := (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).den
     norm := ((leftSystem p v w col₁ D₁ T₁).norm).comp leftPart } :
      LineSystem (HalfEdge (Fin (t₁ + t₂)) (Fin (s₁ + s₂)))).borderedMatrix
    (((rightSystem p v w col₂ D₂ T₂).norm).comp rightPart) (unionSlopes u₁ u₂)

theorem splitMatrix_mulVec (y : PlaneCoord (t₁ + t₂) (s₁ + s₂)) :
    (∀ h, (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).mulVec y
        (Sum.inl (unionHalfEdge (Sum.inl h))) =
      ((leftSystem p v w col₁ D₁ T₁).num h).linear (leftPart.linear y) -
        u₁ h * ((leftSystem p v w col₁ D₁ T₁).den h).linear (leftPart.linear y)) ∧
    (∀ h, (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).mulVec y
        (Sum.inl (unionHalfEdge (Sum.inr h))) =
      ((rightSystem p v w col₂ D₂ T₂).num h).linear (rightPart.linear y) -
        u₂ h * ((rightSystem p v w col₂ D₂ T₂).den h).linear (rightPart.linear y)) ∧
    (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).mulVec y (Sum.inr 0) =
      (leftSystem p v w col₁ D₁ T₁).norm.linear (leftPart.linear y) ∧
    (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).mulVec y (Sum.inr 1) =
      (rightSystem p v w col₂ D₂ T₂).norm.linear (rightPart.linear y) := by
  simp only [splitMatrix, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · simp [LineSystem.bordered, LineSystem.extendSlopes, num_den_union_inl, unionSlopes]
  · simp [LineSystem.bordered, LineSystem.extendSlopes, num_den_union_inr, unionSlopes]
  · simp [LineSystem.bordered, LineSystem.extendSlopes]
  · simp [LineSystem.bordered, LineSystem.extendSlopes]

theorem det_bordered_unionGap (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ((unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).borderedMatrix
        (unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂) (unionSlopes u₁ u₂)).det =
      (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).det := by
  set N : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(s₁ : ℝ) / (s₁ + s₂), (s₂ : ℝ) / (s₁ + s₂); -1, 1]
  have hN : N.det = 1 := by
    simp only [N, Matrix.det_fin_two_of]
    have h : (s₁ : ℝ) + s₂ ≠ 0 := by positivity
    field_simp
    ring
  have e : (unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).borderedMatrix
      (unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂) (unionSlopes u₁ u₂) =
      Matrix.fromBlocks 1 0 0 N * splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ := by
    ext i j
    rcases i with h | i
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, splitMatrix,
        LineSystem.borderedMatrix_inl]
    · fin_cases i
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, splitMatrix, N,
          LineSystem.borderedMatrix_inr_zero, LineSystem.borderedMatrix_inr_one,
          linear_norm_union p v w col₁ col₂ D₁ D₂ T₁ T₂ hs₁ hs₂]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, splitMatrix, N,
          LineSystem.borderedMatrix_inr_zero, LineSystem.borderedMatrix_inr_one, unionGap]
        ring
  rw [e, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, hN, one_mul, one_mul]

/-- A first part without direction leaves the union without direction. -/
theorem det_splitMatrix_eq_zero (h : (leftSystem p v w col₁ D₁ T₁).direction u₁ = 0) :
    (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).det = 0 := by
  set L₁ := leftSystem p v w col₁ D₁ T₁ with hL₁
  set L₂ := rightSystem p v w col₂ D₂ T₂ with hL₂
  have hker : ∀ (S : LineSystem (HalfEdge (Fin t₁) (Fin s₁))) c u,
      (S.borderedMatrix c u).det = 0 → ∃ y, y ≠ 0 ∧
        (∀ a, (S.num a).linear y = u a * (S.den a).linear y) ∧ S.norm.linear y = 0 ∧
        c.linear y = 0 := by
    intro S c u hd
    obtain ⟨y, hy, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    refine ⟨y, hy, fun a => ?_, ?_, ?_⟩
    · have := congrFun e (Sum.inl a)
      rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec] at this
      simpa [LineSystem.bordered, LineSystem.extendSlopes, sub_eq_zero] using this
    · have := congrFun e (Sum.inr 0)
      rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec] at this
      simpa [LineSystem.bordered, LineSystem.extendSlopes] using this
    · have := congrFun e (Sum.inr 1)
      rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec] at this
      simpa [LineSystem.bordered, LineSystem.extendSlopes] using this
  have hz : ∀ k, (L₁.borderedMatrix (planeCoordinate (Sum.inr k)) u₁).det = 0 := fun k => by
    rw [← L₁.linear_direction, h, map_zero]
  obtain ⟨yb, hyb, hlb, hnb, hcb⟩ := hker L₁ _ u₁ (hz 1)
  obtain ⟨ya, hya, hla, hna, hca⟩ := hker L₁ _ u₁ (hz 0)
  have hcb' : yb (Sum.inr 1) = 0 := by simpa [planeCoordinate] using hcb
  have hca' : ya (Sum.inr 0) = 0 := by simpa [planeCoordinate] using hca
  have finish : ∀ (y₁ : PlaneCoord t₁ s₁) (y₂ : PlaneCoord t₂ s₂),
      (∀ k, y₁ (Sum.inr k) = y₂ (Sum.inr k)) → (y₁ ≠ 0 ∨ y₂ ≠ 0) →
      (∀ a, (L₁.num a).linear y₁ = u₁ a * (L₁.den a).linear y₁) → L₁.norm.linear y₁ = 0 →
      (∀ a, (L₂.num a).linear y₂ = u₂ a * (L₂.den a).linear y₂) → L₂.norm.linear y₂ = 0 →
      (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).det = 0 := by
    intro y₁ y₂ hp hne h1 h1' h2 h2'
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨glueParts y₁ y₂, fun e => ?_, funext fun i => ?_⟩
    · have e1 := linear_leftPart_glueParts y₁ y₂
      have e2 := linear_rightPart_glueParts y₁ hp
      rw [e, map_zero] at e1 e2
      exact hne.elim (· e1.symm) (· e2.symm)
    · obtain ⟨m1, m2, m3, m4⟩ := splitMatrix_mulVec p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂
        (glueParts y₁ y₂)
      rcases i with a | i
      · obtain ⟨a | a, rfl⟩ := unionHalfEdge.surjective a
        · rw [m1, linear_leftPart_glueParts, Pi.zero_apply, sub_eq_zero]
          exact h1 a
        · rw [m2, linear_rightPart_glueParts y₁ hp, Pi.zero_apply, sub_eq_zero]
          exact h2 a
      · fin_cases i
        · rw [Fin.zero_eta, m3, linear_leftPart_glueParts, Pi.zero_apply]
          exact h1'
        · rw [Fin.mk_one, m4, linear_rightPart_glueParts y₁ hp, Pi.zero_apply]
          exact h2'
  by_cases ha : yb (Sum.inr 0) = 0
  · exact finish yb 0 (fun k => by fin_cases k <;> simp [ha, hcb']) (Or.inl hyb) hlb hnb
      (fun a => by simp) (map_zero _)
  by_cases hb : ya (Sum.inr 1) = 0
  · exact finish ya 0 (fun k => by fin_cases k <;> simp [hb, hca']) (Or.inl hya) hla hna
      (fun a => by simp) (map_zero _)
  obtain ⟨y₂, hy₂, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show (L₂.borderedMatrix 0 u₂).det = 0 from Matrix.det_eq_zero_of_row_eq_zero (Sum.inr 1)
      fun j => by rw [LineSystem.borderedMatrix_inr_one]; simp)
  refine finish ((y₂ (Sum.inr 0) / yb (Sum.inr 0)) • yb + (y₂ (Sum.inr 1) / ya (Sum.inr 1)) • ya)
    y₂ (fun k => ?_) (Or.inr hy₂) (fun a => ?_) ?_ (fun a => ?_) ?_
  · fin_cases k <;> simp [ha, hb, hcb', hca']
  · simp only [map_add, map_smul, smul_eq_mul, hla, hlb]
    ring
  · simp [hna, hnb]
  · have := congrFun e (Sum.inl a)
    rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec] at this
    simpa [LineSystem.bordered, LineSystem.extendSlopes, sub_eq_zero] using this
  · have := congrFun e (Sum.inr 0)
    rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec] at this
    simpa [LineSystem.bordered, LineSystem.extendSlopes] using this

/-- The affine function vanishing along the rates of the first part. -/
def rateForm : PlaneCoord t₂ s₂ →ᵃ[ℝ] ℝ :=
  lineForm (0, 0) ((leftSystem p v w col₁ D₁ T₁).direction u₁ (Sum.inr 0),
    (leftSystem p v w col₁ D₁ T₁).direction u₁ (Sum.inr 1))

/-- The systems of the parts side by side have the determinant of the second on the rates of the
first. -/
theorem det_splitMatrix (hr : levelRate p v w col₁ D₁ T₁ u₁ ≠ 0) :
    (splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂).det =
      ((rightSystem p v w col₂ D₂ T₂).borderedMatrix (rateForm p v w col₁ D₁ T₁ u₁) u₂).det := by
  set L₁ := leftSystem p v w col₁ D₁ T₁ with hL₁
  set L₂ := rightSystem p v w col₂ D₂ T₂ with hL₂
  set V := splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ with hV
  set d := L₁.direction u₁ with hd
  set z : PlaneCoord (t₁ + t₂) (s₁ + s₂) :=
    glueParts d (Sum.elim (0 : HalfEdge (Fin t₂) (Fin s₂) → ℝ) fun k => d (Sum.inr k)) with hz
  have hzl : leftPart.linear z = d := linear_leftPart_glueParts _ _
  have hzr : rightPart.linear z =
      Sum.elim (0 : HalfEdge (Fin t₂) (Fin s₂) → ℝ) fun k => d (Sum.inr k) :=
    linear_rightPart_glueParts _ fun k => rfl
  -- the matrix with the combined column
  set M := (V.updateCol (Sum.inr 1) (V.mulVec z)).submatrix unionIndex unionIndex
  have hM : M.det = d (Sum.inr 1) * V.det := by
    rw [Matrix.det_submatrix_equiv_self]
    have e : V.mulVec z = fun k => ∑ i, z i • V k i := by
      funext k
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [e, Matrix.det_updateCol_sum]
    simp [hz, glueParts, smul_eq_mul]
  obtain ⟨lp₁, lp₂, lpk⟩ := linear_leftPart_single (t₁ := t₁) (s₁ := s₁) (t₂ := t₂) (s₂ := s₂)
  obtain ⟨rp₂, rpk⟩ := linear_rightPart_single (t₁ := t₁) (s₁ := s₁) (t₂ := t₂) (s₂ := s₂)
  have hVe : ∀ i j, V i j = V.mulVec (Pi.single j 1) i := fun i j => by simp
  -- the column of `β` in `M`
  have hcol : ∀ i j, M i j =
      if unionIndex j = Sum.inr 1 then V.mulVec z (unionIndex i)
      else V (unionIndex i) (unionIndex j) := fun i j => by
    simp [M, Matrix.updateCol_apply]
  set B₁ := (L₁.borderedMatrix (planeCoordinate (Sum.inr 1)) u₁).submatrix partIndex partIndex
  have hB₁e : ∀ i j, L₁.borderedMatrix (planeCoordinate (Sum.inr 1)) u₁ i j =
      (L₁.borderedMatrix (planeCoordinate (Sum.inr 1)) u₁).mulVec (Pi.single j 1) i := fun i j => by
    simp
  have hB₁ : M.toBlocks₁₁.det = d (Sum.inr 1) := by
    have e : B₁ = Matrix.fromBlocks M.toBlocks₁₁ B₁.toBlocks₁₂ 0 1 := by
      ext i j
      rcases i with i | i
      · rcases j with j | j
        · change B₁ _ _ = M (Sum.inl i) (Sum.inl j)
          rw [hcol]
          change L₁.borderedMatrix _ u₁ (partIndex (Sum.inl i)) (partIndex (Sum.inl j)) = _
          rw [hB₁e]
          obtain ⟨m1, -, m3, -⟩ := splitMatrix_mulVec p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂
            (Pi.single (unionIndex (Sum.inl j)) 1)
          have hne : (unionIndex (Sum.inl j) : LineIndex (HalfEdge (Fin (t₁ + t₂))
              (Fin (s₁ + s₂)))) ≠ Sum.inr 1 := fun h => by
            rcases j with j | j
            · exact Sum.inl_ne_inr h
            · fin_cases j
              exact absurd (Sum.inr_injective h) (by decide)
          rw [if_neg hne, hVe, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
          rcases i with i | i
          · change _ = V.mulVec _ (Sum.inl (unionHalfEdge (Sum.inl i)))
            rw [hV, m1]
            rcases j with j | j
            · change _ = (L₁.num i).linear (leftPart.linear
                (Pi.single (Sum.inl (unionHalfEdge (Sum.inl j))) 1)) - u₁ i * (L₁.den i).linear
                  (leftPart.linear (Pi.single (Sum.inl (unionHalfEdge (Sum.inl j))) 1))
              rw [lp₁]
              rfl
            · fin_cases j
              change _ = (L₁.num i).linear (leftPart.linear (Pi.single (Sum.inr 0) 1)) -
                u₁ i * (L₁.den i).linear (leftPart.linear (Pi.single (Sum.inr 0) 1))
              rw [lpk]
              rfl
          · fin_cases i
            change _ = V.mulVec _ (Sum.inr 0)
            rw [hV, m3]
            rcases j with j | j
            · change _ = L₁.norm.linear (leftPart.linear
                (Pi.single (Sum.inl (unionHalfEdge (Sum.inl j))) 1))
              rw [lp₁]
              simp [LineSystem.bordered, LineSystem.extendSlopes, partIndex]
              rfl
            · fin_cases j
              change _ = L₁.norm.linear (leftPart.linear (Pi.single (Sum.inr 0) 1))
              rw [lpk]
              simp [LineSystem.bordered, LineSystem.extendSlopes, partIndex]
              rfl
        · rfl
      · fin_cases i
        rcases j with (j | j) | j
        · change L₁.borderedMatrix _ u₁ (Sum.inr 1) (Sum.inl j) = 0
          simp [LineSystem.borderedMatrix_inr_one, planeCoordinate]
        · fin_cases j
          change L₁.borderedMatrix _ u₁ (Sum.inr 1) (Sum.inr 0) = 0
          simp [LineSystem.borderedMatrix_inr_one, planeCoordinate]
        · fin_cases j
          change L₁.borderedMatrix _ u₁ (Sum.inr 1) (Sum.inr 1) = 1
          simp [LineSystem.borderedMatrix_inr_one, planeCoordinate]
    have := congrArg Matrix.det e
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_submatrix_equiv_self,
      ← L₁.linear_direction] at this
    simpa [planeCoordinate, hd] using this.symm
  -- the second block
  set γ := rateForm (t₂ := t₂) (s₂ := s₂) p v w col₁ D₁ T₁ u₁ with hγ
  set W := L₂.borderedMatrix γ u₂
  set z₂ : PlaneCoord t₂ s₂ :=
    Sum.elim (0 : HalfEdge (Fin t₂) (Fin s₂) → ℝ) fun k => d (Sum.inr k) with hz₂
  set W' := (W.updateCol (Sum.inr 1) (W.mulVec z₂)).submatrix partIndex
    (partIndex.trans (Equiv.swap (Sum.inr 0) (Sum.inr 1)))
  have hB₂ : W'.det = -(d (Sum.inr 1) * W.det) := by
    have e : W.mulVec z₂ = fun k => ∑ i, z₂ i • W k i := by
      funext k
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have e' : W' = ((W.updateCol (Sum.inr 1) (W.mulVec z₂)).submatrix id
        (Equiv.swap (Sum.inr 0) (Sum.inr 1))).submatrix partIndex partIndex := rfl
    rw [e', Matrix.det_submatrix_equiv_self, Matrix.det_permute', e, Matrix.det_updateCol_sum,
      Equiv.Perm.sign_swap (by simp)]
    simp [hz₂, smul_eq_mul]
  have hγe : ∀ y, γ.linear y = d (Sum.inr 0) * y (Sum.inr 1) - d (Sum.inr 1) * y (Sum.inr 0) :=
    fun y => linear_lineForm _ _ y
  have hW' : W' = Matrix.fromBlocks M.toBlocks₂₂ W'.toBlocks₁₂ 0 (-d (Sum.inr 1) • 1) := by
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · change W' _ _ = M (Sum.inr i) (Sum.inr j)
        rw [hcol]
        obtain ⟨-, m2, -, m4⟩ := splitMatrix_mulVec p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ z
        rcases j with j | j
        · have hne : (unionIndex (Sum.inr (Sum.inl j)) : LineIndex (HalfEdge (Fin (t₁ + t₂))
              (Fin (s₁ + s₂)))) ≠ Sum.inr 1 := fun h => Sum.inl_ne_inr h
          have hsw : (Equiv.swap (Sum.inr 0) (Sum.inr 1) : Equiv.Perm (LineIndex _))
              (Sum.inl j) = Sum.inl j := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
          obtain ⟨-, n2, -, n4⟩ := splitMatrix_mulVec p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂
            (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1)
          rw [if_neg hne, hVe]
          rcases i with i | i
          · change W' _ _ = V.mulVec (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1)
              (Sum.inl (unionHalfEdge (Sum.inr i)))
            rw [hV, n2, rp₂]
            simp [W', W, partIndex, hsw, LineSystem.borderedMatrix_inl]
            rfl
          · fin_cases i
            change W' _ _ = V.mulVec (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1) (Sum.inr 1)
            rw [hV, n4, rp₂]
            simp [W', W, partIndex, hsw]
            exact L₂.borderedMatrix_inr_zero γ u₂ (Sum.inl j)
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          have hsw : (Equiv.swap (Sum.inr 0) (Sum.inr 1) :
              Equiv.Perm (LineIndex (HalfEdge (Fin t₂) (Fin s₂)))) (Sum.inr 0) = Sum.inr 1 :=
            Equiv.swap_apply_left _ _
          rw [if_pos (show unionIndex (Sum.inr (Sum.inr (0 : Fin 1))) = Sum.inr 1 from rfl)]
          rcases i with i | i
          · change W' _ _ = V.mulVec z (Sum.inl (unionHalfEdge (Sum.inr i)))
            rw [hV, m2, hzr]
            change (W.updateCol (Sum.inr 1) (W.mulVec z₂)) (Sum.inl i)
              ((Equiv.swap (Sum.inr 0) (Sum.inr 1)) (Sum.inr 0)) = _
            rw [hsw, Matrix.updateCol_self]
            simp only [W, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
            simp [LineSystem.bordered, LineSystem.extendSlopes, hL₂]
          · fin_cases i
            change W' _ _ = V.mulVec z (Sum.inr 1)
            rw [hV, m4, hzr]
            change (W.updateCol (Sum.inr 1) (W.mulVec z₂)) (Sum.inr 0)
              ((Equiv.swap (Sum.inr 0) (Sum.inr 1)) (Sum.inr 0)) = _
            rw [hsw, Matrix.updateCol_self]
            simp only [W, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
            simp [LineSystem.bordered, LineSystem.extendSlopes, hL₂]
      · rfl
    · fin_cases i
      rcases j with (j | j) | j
      · change (W.updateCol (Sum.inr 1) (W.mulVec z₂)) (Sum.inr 1)
          ((Equiv.swap (Sum.inr 0) (Sum.inr 1)) (Sum.inl j)) = 0
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Matrix.updateCol_ne (by simp)]
        simp [W, LineSystem.borderedMatrix_inr_one, hγe]
      · fin_cases j
        change (W.updateCol (Sum.inr 1) (W.mulVec z₂)) (Sum.inr 1)
          ((Equiv.swap (Sum.inr 0) (Sum.inr 1)) (Sum.inr 0)) = 0
        rw [Equiv.swap_apply_left, Matrix.updateCol_self]
        simp [W, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec, LineSystem.bordered,
          LineSystem.extendSlopes, hγe, hz₂]
        ring
      · fin_cases j
        change (W.updateCol (Sum.inr 1) (W.mulVec z₂)) (Sum.inr 1)
          ((Equiv.swap (Sum.inr 0) (Sum.inr 1)) (Sum.inr 1)) =
            (-d (Sum.inr 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        rw [Equiv.swap_apply_right, Matrix.updateCol_ne (by simp)]
        simp [W, LineSystem.borderedMatrix_inr_one, hγe]
  have hblock : M = Matrix.fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ M.toBlocks₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · change M (Sum.inl i) (Sum.inr j) = 0
      rw [hcol]
      rcases j with j | j
      · have hne : (unionIndex (Sum.inr (Sum.inl j)) : LineIndex (HalfEdge (Fin (t₁ + t₂))
            (Fin (s₁ + s₂)))) ≠ Sum.inr 1 := fun h => Sum.inl_ne_inr h
        obtain ⟨n1, -, n3, -⟩ := splitMatrix_mulVec p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂
          (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1)
        rw [if_neg hne, hVe]
        rcases i with i | i
        · change V.mulVec (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1)
            (Sum.inl (unionHalfEdge (Sum.inl i))) = 0
          rw [hV, n1, lp₂]
          simp
        · fin_cases i
          change V.mulVec (Pi.single (Sum.inl (unionHalfEdge (Sum.inr j))) 1) (Sum.inr 0) = 0
          rw [hV, n3, lp₂]
          simp
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [if_pos (show unionIndex (Sum.inr (Sum.inr (0 : Fin 1))) = Sum.inr 1 from rfl)]
        obtain ⟨m1, -, m3, -⟩ := splitMatrix_mulVec p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ z
        rcases i with i | i
        · change V.mulVec z (Sum.inl (unionHalfEdge (Sum.inl i))) = 0
          rw [hV, m1, hzl, hd, sub_eq_zero]
          exact L₁.num_direction u₁ i
        · fin_cases i
          change V.mulVec z (Sum.inr 0) = 0
          rw [hV, m3, hzl, hd]
          exact L₁.norm_direction u₁
    · rfl
    · rfl
  have h1 := congrArg Matrix.det hblock
  have h2 := congrArg Matrix.det hW'
  rw [Matrix.det_fromBlocks_zero₁₂, hB₁, hM] at h1
  rw [Matrix.det_fromBlocks_zero₂₁, hB₂, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    pow_one, mul_one] at h2
  have hd1 : d (Sum.inr 1) ≠ 0 := hr
  refine mul_left_cancel₀ hd1 ?_
  linear_combination h1 + h2

/-- **The rate of the gap of a union.** -/
theorem det_unionGap (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h : levelRate p v w col₁ D₁ T₁ u₁ ≠ 0 ∨
      (leftSystem p v w col₁ D₁ T₁).direction u₁ = 0) :
    ((unionSystem p v w col₁ col₂ D₁ D₂ T₁ T₂).borderedMatrix
        (unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂) (unionSlopes u₁ u₂)).det =
      (leftSystem p v w col₁ D₁ T₁).direction u₁ (Sum.inr 0) *
          (rightSystem p v w col₂ D₂ T₂).direction u₂ (Sum.inr 1) -
        (leftSystem p v w col₁ D₁ T₁).direction u₁ (Sum.inr 1) *
          (rightSystem p v w col₂ D₂ T₂).direction u₂ (Sum.inr 0) := by
  rw [det_bordered_unionGap p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ hs₁ hs₂]
  rcases h with h | h
  · rw [det_splitMatrix p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ h, ← LineSystem.linear_direction,
      rateForm, linear_lineForm]
  · rw [det_splitMatrix_eq_zero p v w col₁ col₂ D₁ D₂ T₁ T₂ u₁ u₂ h, h]
    simp

end Jacobi.Strands

end
