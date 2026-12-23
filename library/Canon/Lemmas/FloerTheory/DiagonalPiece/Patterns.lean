/-
The domains in the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.CellFaces
import Canon.Lemmas.FloerTheory.DiagonalPiece.Code

/-!
# Domains in the diagonal piece

A set of inner cells of the piece that is locally a polygon from the crossing `π` to the crossing
`π'` is one of twenty rectangles or is empty: it reaches either the side on the right, and then
`π'` is the product of a path and `π`, or the top, and then it is the product of `π` and a path.
The labels of the cells at that boundary are those of the path.

## Main definitions

* `FloerTheory.DiagonalPiece.IsPattern`: the local conditions.
* `FloerTheory.DiagonalPiece.sideCells`, `FloerTheory.DiagonalPiece.topCells`: the rectangles.

## Main statements

* `FloerTheory.DiagonalPiece.pattern_cases`: the classification.
* `FloerTheory.DiagonalPiece.sideCells_spec`, `FloerTheory.DiagonalPiece.topCells_spec`: the converse.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing

/-- The labels of the cells that a path passes: for `(a, b)` the ends of the sides `a < k ≤ b`. -/
def pathLabels (p : Path) : Finset (ZMod 4) :=
  (Finset.univ.filter fun k : Fin 4 => p.1.1 < k ∧ k ≤ p.1.2).image endOfSide

/-- The cells left of which the product of `π` and a path begins: those in the rows of the path. -/
def sideCells (p π : Path) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun c => p.1.1 < c.1 ∧ c.1 ≤ p.1.2 ∧
    (if π.1.1 = π.1.2 then p.1.2 else π.1.2) ≤ c.2

/-- The cells below which the product of `π` and a path begins: those in the columns of the
path. -/
def topCells (π p : Path) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun c => c.1 ≤ (if π.1.1 = π.1.2 then p.1.1 else π.1.1) ∧
    p.1.1 ≤ c.2 ∧ c.2 < p.1.2

/-- The labels of a set of cells at the new extra point. -/
def topLabels (T : Finset (Fin 4 × Fin 4)) : Finset (ZMod 4) :=
  Finset.univ.filter fun i => cornerCell (topCorner i).1 (topCorner i).2 ∈ T

/-- The labels of a set of cells on the right. -/
def sideLabels (T : Finset (Fin 4 × Fin 4)) : Finset (ZMod 4) :=
  Finset.univ.filter fun i => cornerCell (sideCorner i).1 (sideCorner i).2 ∈ T

/-- The corners at a crossing that lie in a set of cells. -/
def cornersAt (T : Finset (Fin 4 × Fin 4)) (q : Path) : Finset (ZMod 4) :=
  Finset.univ.filter fun j => cornerCell q j ∈ T

/-- Neither three corners nor two opposite ones at any crossing. -/
def IsThin (T : Finset (Fin 4 × Fin 4)) : Prop :=
  ∀ q, (cornersAt T q).card ≠ 3 ∧
    ∀ j ∈ cornersAt T q, j + 2 ∈ cornersAt T q → j + 1 ∈ cornersAt T q ∨ j + 3 ∈ cornersAt T q

/-- The boundary of a set of cells runs from `π` to `π'`, neither of them inside. -/
def IsBounded (T : Finset (Fin 4 × Fin 4)) (π π' : Path) : Prop :=
  ∀ q, ((if cornerCell q 1 ∈ T then 1 else 0) + (if cornerCell q 3 ∈ T then 1 else 0) -
      (if cornerCell q 0 ∈ T then 1 else 0) - (if cornerCell q 2 ∈ T then (1 : ℤ) else 0) =
      (if q = π' then 1 else 0) - (if q = π then 1 else 0)) ∧
    (q = π ∨ q = π' → (cornersAt T q).card ≠ 4)

/-- The local conditions on the inner cells of a polygon from `π` to `π'`. -/
def IsPattern (T : Finset (Fin 4 × Fin 4)) (π π' : Path) : Prop :=
  (∀ c ∈ T, ¬IsOuterCell c) ∧ IsThin T ∧ IsBounded T π π'

/-- The turns in the piece. -/
def pieceTurns (T : Finset (Fin 4 × Fin 4)) : Finset Path :=
  Finset.univ.filter fun q => (cornersAt T q).card = 1

/-- Two cells have neighbouring corners at a crossing. -/
def IsNeighbour (c c' : Fin 4 × Fin 4) : Prop :=
  ∃ q j, cornerCell q j = c ∧ cornerCell q (j + 1) = c'

instance (T : Finset (Fin 4 × Fin 4)) : Decidable (IsThin T) := by
  unfold IsThin
  infer_instance

instance (T : Finset (Fin 4 × Fin 4)) (π π' : Path) : Decidable (IsBounded T π π') := by
  unfold IsBounded
  infer_instance

instance (c c' : Fin 4 × Fin 4) : Decidable (IsNeighbour c c') := by
  unfold IsNeighbour
  infer_instance

/-- One step of the search along neighbours inside a set of cells. -/
def growCells (T A : Finset (Fin 4 × Fin 4)) : Finset (Fin 4 × Fin 4) :=
  T.filter fun c => c ∈ A ∨ ∃ a ∈ A, IsNeighbour a c ∨ IsNeighbour c a

/-- Every cell is reached from every other by four steps of the search. -/
def IsConnectedPattern (T : Finset (Fin 4 × Fin 4)) : Prop :=
  ∀ c ∈ T, (growCells T)^[4] {c} = T

instance (T : Finset (Fin 4 × Fin 4)) : Decidable (IsConnectedPattern T) := by
  unfold IsConnectedPattern
  infer_instance

/-- The corners at the crossings, numbered as by `pathIndex`, by the nine inner cells. -/
def cornerBits (a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : Bool) :
    Fin 8 → Bool × Bool × Bool × Bool :=
  ![(a₀₀, false, a₂₂, false), (a₁₁, false, a₃₃, false), (a₀₁, a₁₁, false, a₀₀),
    (a₁₂, a₂₂, false, a₁₁), (a₂₃, a₃₃, false, a₂₂), (a₀₂, a₁₂, a₁₁, a₀₁),
    (a₁₃, a₂₃, a₂₂, a₁₂), (false, a₁₃, a₁₂, a₀₂)]

/-- Neither three nor two opposite corners. -/
def thinBits : Bool × Bool × Bool × Bool → Bool
  | (true, true, true, false) | (true, true, false, true) | (true, false, true, true)
  | (false, true, true, true) | (true, false, true, false) | (false, true, false, true) => false
  | _ => true

/-- Four corners between a start and an end. -/
def boundedBits (isStart isEnd : Bool) : Bool × Bool × Bool × Bool → Bool
  | (a, b, c, d) =>
    (isEnd.toNat + a.toNat + c.toNat == isStart.toNat + b.toNat + d.toNat) &&
      !((isStart || isEnd) && a && b && c && d)

/-- The cells of nine values. -/
def cellBit (a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : Bool) (c : Fin 4 × Fin 4) : Bool :=
  ![![a₀₀, a₀₁, a₀₂, false], ![false, a₁₁, a₁₂, a₁₃], ![false, false, a₂₂, a₂₃],
    ![false, false, false, a₃₃]] c.1 c.2

/-- The classification by nine values. -/
theorem pattern_cases_bits : ∀ a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : Bool,
    (List.finRange 8).all
        (fun k => thinBits (cornerBits a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ k)) = true →
      ∀ i i' : Fin 8,
        (List.finRange 8).all (fun k => boundedBits (k == i) (k == i')
          (cornerBits a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ k)) = true →
        (∃ p : Path,
            (pathIndex.symm i').coeff (p.elem * (pathIndex.symm i).elem) = 1 ∧
            ∀ c, cellBit a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ c = true ↔
              c ∈ sideCells p (pathIndex.symm i)) ∨
          ∃ p : Path,
            (pathIndex.symm i').coeff ((pathIndex.symm i).elem * p.elem) = 1 ∧
            ∀ c, cellBit a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ c = true ↔
              c ∈ topCells (pathIndex.symm i) p := by
  set_option synthInstance.maxSize 2000 in decide +kernel

/-- The nine values of a set of inner cells give the set. -/
theorem cellBit_iff {T : Finset (Fin 4 × Fin 4)} (hT : ∀ c ∈ T, ¬IsOuterCell c)
    (c : Fin 4 × Fin 4) :
    cellBit (decide ((0, 0) ∈ T)) (decide ((0, 1) ∈ T)) (decide ((0, 2) ∈ T))
        (decide ((1, 1) ∈ T)) (decide ((1, 2) ∈ T)) (decide ((1, 3) ∈ T)) (decide ((2, 2) ∈ T))
        (decide ((2, 3) ∈ T)) (decide ((3, 3) ∈ T)) c = true ↔ c ∈ T := by
  obtain ⟨a, b⟩ := c
  fin_cases a <;> fin_cases b <;> simp [cellBit] <;> exact fun h => hT _ h (by decide)

/-- The nine values of a set of inner cells give the corners at the crossings. -/
theorem cornerBits_pathIndex {T : Finset (Fin 4 × Fin 4)} (hT : ∀ c ∈ T, ¬IsOuterCell c)
    (q : Path) :
    cornerBits (decide ((0, 0) ∈ T)) (decide ((0, 1) ∈ T)) (decide ((0, 2) ∈ T))
        (decide ((1, 1) ∈ T)) (decide ((1, 2) ∈ T)) (decide ((1, 3) ∈ T)) (decide ((2, 2) ∈ T))
        (decide ((2, 3) ∈ T)) (decide ((3, 3) ∈ T)) (pathIndex q) =
      (decide (cornerCell q 0 ∈ T), decide (cornerCell q 1 ∈ T), decide (cornerCell q 2 ∈ T),
        decide (cornerCell q 3 ∈ T)) := by
  have key : ∀ c, decide (c ∈ T) = cellBit (decide ((0, 0) ∈ T)) (decide ((0, 1) ∈ T))
      (decide ((0, 2) ∈ T)) (decide ((1, 1) ∈ T)) (decide ((1, 2) ∈ T)) (decide ((1, 3) ∈ T))
      (decide ((2, 2) ∈ T)) (decide ((2, 3) ∈ T)) (decide ((3, 3) ∈ T)) c := fun c => by
    rw [Bool.eq_iff_iff, cellBit_iff hT, decide_eq_true_iff]
  obtain ⟨i, rfl⟩ := pathIndex.symm.surjective q
  rw [Equiv.apply_symm_apply, key (cornerCell _ 0), key (cornerCell _ 1), key (cornerCell _ 2),
    key (cornerCell _ 3)]
  fin_cases i <;> rfl

/-- **A local domain in the piece is a rectangle at the side or at the top.** -/
theorem pattern_cases {T : Finset (Fin 4 × Fin 4)} {π π' : Path} (h : IsPattern T π π') :
    (∃ p : Path, π'.coeff (p.elem * π.elem) = 1 ∧ T = sideCells p π) ∨
      ∃ p : Path, π'.coeff (π.elem * p.elem) = 1 ∧ T = topCells π p := by
  obtain ⟨hT, hthin, hbd⟩ := h
  have key := pattern_cases_bits (decide ((0, 0) ∈ T)) (decide ((0, 1) ∈ T))
    (decide ((0, 2) ∈ T)) (decide ((1, 1) ∈ T)) (decide ((1, 2) ∈ T)) (decide ((1, 3) ∈ T))
    (decide ((2, 2) ∈ T)) (decide ((2, 3) ∈ T)) (decide ((3, 3) ∈ T)) ?_ (pathIndex π)
    (pathIndex π') ?_
  · simp only [Equiv.symm_apply_apply, cellBit_iff hT] at key
    exact key.imp (fun ⟨p, hp, e⟩ => ⟨p, hp, Finset.ext e⟩) fun ⟨p, hp, e⟩ =>
      ⟨p, hp, Finset.ext e⟩
  · rw [List.all_eq_true]
    intro k _
    obtain ⟨q, rfl⟩ := pathIndex.surjective k
    rw [cornerBits_pathIndex hT]
    have four : ∀ P : Finset (ZMod 4), P.card ≠ 3 →
        (∀ j ∈ P, j + 2 ∈ P → j + 1 ∈ P ∨ j + 3 ∈ P) →
        thinBits (decide (0 ∈ P), decide (1 ∈ P), decide (2 ∈ P), decide (3 ∈ P)) = true := by
      decide
    simpa [cornersAt] using four _ (hthin q).1 (hthin q).2
  · rw [List.all_eq_true]
    intro k _
    obtain ⟨q, rfl⟩ := pathIndex.surjective k
    rw [cornerBits_pathIndex hT]
    have four : ∀ (P : Finset (ZMod 4)) (u v : Bool),
        ((if 1 ∈ P then 1 else 0) + (if 3 ∈ P then 1 else 0) - (if 0 ∈ P then 1 else 0) -
          (if 2 ∈ P then (1 : ℤ) else 0) = (if v then 1 else 0) - (if u then 1 else 0)) →
        ((u || v) = true → P.card ≠ 4) →
        boundedBits u v
          (decide (0 ∈ P), decide (1 ∈ P), decide (2 ∈ P), decide (3 ∈ P)) = true := by
      decide
    obtain ⟨hv, h4⟩ := hbd q
    simpa [cornersAt, pathIndex.apply_eq_iff_eq, beq_eq_decide] using
      four (cornersAt T q) (decide (q = π)) (decide (q = π'))
        (by simpa [cornersAt] using hv) (by simpa using h4)

/-- **A rectangle at the side carries the labels of its path.** -/
theorem sideCells_spec : ∀ p π π' : Path, π'.coeff (p.elem * π.elem) = 1 →
    (∀ c ∈ sideCells p π, ¬IsOuterCell c) ∧ IsThin (sideCells p π) ∧
      IsBounded (sideCells p π) π π' ∧ sideLabels (sideCells p π) = pathLabels p ∧
      topLabels (sideCells p π) = ∅ ∧
      (pieceTurns (sideCells p π)).card = (if pathLabels p = ∅ then 0 else 2) ∧
      IsConnectedPattern (sideCells p π) ∧ (pathLabels p = ∅ → sideCells p π = ∅) ∧
      p.stop = π.start ∧ π'.start = p.start := by
  set_option synthInstance.maxSize 2000 in decide +kernel

/-- **A rectangle at the top carries the labels of its path.** -/
theorem topCells_spec : ∀ p π π' : Path, π'.coeff (π.elem * p.elem) = 1 →
    (∀ c ∈ topCells π p, ¬IsOuterCell c) ∧ IsThin (topCells π p) ∧
      IsBounded (topCells π p) π π' ∧ topLabels (topCells π p) = pathLabels p ∧
      sideLabels (topCells π p) = ∅ ∧
      (pieceTurns (topCells π p)).card = (if pathLabels p = ∅ then 0 else 2) ∧
      IsConnectedPattern (topCells π p) ∧ (pathLabels p = ∅ → topCells π p = ∅ ∧ π = π') ∧
      p.start = π.stop := by
  set_option synthInstance.maxSize 2000 in decide +kernel

/-- A path is known by its labels and one end. -/
theorem eq_of_pathLabels : ∀ p p' : Path, pathLabels p = pathLabels p' →
    (p.stop = p'.stop ∨ p.start = p'.start) → p = p' := by
  decide +kernel

/-- The labels never hold the base point and form one run. -/
theorem pathLabels_spec : ∀ p : Path,
    0 ∉ pathLabels p ∧ (1 ∈ pathLabels p → (3 : ZMod 4) ∈ pathLabels p → 2 ∈ pathLabels p) ∧
      ∀ J : Finset (ZMod 4), (TorusAlgebra.ρ J).1 (Fin.rev p.1.2) (Fin.rev p.1.1) =
        if J = pathLabels p then 1 else 0 := by
  decide +kernel

/-- The constant path at the start of `π`. -/
theorem exists_constant_path : ∀ π : Path,
    (∃ p : Path, π.coeff (p.elem * π.elem) = 1 ∧ pathLabels p = ∅) := by
  decide +kernel

end FloerTheory.DiagonalPiece
