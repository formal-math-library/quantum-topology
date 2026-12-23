/-
The segments of a plane of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Canon.Lemmas.Jacobi.Strands.Sweep.Level
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Segments in a plane of feet

On the segment through `(α₀, β₀)` with direction `d` the configurations, modulo vertical
translation, are those of the plane on the zero set of `d₀ (β - β₀) - d₁ (α - α₀)`.  The square
system of the segment has minus the determinant of the bordered system, and the weight of the
segment is the density of that crossing.

## Main definitions

* `Jacobi.Strands.lineForm`: the affine function vanishing on the segment.
* `Jacobi.Strands.lineLift`: a configuration of the segment in the plane.

## Main results

* `Jacobi.Strands.det_bordered_lineForm`
* `Jacobi.Strands.indicator_weightDensity_eq`: the weight of a segment.
* `Jacobi.Strands.pieceDensity_line`, `Jacobi.Strands.pieceParameter_line`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s)) (o d : ℝ × ℝ)

/-- The feet at a pair of parameters. -/
def feetAt (o : ℝ × ℝ) : Feet n := p + o.1 • v + o.2 • w

/-- The velocity of the feet along a direction. -/
def feetVelocity (d : ℝ × ℝ) : Feet n := d.1 • v + d.2 • w

/-- The affine function of the parameters that vanishes on the line through `o` along `d`. -/
def lineForm : PlaneCoord t s →ᵃ[ℝ] ℝ :=
  d.1 • (planeCoordinate (Sum.inr 1) - AffineMap.const ℝ (PlaneCoord t s) o.2) -
    d.2 • (planeCoordinate (Sum.inr 0) - AffineMap.const ℝ (PlaneCoord t s) o.1)

theorem lineForm_apply (x : PlaneCoord t s) :
    lineForm o d x = d.1 * (x (Sum.inr 1) - o.2) - d.2 * (x (Sum.inr 0) - o.1) := by
  simp [lineForm]

theorem linear_lineForm (x : PlaneCoord t s) :
    (lineForm o d).linear x = d.1 * x (Sum.inr 1) - d.2 * x (Sum.inr 0) := by
  simp [lineForm, planeCoordinate]

/-- The configuration of the plane of a configuration of the segment, the root at height zero. -/
def lineLift : Coord t s →ᵃ[ℝ] PlaneCoord t s :=
  AffineMap.pi (Sum.elim (fun h => if h = Sum.inr root then 0 else coordinate h)
    ![AffineMap.const ℝ (Coord t s) o.1 + d.1 • coordinate (Sum.inr root),
      AffineMap.const ℝ (Coord t s) o.2 + d.2 • coordinate (Sum.inr root)])

/-- The vertical translation. -/
def upShift (t s : ℕ) : PlaneCoord t s :=
  Sum.elim (Sum.elim (fun a => if a.2 = 2 then 1 else 0) fun _ => 1) 0

theorem planePoint_comp_lineLift (a : Fin t ⊕ Fin s) (i : Fin 3) :
    (planePoint p v w col a i).comp (lineLift root o d) =
      pointMap (feetAt p v w o) (feetVelocity v w d) col root a i := by
  ext y
  rcases a with b | l
  · simp [planePoint, pointMap, lineLift, coordinate]
  · by_cases hl : l = root <;> fin_cases i <;>
      simp [planePoint, footMap, pointMap, lineLift, height, coordinate, feetAt, feetVelocity, hl] <;>
      ring

theorem planeDiff_comp_lineLift (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    (planeDiff p v w col D h i).comp (lineLift root o d) =
      edgeMap (feetAt p v w o) (feetVelocity v w d) col root D h i := by
  ext y
  have e := fun a j => DFunLike.congr_fun (planePoint_comp_lineLift p v w col root o d a j) y
  simp only [AffineMap.comp_apply] at e
  simp [planeDiff, edgeMap, e]

theorem linear_planePoint_upShift (a : Fin t ⊕ Fin s) (i : Fin 3) :
    (planePoint p v w col a i).linear (upShift t s) = if i = 2 then 1 else 0 := by
  rcases a with a | l <;> fin_cases i <;>
    simp [planePoint, footMap, planeCoordinate, upShift]

theorem linear_planeDiff_upShift (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    (planeDiff p v w col D h i).linear (upShift t s) = 0 := by
  simp [planeDiff, linear_planePoint_upShift]

theorem norm_upShift (hs : 0 < s) (T : Finset (HalfEdge (Fin t) (Fin s))) :
    (planeSystem p v w col D T).norm.linear (upShift t s) = 1 := by
  simp [planeSystem, upShift, show (s : ℝ) ≠ 0 by positivity]

theorem tailIn_edgeTails : tailIn D D.edgeTails = tailOf D := rfl

/-- The columns that take the segment with its two extra directions to the plane. -/
def frameMatrix (e : ℝ × ℝ) : Matrix (LineIndex (HalfEdge (Fin t) (Fin s)))
    (LineIndex (HalfEdge (Fin t) (Fin s))) ℝ :=
  Matrix.fromBlocks
    ((1 : Matrix (HalfEdge (Fin t) (Fin s)) (HalfEdge (Fin t) (Fin s)) ℝ).updateCol (Sum.inr root)
      fun h => upShift t s (Sum.inl h))
    0 0 !![d.1, e.1; d.2, e.2]

theorem det_frameMatrix (e : ℝ × ℝ) :
    (frameMatrix (t := t) root d e).det = d.1 * e.2 - e.1 * d.2 := by
  have h1 : ((1 : Matrix (HalfEdge (Fin t) (Fin s)) (HalfEdge (Fin t) (Fin s)) ℝ).updateCol
      (Sum.inr root) fun h => upShift t s (Sum.inl h)).det = 1 := by
    have := Matrix.det_updateCol_sum
      (1 : Matrix (HalfEdge (Fin t) (Fin s)) (HalfEdge (Fin t) (Fin s)) ℝ) (Sum.inr root)
      fun h => upShift t s (Sum.inl h)
    simpa [Matrix.one_apply, upShift] using this
  rw [frameMatrix, Matrix.det_fromBlocks_zero₂₁, h1, one_mul, Matrix.det_fin_two]
  simp

/-- The exchange of the column of the parameter with that of the translation. -/
def frameSwap : Equiv.Perm (LineIndex (HalfEdge (Fin t) (Fin s))) :=
  Equiv.swap (Sum.inl (Sum.inr root)) (Sum.inr 0)

theorem frameMatrix_col_inl (e : ℝ × ℝ) (j : HalfEdge (Fin t) (Fin s)) :
    (fun i => frameMatrix root d e i (frameSwap root (Sum.inl j))) =
      (lineLift root o d).linear (Pi.single j 1) := by
  funext i
  rcases eq_or_ne j (Sum.inr root) with rfl | hj
  · simp only [frameSwap, Equiv.swap_apply_left]
    rcases i with h | i
    · by_cases hh : h = Sum.inr root <;> simp [frameMatrix, lineLift, coordinate, hh]
    · fin_cases i <;> simp [frameMatrix, lineLift, coordinate]
  · rw [frameSwap, Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp)]
    rcases i with h | i
    · by_cases hh : h = Sum.inr root
      · simp [frameMatrix, lineLift, coordinate, hh, hj, hj.symm]
      · simp [frameMatrix, lineLift, coordinate, hh, hj, Pi.single_apply, Matrix.one_apply]
    · fin_cases i <;> simp [frameMatrix, lineLift, coordinate, hj]

theorem frameMatrix_col_translation (e : ℝ × ℝ) :
    (fun i => frameMatrix root d e i (frameSwap root (Sum.inr 0))) = upShift t s := by
  funext i
  rw [frameSwap, Equiv.swap_apply_right]
  rcases i with h | i
  · simp [frameMatrix]
  · simp [frameMatrix, upShift]

/-- **The determinant of a segment is minus that of its bordered system.** -/
theorem det_bordered_lineForm (hd : d ≠ 0) (u : Coord t s) :
    ((planeSystem p v w col D D.edgeTails).borderedMatrix (lineForm o d) u).det =
      -((system (feetAt p v w o) (feetVelocity v w d) col root D).matrix u).det := by
  set L := planeSystem p v w col D D.edgeTails with hL
  set S := system (feetAt p v w o) (feetVelocity v w d) col root D
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) root.2
  have hq : 0 < d.1 * d.1 + d.2 * d.2 := by
    rcases not_and_or.1 (mt (Prod.ext_iff (x := d) (y := (0 : ℝ × ℝ))).2 hd) with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg d.2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg d.1]
  set e : ℝ × ℝ := (-d.2 / (d.1 * d.1 + d.2 * d.2), d.1 / (d.1 * d.1 + d.2 * d.2))
  have hde : d.1 * e.2 - d.2 * e.1 = 1 := by
    have e1 : (d.1 * d.1 + d.2 * d.2) * (d.1 * d.1 + d.2 * d.2)⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
    simp only [e, div_eq_mul_inv]
    linear_combination e1
  set G := (frameMatrix (t := t) root d e).submatrix id (frameSwap root)
  have hG : G.det = -1 := by
    rw [Matrix.det_permute', det_frameMatrix, frameSwap, Equiv.Perm.sign_swap (by simp)]
    push_cast
    linear_combination -hde
  have hmul : ∀ i j, (L.borderedMatrix (lineForm o d) u * G) i j =
      (L.borderedMatrix (lineForm o d) u).mulVec (fun k => G k j) i := fun i j => rfl
  have hdiff : ∀ h i j, (planeDiff p v w col D h i).linear
      ((lineLift root o d).linear (Pi.single j 1)) =
      (edgeMap (feetAt p v w o) (feetVelocity v w d) col root D h i).linear (Pi.single j 1) :=
    fun h i j => by rw [← planeDiff_comp_lineLift p v w col root D o d]; rfl
  set U : Matrix (HalfEdge (Fin t) (Fin s)) (Fin 2) ℝ := Matrix.of fun h j =>
    if j = 0 then 0 else (L.borderedMatrix (lineForm o d) u * G) (Sum.inl h) (Sum.inr j)
  set V : Matrix (Fin 2) (HalfEdge (Fin t) (Fin s)) ℝ := Matrix.of fun i h =>
    if i = 0 then (L.borderedMatrix (lineForm o d) u * G) (Sum.inr i) (Sum.inl h) else 0
  have hblocks : L.borderedMatrix (lineForm o d) u * G = Matrix.fromBlocks (S.matrix u) U V 1 := by
    have hlast : ∀ i, G i (Sum.inr 1) = frameMatrix (t := t) root d e i (Sum.inr 1) := fun i => by
      simp [G, frameSwap, Equiv.swap_apply_of_ne_of_ne]
    have htr : (fun k => G k (Sum.inr 0)) = upShift t s :=
      frameMatrix_col_translation root d e
    have hin : ∀ j, (fun k => G k (Sum.inl j)) = (lineLift root o d).linear (Pi.single j 1) :=
      fun j => frameMatrix_col_inl root o d e j
    ext i j
    rcases i with h | i <;> rcases j with h' | j
    · rw [hmul, hin, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
      simp only [LineSystem.bordered, LineSystem.extendSlopes, Sum.elim_inl, hL,
        planeSystem_num, planeSystem_den, hdiff, Matrix.fromBlocks_apply₁₁, SlopeSystem.matrix,
        Matrix.of_apply, tailIn_edgeTails]
      rfl
    · fin_cases j
      · rw [hmul, Fin.zero_eta, htr, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
        simp [LineSystem.bordered, hL, planeSystem_num, planeSystem_den, linear_planeDiff_upShift,
          U]
      · simp [U]
    · fin_cases i
      · simp [V]
      · rw [hmul, hin, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
        by_cases hh : h' = Sum.inr root
        · simp [LineSystem.bordered, LineSystem.extendSlopes, linear_lineForm, lineLift, coordinate,
            V, hh]
          ring
        · simp [LineSystem.bordered, LineSystem.extendSlopes, linear_lineForm, lineLift, coordinate,
            V, hh]
    · fin_cases i <;> fin_cases j
      · rw [hmul, Fin.zero_eta, htr, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
        simp [LineSystem.bordered, LineSystem.extendSlopes, hL, norm_upShift _ _ _ _ _ hs]
      · rw [hmul, Fin.zero_eta, Fin.mk_one]
        simp only [hlast]
        rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
        simp [LineSystem.bordered, LineSystem.extendSlopes, hL, planeSystem, frameMatrix]
      · rw [hmul, Fin.zero_eta, Fin.mk_one, htr, LineSystem.borderedMatrix,
          SlopeSystem.matrix_mulVec]
        simp [LineSystem.bordered, LineSystem.extendSlopes, linear_lineForm, upShift]
      · rw [hmul, Fin.mk_one]
        simp only [hlast]
        rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
        simp [LineSystem.bordered, LineSystem.extendSlopes, linear_lineForm, frameMatrix, hde]
  have hUV : U * V = 0 := by
    ext a b
    simp [Matrix.mul_apply, Fin.sum_univ_two, U, V]
  have := congrArg Matrix.det hblocks
  rw [Matrix.det_mul, hG, Matrix.det_fromBlocks_one₂₂, hUV, sub_zero] at this
  linarith

/-- The solution of a segment translated to mean height zero is the crossing. -/
theorem crossing_lineForm (hd : d ≠ 0) {u : Coord t s}
    (hdet : ((system (feetAt p v w o) (feetVelocity v w d) col root D).matrix u).det ≠ 0) :
    ∃ ν : ℝ, (planeSystem p v w col D D.edgeTails).crossing (lineForm o d) u =
      lineLift root o d ((system (feetAt p v w o) (feetVelocity v w d) col root D).solve u) +
        ν • upShift t s := by
  set L := planeSystem p v w col D D.edgeTails with hL
  set S := system (feetAt p v w o) (feetVelocity v w d) col root D
  set z := lineLift root o d (S.solve u) with hz
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) root.2
  have hb : (L.borderedMatrix (lineForm o d) u).det ≠ 0 := by
    rw [hL, det_bordered_lineForm p v w col root D o d hd]
    exact neg_ne_zero.2 hdet
  refine ⟨-L.norm z, (LineSystem.eq_crossing hb ⟨fun h => ?_, ?_⟩ ?_).symm⟩
  · have e := (S.mulVec_eq_target_iff u _).1 (S.mulVec_solve hdet) h
    rw [SlopeSystem.affine_add_smul, SlopeSystem.affine_add_smul]
    simp only [hL, planeSystem_num, planeSystem_den, linear_planeDiff_upShift, mul_zero, add_zero]
    simp only [hz, ← AffineMap.comp_apply, planeDiff_comp_lineLift, tailIn_edgeTails]
    exact e
  · rw [SlopeSystem.affine_add_smul, hL, norm_upShift _ _ _ _ _ hs, mul_one, add_neg_cancel]
  · rw [SlopeSystem.affine_add_smul, linear_lineForm]
    simp [hz, lineForm_apply, lineLift, coordinate, upShift]
    ring

/-- The function of the orders of the legs that is one for the order of their numbers. -/
def indexOrder (σ : LegPair col → SignType) : ℝ :=
  if ∀ q : LegPair col, q.1.1 < q.1.2 → σ q = 1 then 1 else 0

/-- **The weight of a segment is the density of its crossing.** -/
theorem indicator_weightDensity_eq (hd : d ≠ 0) (u : Coord t s) :
    (admissibleSlopes (feetAt p v w o) (feetVelocity v w d) col root D univ).indicator
        (weightDensity (feetAt p v w o) (feetVelocity v w d) col root D) u =
      crossDensity p v w col D D.edgeTails (indexOrder col) (lineForm o d) u := by
  set S := system (feetAt p v w o) (feetVelocity v w d) col root D with hS
  rw [crossDensity, det_bordered_lineForm p v w col root D o d hd]
  by_cases hdet : (S.matrix u).det = 0
  · rw [indicator_of_notMem fun h => h.1 hdet, hdet]
    simp
  obtain ⟨ν, hν⟩ := crossing_lineForm p v w col root D o d hd hdet
  rw [hν]
  set y := S.solve u
  have hden : ∀ h, planeConstraint p v w col D (Sum.inl h)
      (lineLift root o d y + ν • upShift t s) =
      edgeMap (feetAt p v w o) (feetVelocity v w d) col root D h 2 y := fun h => by
    simp only [planeConstraint, Sum.elim_inl, SlopeSystem.affine_add_smul, linear_planeDiff_upShift,
      mul_zero, add_zero, ← planeDiff_comp_lineLift]
    rfl
  have hheight : ∀ q : LegPair col, planeConstraint p v w col D (Sum.inr q)
      (lineLift root o d y + ν • upShift t s) = height root q.1.2 y - height root q.1.1 y := by
    intro q
    have e : ∀ l, lineLift root o d y (Sum.inl (Sum.inr l)) = height root l y := fun l => by
      by_cases hl : l = root <;> simp [lineLift, height, coordinate, hl]
    simp [planeConstraint, upShift, e]
  have htail : ∀ h, S.den h = edgeMap (feetAt p v w o) (feetVelocity v w d) col root D (tailOf D h) 2 :=
    fun _ => rfl
  have hflip : ∀ h, edgeMap (feetAt p v w o) (feetVelocity v w d) col root D (D.pair h) 2 y =
      -edgeMap (feetAt p v w o) (feetVelocity v w d) col root D h 2 y := fun h => by
    simp [edgeMap, D.pair_pair]
  have hreg : S.Regular y ↔ ∀ h : HalfEdge (Fin t) (Fin s),
      edgeMap (feetAt p v w o) (feetVelocity v w d) col root D h 2 y ≠ 0 := by
    simp only [SlopeSystem.Regular, htail, tailOf]
    refine ⟨fun hr h => ?_, fun hr h => hr _⟩
    by_cases hh : h ∈ D.edgeTails
    · simpa [hh] using hr h
    · simpa [hh, hflip] using hr h
  by_cases hzero : ∃ c, SignType.sign
      (planeConstraint p v w col D c (lineLift root o d y + ν • upShift t s)) = 0
  · rw [orientedWeight, if_pos hzero, mul_zero, neg_zero, indicator_of_notMem]
    rintro ⟨-, hr, -, hord⟩
    obtain ⟨c | q, hc⟩ := hzero <;> rw [sign_eq_zero_iff] at hc
    · exact hreg.1 hr c (by rwa [hden] at hc)
    · rw [hheight, sub_eq_zero] at hc
      rcases lt_or_gt_of_ne q.2.1 with hlt | hlt
      · exact (hord _ _ q.2.2 hlt).ne hc.symm
      · exact (hord _ _ q.2.2.symm hlt).ne hc
  rw [orientedWeight, if_neg hzero, indexOrder]
  push Not at hzero
  have hne : ∀ c, planeConstraint p v w col D c (lineLift root o d y + ν • upShift t s) ≠ 0 :=
    fun c h => hzero c (by rw [h, sign_zero])
  have hsigns : ∏ h ∈ D.edgeTails, ((SignType.sign (planeConstraint p v w col D (Sum.inl h)
      (lineLift root o d y + ν • upShift t s)) : SignType) : ℝ) =
      ∏ h ∈ D.edgeTails, Real.sign (S.den h y) := by
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [hden, htail, (tailOf_tail D hh).1]
    rcases lt_trichotomy (edgeMap (feetAt p v w o) (feetVelocity v w d) col root D h 2 y) 0 with
      hr | hr | hr
    · rw [sign_neg hr, Real.sign_of_neg hr]
      simp
    · simp [hr]
    · rw [sign_pos hr, Real.sign_of_pos hr]
      simp
  have hmem : u ∈ admissibleSlopes (feetAt p v w o) (feetVelocity v w d) col root D univ ↔
      ∀ q : LegPair col, q.1.1 < q.1.2 → SignType.sign (planeConstraint p v w col D (Sum.inr q)
        (lineLift root o d y + ν • upShift t s)) = 1 := by
    simp only [hheight, sign_eq_one_iff, sub_pos]
    refine ⟨fun h q hq => h.2.2.2 _ _ q.2.2 hq, fun h => ⟨hdet, hreg.2 fun h' => ?_, trivial,
      fun l l' hc hl => h ⟨(l, l'), hl.ne, hc⟩ hl⟩⟩
    rw [← hden]
    exact hne _
  rw [hsigns]
  by_cases hu : u ∈ admissibleSlopes (feetAt p v w o) (feetVelocity v w d) col root D univ
  · rw [indicator_of_mem hu, if_pos (hmem.1 hu), weightDensity, slopeProduct, ← hS,
      Real.sign_neg]
    ring
  · rw [indicator_of_notMem hu, if_neg (mt hmem.2 hu), mul_zero, mul_zero, neg_zero]

/-- The parameters of the crossing are those of the point of the segment. -/
theorem parameters_crossing_lineForm (hd : d ≠ 0) {u : Coord t s}
    (hdet : ((system (feetAt p v w o) (feetVelocity v w d) col root D).matrix u).det ≠ 0) :
    (planeSystem p v w col D D.edgeTails).crossing (lineForm o d) u (Sum.inr 0) =
        o.1 + (system (feetAt p v w o) (feetVelocity v w d) col root D).solve u (Sum.inr root) * d.1 ∧
      (planeSystem p v w col D D.edgeTails).crossing (lineForm o d) u (Sum.inr 1) =
        o.2 + (system (feetAt p v w o) (feetVelocity v w d) col root D).solve u (Sum.inr root) * d.2 := by
  obtain ⟨ν, hν⟩ := crossing_lineForm p v w col root D o d hd hdet
  rw [hν]
  constructor <;> simp [lineLift, coordinate, upShift, mul_comm]

/-- The density of a piece on a segment. -/
theorem pieceDensity_line (hd : d ≠ 0) (P : Piece n) (u : Coord P.t (P.s + 1)) :
    pieceDensity (feetAt p v w o) (feetVelocity v w d) P u =
      crossDensity p v w P.col P.graph P.graph.edgeTails (indexOrder P.col) (lineForm o d) u :=
  indicator_weightDensity_eq p v w P.col 0 P.graph o d hd u

/-- The parameter of a piece on a segment. -/
theorem pieceParameter_line (hd : d ≠ 0) (P : Piece n) {u : Coord P.t (P.s + 1)}
    (hdet : ((planeSystem p v w P.col P.graph P.graph.edgeTails).borderedMatrix
      (lineForm o d) u).det ≠ 0) :
    (planeSystem p v w P.col P.graph P.graph.edgeTails).crossing (lineForm o d) u (Sum.inr 0) =
        o.1 + pieceParameter (feetAt p v w o) (feetVelocity v w d) P u * d.1 ∧
      (planeSystem p v w P.col P.graph P.graph.edgeTails).crossing (lineForm o d) u (Sum.inr 1) =
        o.2 + pieceParameter (feetAt p v w o) (feetVelocity v w d) P u * d.2 := by
  refine parameters_crossing_lineForm p v w P.col 0 P.graph o d hd fun h => hdet ?_
  rw [det_bordered_lineForm p v w P.col 0 P.graph o d hd, h, neg_zero]

end Jacobi.Strands

end
