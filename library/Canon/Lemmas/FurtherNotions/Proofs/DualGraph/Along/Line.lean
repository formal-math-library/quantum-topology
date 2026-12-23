/-
The lines dual to the faces of a tetrahedron in its coordinates.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Rectangle

/-!
# The dual lines of a tetrahedron

The lines along which a ribbon graph runs from the coupon at the centre of a tetrahedron to its
faces, in the coordinates of the tetrahedron and parametrised by the coordinate opposite to the
face.

## Main definitions

* `FurtherNotions.DualGraph.ofCube`: the point of the tetrahedron at a place of the cube.
* `FurtherNotions.DualGraph.dualLine`: the line to a face.

## Main results

* `FurtherNotions.DualGraph.rectangle_legStart`: it begins as the straight stretch off the coupon.
* `FurtherNotions.DualGraph.dualLine_mem`: it stays in its quarter, above the coupon.
-/

open Set Filter Function RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- The point of the tetrahedron of sign `ε` at the place `p` of the cube. -/
def ofCube (ε : ℤˣ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 + p.1 - ((ε : ℤ) : ℝ) * p.2.1 - p.2.2) / 4, (1 + p.1 + ((ε : ℤ) : ℝ) * p.2.1 + p.2.2) / 4,
    (1 - p.1 - ((ε : ℤ) : ℝ) * p.2.1 + p.2.2) / 4)

/-- It is seen at that place. -/
theorem inCube_ofCube (ε : ℤˣ) (p : ℝ × ℝ × ℝ) : inCube ε (bary (ofCube ε p)) = p := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> ext <;> simp [inCube, bary_apply, ofCube] <;> ring

/-- A point of the tetrahedron is given by its place. -/
theorem ofCube_inCube (ε : ℤˣ) (z : ℝ × ℝ × ℝ) : ofCube ε (inCube ε (bary z)) = z := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> ext <;> simp [inCube, bary_apply, ofCube] <;> ring

/-- The point of the line to the face without the vertex `i` at which the coordinate of `i`
is `x`. -/
def dualLine (ε : ℤˣ) (r : ℝ) (i : Fin 4) (x : ℝ) : ℝ × ℝ × ℝ :=
  ofCube ε (legCurve r (-inCube ε (Pi.single i 1)) (1 - 4 * x))

/-- The line is of class `C¹`. -/
theorem contDiff_dualLine (ε : ℤˣ) (r : ℝ) (i : Fin 4) : ContDiff ℝ 1 (dualLine ε r i) := by
  have h : ContDiff ℝ 1 fun x : ℝ => Real.smoothTransition ((1 - 4 * x) / r - 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold dualLine ofCube legCurve
  fun_prop

/-- The place of a point of a leg, with coefficients of the three directions that add up to `d`. -/
theorem exists_legCurve_eq (r d : ℝ) : ∃ A B C : ℝ, A + B + C = d ∧
    (∀ c, legCurve r c d = (A * c.1, B * c.2.1, C * c.2.2)) ∧
    (0 < r → r < 1 / 4 → 2 * r ≤ d → d ≤ 1 → 0 < A ∧ A < 1 / 2 ∧ r ≤ B ∧ B < (1 + d) / 2 ∧
      0 ≤ C ∧ C < 1 / 2 ∧ (2 * r < d → r < B)) := by
  set μ := Real.smoothTransition (d / r - 3) with hμ
  refine ⟨(1 - μ) * r + μ * d / 3, (1 - μ) * (d - r) + μ * d / 3, μ * d / 3, by ring, fun c => ?_,
    fun hr hr4 h2 h1 => ?_⟩
  · ext <;> simp [legCurve, ← hμ] <;> ring
  · have h0 : 0 ≤ μ := Real.smoothTransition.nonneg _
    have h0' : 0 ≤ 1 - μ := sub_nonneg.2 (Real.smoothTransition.le_one _)
    have h3 : 0 < μ → 3 * r < d := fun h => by
      by_contra hd
      refine h.ne' (Real.smoothTransition.zero_of_nonpos ?_)
      rw [sub_nonpos, div_le_iff₀ hr]
      exact not_lt.1 hd
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩ <;> linarith
    · have h3 := h3 h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> nlinarith

/-- The coordinate of the opposite vertex along the line. -/
theorem bary_dualLine (ε : ℤˣ) (r : ℝ) (i : Fin 4) (x : ℝ) : bary (dualLine ε r i x) i = x := by
  obtain ⟨A, B, C, hd, h, -⟩ := exists_legCurve_eq r (1 - 4 * x)
  rw [dualLine, h]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
    simp [inCube, bary_apply, ofCube] <;> linarith

/-- The line ends at the centre of the face. -/
theorem dualLine_zero (ε : ℤˣ) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (i : Fin 4) :
    dualLine ε r i 0 = faceCentre i := by
  have h : Real.smoothTransition (1 / r - 3) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  have h1 : ∀ c, legCurve r c 1 = (1 / 3 : ℝ) • c := fun c => by
    simp only [legCurve, h, sub_self, zero_smul, zero_add, mul_one]
  rw [dualLine, mul_zero, sub_zero, h1]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> ext <;>
    simp [inCube, ofCube, faceCentre] <;> norm_num

/-- **The line begins as the straight stretch off the coupon.** -/
theorem rectangle_legStart (ε : ℤˣ) {r : ℝ} (hr : 0 < r) (i : Fin 4) {t : ℝ}
    (ht : t ≤ 1 / 2) : rectangle r ((ε : ℤ) : ℝ) (legStart ((ε : ℤ) : ℝ) i t) =
      dualLine ε r i ((1 - 2 * r * (1 + t)) / 4) := by
  have h : Real.smoothTransition (2 * r * (1 + t) / r - 3) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_iff₀ hr]
    nlinarith
  have h1 : ∀ c, legCurve r c (2 * r * (1 + t)) =
      (r * c.1, (2 * r * (1 + t) - r) * c.2.1, 0) := fun c => by
    simp [legCurve, h]
  rw [← ofCube_inCube ε (rectangle _ _ _), inCube_rectangle, dualLine,
    show 1 - 4 * ((1 - 2 * r * (1 + t)) / 4) = 2 * r * (1 + t) by ring, h1]
  refine congrArg (ofCube ε) ?_
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> ext <;>
    simp [inCube, legStart, legPlace, legSide] <;> ring

/-- **The line stays in its quarter.** -/
theorem inQuarter_dualLine (ε : ℤˣ) {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) (i : Fin 4) {x : ℝ}
    (hx : x ∈ Icc 0 ((1 - 2 * r) / 4)) : InQuarter i (bary (dualLine ε r i x)) := by
  obtain ⟨A, B, C, hd, h, hABC⟩ := exists_legCurve_eq r (1 - 4 * x)
  obtain ⟨hA, -, hB, -⟩ := hABC hr hr4 (by linarith [hx.2]) (by linarith [hx.1])
  rw [dualLine, h]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
    simp [InQuarter, inCube, bary_apply, ofCube, Fin.add_def, Fin.rev] <;>
    constructor <;> linarith

/-- The line lies in the tetrahedron. -/
theorem dualLine_mem_closedCell (ε : ℤˣ) {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) (i : Fin 4) {x : ℝ}
    (hx : x ∈ Icc 0 ((1 - 2 * r) / 4)) : dualLine ε r i x ∈ closedCell := by
  obtain ⟨A, B, C, hd, h, hABC⟩ := exists_legCurve_eq r (1 - 4 * x)
  obtain ⟨hA, hA', hB, hB', hC, hC', -⟩ := hABC hr hr4 (by linarith [hx.2]) (by linarith [hx.1])
  have := hx.1
  rw [dualLine, h]
  intro j
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [inCube, bary_apply, ofCube] <;> linarith

/-- **The line runs above the coupon**, away from the other faces. -/
theorem dualLine_mem (ε : ℤˣ) {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) (i : Fin 4) {x : ℝ}
    (hx : x ∈ Ico 0 ((1 - 2 * r) / 4)) :
    (∀ j, j ≠ i → 0 < bary (dualLine ε r i x) j) ∧ r / 2 < height i (dualLine ε r i x) := by
  obtain ⟨A, B, C, hd, h, hABC⟩ := exists_legCurve_eq r (1 - 4 * x)
  obtain ⟨hA, hA', hB, hB', hC, hC', hB2⟩ := hABC hr hr4 (by linarith [hx.2]) (by linarith [hx.1])
  have hB3 := hB2 (by linarith [hx.2])
  rw [dualLine, h]
  refine ⟨fun j hj => ?_, ?_⟩
  · have := hx.1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hj |
        (simp [inCube, bary_apply, ofCube]; linarith)
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;>
      simp [height, inCube, bary_apply, ofCube] <;> linarith

end FurtherNotions.DualGraph

end
