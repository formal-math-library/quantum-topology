/-
The coordinates along the dual lines of a tetrahedron.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Line

/-!
# Points on the dual lines of a tetrahedron

Along the line from the coupon of a tetrahedron to a face all coordinates are functions of the one
opposite to the face.  A point of the line that is seen over the coupon is its foot, from where the
line starts upright, and there the front of the coupon is that of the line.

## Main definitions

* `FurtherNotions.DualGraph.IsOnLeg`: coordinates of the points of a dual line.

## Main results

* `FurtherNotions.DualGraph.isOnLeg_of_inCube`: the line as it is seen in the cube.
* `FurtherNotions.DualGraph.IsOnLeg.eq_of_view_eq`: a point over the coupon is the foot.
* `FurtherNotions.DualGraph.isInFront_foot`: the front at the foot.
-/

open Set DefectTQFT FieldTheoryResults.Orbifold.Dual FurtherTheory.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.DualGraph

/-- The coordinates `l` are those of a point of the line from the coupon of a tetrahedron of sign
`ε` to the face without the vertex `i`. -/
structure IsOnLeg (ε : ℤˣ) (r : ℝ) (i : Fin 4) (l : Fin 4 → ℝ) : Prop where
  /-- The coordinate opposite to the face is that of a point between the face and the coupon. -/
  mem : l i ∈ Icc 0 ((1 - 2 * r) / 4)
  /-- The other coordinates are functions of it. -/
  eq : l = bary (dualLine ε r i (l i))

variable {ε : ℤˣ} {r : ℝ} {i : Fin 4} {l : Fin 4 → ℝ}

/-- The points that are seen on the line in the cube. -/
theorem isOnLeg_of_inCube (hsum : ∑ j, l j = 1) {d : ℝ} (hd : d ∈ Icc (2 * r) 1)
    (h : inCube ε l = legCurve r (-inCube ε (Pi.single i 1)) d) : IsOnLeg ε r i l := by
  have h1 : l = bary (dualLine ε r i ((1 - d) / 4)) := by
    have e : bary (ofCube ε (inCube ε (bary (lastThree l)))) = bary (lastThree l) := by
      rw [ofCube_inCube]
    rw [bary_lastThree hsum, h] at e
    rw [dualLine, show 1 - 4 * ((1 - d) / 4) = d by ring]
    exact e.symm
  have h2 : l i = (1 - d) / 4 := (congrFun h1 i).trans (bary_dualLine ε r i _)
  exact ⟨by rw [h2]; constructor <;> linarith [hd.1, hd.2], by rw [h2]; exact h1⟩

/-- The other coordinates are positive along the line. -/
theorem IsOnLeg.pos (h : IsOnLeg ε r i l) (hr : r ∈ Ioo (0 : ℝ) (1 / 4)) {j : Fin 4} (hj : j ≠ i) :
    0 < l j := by
  obtain ⟨A, B, C, hd, hc, hABC⟩ := exists_legCurve_eq r (1 - 4 * l i)
  obtain ⟨hA, hA', hB, hB', hC, hC', -⟩ := hABC hr.1 hr.2 (by linarith [h.mem.2])
    (by linarith [h.mem.1])
  have := h.mem.1
  rw [h.eq, dualLine, hc]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hj |
      (simp [inCube, bary_apply, ofCube] at *; linarith)

/-- Near its foot the line runs upright. -/
theorem legCurve_of_le (hr : 0 < r) (c : ℝ × ℝ × ℝ) {d : ℝ} (hd : d ≤ 3 * r) :
    legCurve r c d = (r * c.1, (d - r) * c.2.1, 0) := by
  have h : Real.smoothTransition (d / r - 3) = 0 := Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_iff₀ hr]
    exact hd)
  simp [legCurve, h]

/-- **A point of the line that is seen over the coupon is its foot.** -/
theorem IsOnLeg.eq_of_view_eq (h : IsOnLeg ε r i l) (hr : r ∈ Ioo (0 : ℝ) (1 / 4)) {m : Fin 4 → ℝ}
    (hl : ∑ j, l j = 1) (hm : ∑ j, m j = 1) {x y : ℝ} (hy : |y| ≤ r) (e : inCube ε m = (x, y, 0))
    (h1 : l 1 + l 2 = m 1 + m 2) (h2 : l 0 + l 2 = m 0 + m 2) :
    l i = (1 - 2 * r) / 4 ∧ l = m := by
  obtain ⟨A, B, C, hd, hc, hABC⟩ := exists_legCurve_eq r (1 - 4 * l i)
  obtain ⟨-, -, -, -, -, -, hB⟩ := hABC hr.1 hr.2 (by linarith [h.mem.2]) (by linarith [h.mem.1])
  have hcube : inCube ε l = legCurve r (-inCube ε (Pi.single i 1)) (1 - 4 * l i) := by
    conv_lhs => rw [h.eq, dualLine, inCube_ofCube]
  rw [Fin.sum_univ_four] at hl hm
  have e1 : (inCube ε l).1 = x := by
    refine Eq.trans ?_ (congrArg Prod.fst e)
    simp only [inCube]
    linarith
  have e2 : (inCube ε l).2.1 = y := by
    refine Eq.trans ?_ (congrArg (fun p => p.2.1) e)
    simp only [inCube]
    rw [show l 0 + l 2 - l 1 - l 3 = m 0 + m 2 - m 1 - m 3 by linarith]
  have hfoot : 1 - 4 * l i = 2 * r := by
    by_contra hne
    have hB' := hB (lt_of_le_of_ne (by linarith [h.mem.2]) (Ne.symm hne))
    rw [hcube, hc] at e2
    have : |B| ≤ r := by
      refine le_of_eq_of_le ?_ hy
      rw [← e2]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> simp [inCube]
    linarith [le_abs_self B]
  refine ⟨by linarith, ?_⟩
  have e3 : (inCube ε l).2.2 = 0 := by
    rw [hcube, hfoot, legCurve_of_le hr.1 _ (by linarith [hr.1])]
  have e4 : inCube ε l = inCube ε m := by
    rw [e]
    exact Prod.ext e1 (Prod.ext e2 e3)
  rw [← Fin.sum_univ_four] at hl hm
  rw [← bary_lastThree hl, ← bary_lastThree hm] at e4 ⊢
  rw [← ofCube_inCube ε (lastThree l), e4, ofCube_inCube]

/-- At the foot all coordinates change at the same speed. -/
theorem hasDerivAt_bary_dualLine (hr : 0 < r) (j : Fin 4) :
    HasDerivAt (fun x => bary (dualLine ε r i x) j) ((-1) ^ ((i : ℕ) + j))
      ((1 - 2 * r) / 4) := by
  have h : ∃ a : ℝ, ∀ x, (1 - 3 * r) / 4 ≤ x →
      bary (dualLine ε r i x) j = (-1) ^ ((i : ℕ) + j) * x + a := by
    let c := -inCube ε (Pi.single i 1)
    refine ⟨bary (ofCube ε (r * c.1, (1 - r) * c.2.1, 0)) j, fun x hx => ?_⟩
    rw [dualLine, legCurve_of_le hr _ (by linarith)]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [c, inCube, bary_apply, ofCube] <;> ring
  obtain ⟨a, ha⟩ := h
  have h1 : HasDerivAt (fun x : ℝ => (-1) ^ ((i : ℕ) + j) * x + a) ((-1) ^ ((i : ℕ) + j))
      ((1 - 2 * r) / 4) := by
    simpa using ((hasDerivAt_id ((1 - 2 * r) / 4)).const_mul ((-1 : ℝ) ^ ((i : ℕ) + j))).add_const a
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds (show (1 - 3 * r) / 4 < (1 - 2 * r) / 4 by linarith)] with x hx
  exact ha x hx

/-- **The front of the coupon is that of the line at its foot.** -/
theorem isInFront_foot (i : Fin 4) {a : ℝ} (ha : a ≠ 0) :
    IsInFront i (fun j => (-1) ^ ((i : ℕ) + j) * a) ![-1, -1, 1, 1] := by
  fin_cases i
  · refine ⟨1, one_pos, -1, -a⁻¹, ?_⟩
    ext j
    fin_cases j <;> simp [Fin.succAbove] <;> linarith [inv_mul_cancel₀ ha]
  · refine ⟨2, two_pos, 0, -a⁻¹, ?_⟩
    ext j
    fin_cases j <;> simp [Fin.succAbove] <;> linarith [inv_mul_cancel₀ ha]
  · refine ⟨2, two_pos, 0, a⁻¹, ?_⟩
    ext j
    fin_cases j <;> simp [Fin.succAbove] <;> linarith [inv_mul_cancel₀ ha]
  · refine ⟨1, one_pos, 1, a⁻¹, ?_⟩
    ext j
    fin_cases j <;> simp [Fin.succAbove] <;> linarith [inv_mul_cancel₀ ha]

end FurtherNotions.DualGraph

end
