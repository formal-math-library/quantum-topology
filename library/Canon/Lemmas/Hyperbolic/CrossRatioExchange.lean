/-
The shear-bend cross-ratio under a diagonal exchange and round a parabolic cusp.
-/
import Canon.Hyperbolic.ShearBend
import Canon.Lemmas.Hyperbolic.ShapeParameter

/-!
# Cross-ratios under a diagonal exchange and round a parabolic cusp

Four points `a, b, c, d` of `ℂ ∪ {∞}` stand for the vertices, in counterclockwise order, of the
square on which a diagonal exchange replaces the diagonal `ac` by `bd`.  If `x` is the shear-bend
cross-ratio of `ac`, then `x ≠ -1` and that of `bd` is `x⁻¹` (Bonahon–Liu, Lemma 32).

Round a vertex `P` fixed by a parabolic transformation `g`, with neighbours `w i` such that
`w (i + m) = g • w i`, the product of the cross-ratios of the edges `P (w i)` over one period is
`1` (Bonahon–Liu, Lemma 39).

## Main results

* `Hyperbolic.shearBendRatio_exchange_diagonal`: the new diagonal.
* `Hyperbolic.one_add_shearBendRatio_ne_zero`: `x ≠ -1`.
* `Hyperbolic.prod_shearBendRatio_eq_one_of_parabolic`: the product round a cusp.
-/

noncomputable section

namespace Hyperbolic

variable {a b c d u : OnePoint ℂ}

/-- Different points have non-zero bracket. -/
theorem idealBracket_ne_zero {x y : OnePoint ℂ} (h : x ≠ y) : idealBracket x y ≠ 0 :=
  fun h0 => h (idealBracket_eq_zero_iff.1 h0)

/-- The cross-ratio is symmetric under turning the square by a half turn. -/
theorem shearBendRatio_half_turn (a b c d : OnePoint ℂ) :
    shearBendRatio c a b d = shearBendRatio a c d b := by
  unfold shearBendRatio
  ring

/-- The new diagonal has the inverse cross-ratio. -/
theorem shearBendRatio_exchange_diagonal (a b c d : OnePoint ℂ) :
    shearBendRatio b d a c = (shearBendRatio a c d b)⁻¹ := by
  unfold shearBendRatio
  rw [inv_div, idealBracket_comm b c, idealBracket_comm a d, idealBracket_comm a b,
    idealBracket_comm c d]
  ring

/-- One plus the cross-ratio of a diagonal is the ratio of the products of the diagonals and of
two opposite sides. -/
theorem one_add_shearBendRatio (hbc : b ≠ c) (hda : d ≠ a) :
    1 + shearBendRatio a c d b =
      -(idealBracket a c * idealBracket b d) / (idealBracket d a * idealBracket b c) := by
  have h1 := idealBracket_ne_zero hbc
  have h2 := idealBracket_ne_zero hda
  have h := idealBracket_plucker a b c d
  unfold shearBendRatio
  rw [idealBracket_comm c d, idealBracket_comm a b]
  rw [idealBracket_comm d a] at h
  field_simp
  linear_combination -h

/-- The cross-ratio of a diagonal is not `-1` when the end points of the other are different. -/
theorem one_add_shearBendRatio_ne_zero (hac : a ≠ c) (hbd : b ≠ d) (hbc : b ≠ c) (hda : d ≠ a) :
    1 + shearBendRatio a c d b ≠ 0 := by
  rw [one_add_shearBendRatio hbc hda]
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (idealBracket_ne_zero hac)
    (idealBracket_ne_zero hbd))) (mul_ne_zero (idealBracket_ne_zero hda)
    (idealBracket_ne_zero hbc))

/-- A parabolic transformation fixing `P` preserves the quantity `[x, y] / ([x, P] [y, P])`,
the difference of `x` and `y` when `P` is `∞`. -/
theorem idealBracket_div_smul_of_parabolic {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (htr : (g 0 0 + g 1 1) ^ 2 = 4) {P : OnePoint ℂ}
    (hP : Matrix.SpecialLinearGroup.toGL g • P = P) (x y : OnePoint ℂ) :
    idealBracket (Matrix.SpecialLinearGroup.toGL g • x) (Matrix.SpecialLinearGroup.toGL g • y) /
        (idealBracket (Matrix.SpecialLinearGroup.toGL g • x) P *
          idealBracket (Matrix.SpecialLinearGroup.toGL g • y) P) =
      idealBracket x y / (idealBracket x P * idealBracket y P) := by
  have hdet := HalfSpaceAux.det_entries g
  choose l hl h1 h2 using exists_homogeneousCoord_smul g
  have hb : ∀ z w, idealBracket z w = l z * l w *
      idealBracket (Matrix.SpecialLinearGroup.toGL g • z)
        (Matrix.SpecialLinearGroup.toGL g • w) := fun z w => by
    simp only [idealBracket]
    linear_combination (-(homogeneousCoord z).1 * (homogeneousCoord w).2 +
      (homogeneousCoord z).2 * (homogeneousCoord w).1) * hdet +
      (g 1 0 * (homogeneousCoord w).1 + g 1 1 * (homogeneousCoord w).2) * h1 z +
      (l z * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL g • z)).1) * h2 w -
      (g 0 0 * (homogeneousCoord w).1 + g 0 1 * (homogeneousCoord w).2) * h2 z -
      (l z * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL g • z)).2) * h1 w
  have hlP : l P ^ 2 = 1 := by
    have e1 := h1 P
    have e2 := h2 P
    rw [hP] at e1 e2
    have h0 : (homogeneousCoord P).1 ≠ 0 ∨ (homogeneousCoord P).2 ≠ 0 := by
      induction P using OnePoint.rec <;> simp [homogeneousCoord]
    have hchar : l P ^ 2 - (g 0 0 + g 1 1) * l P + 1 = 0 := by
      rcases h0 with h0 | h0
      · exact (mul_eq_zero.1 (show (homogeneousCoord P).1 *
          (l P ^ 2 - (g 0 0 + g 1 1) * l P + 1) = 0 by
            linear_combination (g 1 1 - l P) * e1 - g 0 1 * e2 -
              (homogeneousCoord P).1 * hdet)).resolve_left h0
      · exact (mul_eq_zero.1 (show (homogeneousCoord P).2 *
          (l P ^ 2 - (g 0 0 + g 1 1) * l P + 1) = 0 by
            linear_combination (g 0 0 - l P) * e2 - g 1 0 * e1 -
              (homogeneousCoord P).2 * hdet)).resolve_left h0
    have hsq : (l P - (g 0 0 + g 1 1) / 2) ^ 2 = 0 := by
      linear_combination hchar + (1 / 4 : ℂ) * htr
    have hlt : l P = (g 0 0 + g 1 1) / 2 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
    rw [hlt, div_pow, htr]
    norm_num
  rw [hb x y, hb x P, hb y P, hP]
  have := hl x
  have := hl y
  have := hl P
  by_cases hxP : idealBracket (Matrix.SpecialLinearGroup.toGL g • x) P = 0
  · simp [hxP]
  by_cases hyP : idealBracket (Matrix.SpecialLinearGroup.toGL g • y) P = 0
  · simp [hyP]
  field_simp
  rw [hlP]
  ring

/-- **The product round a parabolic cusp.**  If the neighbours `w i` of a vertex `P` are
different from `P`, consecutive ones are different and `w (i + m) = g • w i` for a parabolic `g`
fixing `P`, the product of the cross-ratios of the edges `P (w i)` over one period is `1`. -/
theorem prod_shearBendRatio_eq_one_of_parabolic {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (htr : (g 0 0 + g 1 1) ^ 2 = 4) {P : OnePoint ℂ}
    (hP : Matrix.SpecialLinearGroup.toGL g • P = P) {w : ℕ → OnePoint ℂ}
    (hwP : ∀ i, w i ≠ P) (hw : ∀ i, w (i + 1) ≠ w i) {m : ℕ}
    (hper : ∀ i, i ≤ 1 → w (i + m) = Matrix.SpecialLinearGroup.toGL g • w i) :
    ∏ i ∈ Finset.range m, shearBendRatio P (w (i + 1)) (w (i + 2)) (w i) = 1 := by
  set δ : ℕ → ℂ := fun i =>
    idealBracket (w (i + 1)) (w i) / (idealBracket (w (i + 1)) P * idealBracket (w i) P) with hδ
  have hδ0 : ∀ i, δ i ≠ 0 := fun i =>
    div_ne_zero (idealBracket_ne_zero (hw i))
      (mul_ne_zero (idealBracket_ne_zero (hwP _)) (idealBracket_ne_zero (hwP _)))
  have hratio : ∀ i, shearBendRatio P (w (i + 1)) (w (i + 2)) (w i) = δ (i + 1) / δ i := by
    intro i
    simp only [hδ, shearBendRatio]
    rw [idealBracket_comm (w i) (w (i + 1))]
    have := idealBracket_ne_zero (hw i)
    have := idealBracket_ne_zero (hwP i)
    have := idealBracket_ne_zero (hwP (i + 1))
    have := idealBracket_ne_zero (hwP (i + 2))
    field_simp
  have htel : ∀ n, ∏ i ∈ Finset.range n, shearBendRatio P (w (i + 1)) (w (i + 2)) (w i) =
      δ n / δ 0 := by
    intro n
    induction n with
    | zero => simp [div_self (hδ0 0)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, hratio]
      have := hδ0 n
      have := hδ0 0
      field_simp
  have hend : δ m = δ 0 := by
    have e0 := hper 0 zero_le_one
    have e1 := hper 1 le_rfl
    rw [zero_add] at e0
    rw [add_comm] at e1
    simp only [hδ, zero_add, e0, e1]
    exact idealBracket_div_smul_of_parabolic htr hP (w 1) (w 0)
  rw [htel, hend, div_self (hδ0 0)]

end Hyperbolic

end
