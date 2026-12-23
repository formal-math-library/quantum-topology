/-
The edges of a truncated tetrahedron that meet hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Realisation

/-!
# The edges of a truncated tetrahedron

An edge is the part of the line through two vertices between their polar planes; it has points in
hyperbolic space exactly when its two faces are not tangent, that is, when its angle is not `0`.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.edge_nonempty_iff`: the edges with an angle other than `0`.
-/

noncomputable section

open Real

namespace UpperHalfSpace

namespace TruncatedTetrahedron

variable (T : TruncatedTetrahedron)

/-- The two ends of an edge, in terms of the pairings of their scaled vertices. -/
theorem one_sub_normalGram_sq (e : Equiv.Perm (Fin 4)) :
    1 - T.normalGram (e 0) (e 1) ^ 2 = -T.normalGram.det *
      (minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 3)) ^ 2 -
        minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2)) *
          minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3))) := by
  obtain ⟨-, -, h, -⟩ := adjugate_fin_four_unit (M := T.normalGram.submatrix e e)
    (Matrix.IsSymm.ext fun a b => by simp [normalGram, minkowskiPairing_comm (T.unitNormal (e b))])
    (fun a => T.normalGram_self (e a))
  rw [Matrix.det_submatrix_equiv_self, Matrix.adjugate_submatrix_equiv_self] at h
  simp only [Matrix.submatrix_apply, T.adjugate_normalGram] at h
  have hd := T.det_normalGram_neg.ne
  apply mul_left_cancel₀ hd
  linear_combination h

/-- An edge meets the space exactly when its two faces are not tangent: the entry of the Gram
matrix of the two normals has absolute value below `1`. -/
theorem edge_nonempty_iff_normalGram {p q : Fin 4} (hpq : p ≠ q) :
    (T.edge p q).Nonempty ↔ T.normalGram p q ^ 2 < 1 := by
  obtain ⟨k, hpk, hqk⟩ : ∃ k, p ≠ k ∧ q ≠ k := by
    clear hpq
    revert p q
    decide
  obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hpq hpk hqk
  have hne : (e 2 : Fin 4) ≠ e 3 := e.injective.ne (by decide)
  set v := T.dualVertex
  set A := minkowskiPairing (v (e 2)) (v (e 2)) with hA
  set B := minkowskiPairing (v (e 3)) (v (e 3)) with hB
  set C := minkowskiPairing (v (e 2)) (v (e 3)) with hC
  have hA0 : A < 0 := T.minkowskiPairing_dualVertex_self_neg _
  have hB0 : B < 0 := T.minkowskiPairing_dualVertex_self_neg _
  have hid : 1 - T.normalGram (e 0) (e 1) ^ 2 = -T.normalGram.det * (C ^ 2 - A * B) :=
    T.one_sub_normalGram_sq e
  have hd := neg_pos.2 T.det_normalGram_neg
  have hsq : ∀ a b : ℝ, minkowskiPairing (a • v (e 2) + b • v (e 3))
      (a • v (e 2) + b • v (e 3)) = A * a ^ 2 + 2 * C * a * b + B * b ^ 2 := fun a b => by
    simp only [hA, hB, hC, minkowskiPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, -, h1⟩
    rw [T.toSet_eq, Set.mem_ofPred_eq] at hx
    set a := minkowskiPairing (toMinkowski x) (T.unitNormal (e 2))
    set b := minkowskiPairing (toMinkowski x) (T.unitNormal (e 3))
    have hX : toMinkowski x = a • v (e 2) + b • v (e 3) := by
      conv_lhs => rw [← T.sum_pairing_smul_dualVertex (toMinkowski x)]
      rw [← Equiv.sum_comp e, Fin.sum_univ_four]
      simp [unitNormal, minkowskiPairing_smul_right, h0, h1, v, a, b]
    have h := hsq a b
    rw [← hX, toMinkowski_self] at h
    have ha : 0 ≤ a := (hx (e 2)).1
    have hb : 0 ≤ b := (hx (e 3)).1
    have : 0 < C ^ 2 - A * B := by
      by_contra hle
      push Not at hle
      nlinarith [sq_nonneg (A * a + C * b), mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg b)]
    linarith [mul_pos hd this]
  · intro hlt
    have hgap : 0 < C ^ 2 - A * B := pos_of_mul_pos_right (by linarith : 0 < -T.normalGram.det *
      (C ^ 2 - A * B)) hd.le
    have hC0 : 0 < C := (T.dualVertex_pairing_bounds hne).1
    set r := √(-A) with hr
    set s := √(-B) with hs
    have hr0 : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hA0)
    have hs0 : 0 < s := Real.sqrt_pos.2 (neg_pos.2 hB0)
    have hrA : r ^ 2 = -A := Real.sq_sqrt (neg_nonneg.2 hA0.le)
    have hsB : s ^ 2 = -B := Real.sq_sqrt (neg_nonneg.2 hB0.le)
    have hrs : r * s < C := by
      refine lt_of_pow_lt_pow_left₀ 2 hC0.le ?_
      rw [mul_pow, hrA, hsB]
      linarith
    have hQ : 0 < A * s ^ 2 + 2 * C * s * r + B * r ^ 2 := by
      have e1 : A * s ^ 2 + 2 * C * s * r + B * r ^ 2 = 2 * (s * r) * (C - r * s) := by
        linear_combination (s ^ 2) * hrA + r ^ 2 * hsB
      rw [e1]
      exact mul_pos (by positivity) (by linarith)
    set m := (√(A * s ^ 2 + 2 * C * s * r + B * r ^ 2))⁻¹ with hm
    have hm0 : 0 < m := inv_pos.2 (Real.sqrt_pos.2 hQ)
    set X := (m * s) • v (e 2) + (m * r) • v (e 3) with hX
    have hXX : minkowskiPairing X X = 1 := by
      rw [hX, hsq]
      calc A * (m * s) ^ 2 + 2 * C * (m * s) * (m * r) + B * (m * r) ^ 2
          = m ^ 2 * (A * s ^ 2 + 2 * C * s * r + B * r ^ 2) := by ring
        _ = 1 := by rw [hm, inv_pow, Real.sq_sqrt hQ.le]; exact inv_mul_cancel₀ hQ.ne'
    have hdual := T.minkowskiPairing_dualVertex_unitNormal
    have hn : ∀ i, minkowskiPairing X (T.unitNormal i) =
        m * s * (if e 2 = i then 1 else 0) + m * r * (if e 3 = i then 1 else 0) := fun i => by
      rw [hX, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left,
        hdual, hdual]
    have hv : ∀ i, 0 ≤ minkowskiPairing X (v i) := fun i => by
      rw [hX, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left]
      by_cases i2 : i = e 2
      · subst i2
        rw [minkowskiPairing_comm (v (e 3)), ← hA, ← hC]
        have : 0 ≤ m * r * (C - r * s) := by
          have : 0 ≤ C - r * s := by linarith
          positivity
        have e1 : m * s * A + m * r * C = m * r * (C - r * s) := by
          linear_combination m * s * hrA
        linarith
      by_cases i3 : i = e 3
      · subst i3
        rw [← hB, ← hC]
        have : 0 ≤ m * s * (C - r * s) := by
          have : 0 ≤ C - r * s := by linarith
          positivity
        have e1 : m * s * C + m * r * B = m * s * (C - r * s) := by
          linear_combination m * r * hsB
        linarith
      have := (T.dualVertex_pairing_bounds (Ne.symm i2)).1
      have := (T.dualVertex_pairing_bounds (Ne.symm i3)).1
      positivity
    have hX0 : 0 < X 0 := by
      refine (minkowskiPairing_pos_iff T.axis_self_pos (hXX.symm ▸ one_pos) T.axis_zero_pos).1 ?_
      rw [hX, minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right]
      have := T.axis_dualVertex_pos (e 2); have := T.axis_dualVertex_pos (e 3)
      positivity
    obtain ⟨x, hx⟩ := exists_toMinkowski_eq hXX hX0
    have mem : x ∈ T.toSet := by
      rw [T.toSet_eq, Set.mem_ofPred_eq]
      refine fun i => ⟨?_, hx ▸ hv i⟩
      rw [hx, hn]
      split_ifs <;> positivity
    have hzero : ∀ i, i ≠ e 2 → i ≠ e 3 → minkowskiPairing (toMinkowski x) (T.normal i) = 0 :=
      fun i h2 h3 => by
        have h := hn i
        rw [← hx, if_neg (Ne.symm h2), if_neg (Ne.symm h3), unitNormal,
          minkowskiPairing_smul_right] at h
        simpa [(T.sqrt_neg_normal_pos i).ne'] using h
    exact ⟨x, ⟨mem, hzero _ (e.injective.ne (by decide)) (e.injective.ne (by decide))⟩,
      mem, hzero _ (e.injective.ne (by decide)) (e.injective.ne (by decide))⟩

/-- **An edge meets hyperbolic space exactly when its dihedral angle is not `0`.** -/
theorem edge_nonempty_iff {p q : Fin 4} (hpq : p ≠ q) :
    (T.edge p q).Nonempty ↔ T.angles (edgeIndex p q) ≠ 0 := by
  rw [edge_nonempty_iff_normalGram T hpq, ← T.gramMatrix_angles, gramMatrix, Matrix.of_apply,
    if_neg hpq, neg_sq]
  obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 T.isHyperidealAngles_angles
  have hlt : ∀ k, |T.angles k| < π := fun k => by
    have h0 : ∀ i, 0 ≤ |T.angles i| := fun i => abs_nonneg _
    have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4; have := h0 5
    fin_cases k <;> simp <;> linarith
  set a := T.angles (edgeIndex p q)
  have ha : |a| < π := hlt _
  rw [Real.cos_sq', sub_lt_self_iff, sq_pos_iff]
  refine ⟨fun h h0 => h (by rw [h0, Real.sin_zero]), fun h h0 => h ?_⟩
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 ha).1 (abs_lt.1 ha).2).1 h0

end TruncatedTetrahedron

end UpperHalfSpace
