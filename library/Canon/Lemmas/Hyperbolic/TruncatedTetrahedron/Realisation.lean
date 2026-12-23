/-
A truncated tetrahedron with given dihedral angles.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Truncated tetrahedra with given angles

Six angles in `[0, π]` with sum below `π` at each of the four vertices are the dihedral angles of
a truncated tetrahedron: their Gram matrix has exactly one negative eigenvalue, so it is the Gram
matrix of four vectors of Minkowski space.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_normals`.
* `UpperHalfSpace.TruncatedTetrahedron.exists_angles_eq`.
-/

noncomputable section

open Real Matrix

namespace UpperHalfSpace.TruncatedTetrahedron

/-- Four vectors with the pairings `-gramMatrix α`, if the determinant is negative. -/
theorem exists_normals {α : Fin 6 → ℝ} (hdet : (gramMatrix α).det < 0) :
    ∃ n : Fin 4 → Fin 4 → ℝ, ∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j := by
  have hG : (gramMatrix α).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact gramMatrix_isSymm α
  set lam := hG.eigenvalues with hlam
  set U : Matrix (Fin 4) (Fin 4) ℝ := (hG.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) with hU
  have hsum : ∀ i j, gramMatrix α i j = ∑ a, lam a * (U i a * U j a) := fun i j => by
    conv_lhs => rw [hG.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, star_trivial,
      diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => by simp [U, lam]; ring
  have hUU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.1 hG.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hprod : ∏ a, lam a < 0 := by
    rw [hG.det_eq_prod_eigenvalues] at hdet
    simpa using hdet
  obtain ⟨a₀, ha₀⟩ : ∃ a, lam a < 0 := by
    by_contra! h
    exact absurd hprod (not_lt.2 (Finset.prod_nonneg fun a _ => h a))
  have huniq : ∀ a, a ≠ a₀ → 0 ≤ lam a := by
    intro b hb
    by_contra! hb'
    -- two negative eigenvalues give a third one
    obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hb
    rw [← Equiv.prod_comp e, Fin.prod_univ_four] at hprod
    have h23 : 0 < lam (e 2) * lam (e 3) := mul_pos_of_neg_of_neg hb' ha₀
    have h01 : lam (e 0) * lam (e 1) < 0 := by
      by_contra! h; nlinarith [mul_nonneg h h23.le]
    obtain ⟨d, c, hdc, hd, hc⟩ : ∃ d c : Fin 4, ((d = 0 ∧ c = 1) ∨ (d = 1 ∧ c = 0)) ∧
        0 < lam (e d) ∧ lam (e c) < 0 := by
      rcases mul_neg_iff.1 h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      exacts [⟨0, 1, .inl ⟨rfl, rfl⟩, h0, h1⟩, ⟨1, 0, .inr ⟨rfl, rfl⟩, h1, h0⟩]
    -- a vector of the plane of two faces orthogonal to the positive eigenvector
    obtain ⟨x0, x1, hx, hxd⟩ : ∃ x0 x1 : ℝ, (x0 ≠ 0 ∨ x1 ≠ 0) ∧
        x0 * U 0 (e d) + x1 * U 1 (e d) = 0 := by
      by_cases h : U 0 (e d) = 0 ∧ U 1 (e d) = 0
      · exact ⟨1, 0, .inl one_ne_zero, by simp [h.1]⟩
      · refine ⟨-U 1 (e d), U 0 (e d), ?_, by ring⟩
        by_contra! h'
        exact h ⟨h'.2, by simpa using h'.1⟩
    set q : Fin 4 → ℝ := fun a => x0 * U 0 a + x1 * U 1 a with hq
    have hcos : x0 ^ 2 + x1 ^ 2 - 2 * cos (α 0) * (x0 * x1) = ∑ a, lam a * q a ^ 2 := by
      have h00 := hsum 0 0; have h01' := hsum 0 1; have h11 := hsum 1 1
      simp only [Fin.sum_univ_four] at h00 h01' h11 ⊢
      simp [gramMatrix, edgeIndex] at h00 h01' h11
      simp only [hq]
      linear_combination x0 ^ 2 * h00 + 2 * x0 * x1 * h01' + x1 ^ 2 * h11
    have hnn : 0 ≤ x0 ^ 2 + x1 ^ 2 - 2 * cos (α 0) * (x0 * x1) := by
      have := mul_nonneg (sub_nonneg.2 (Real.cos_le_one (α 0))) (sq_nonneg (x0 + x1))
      have := mul_nonneg (sub_nonneg.2 (Real.neg_one_le_cos (α 0))) (sq_nonneg (x0 - x1))
      linarith
    rw [← Equiv.sum_comp e, Fin.sum_univ_four] at hcos
    have n2 := mul_nonpos_of_nonpos_of_nonneg hb'.le (sq_nonneg (q (e 2)))
    have n3 := mul_nonpos_of_nonpos_of_nonneg ha₀.le (sq_nonneg (q (e 3)))
    have nc := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg (q (e c)))
    have zd : lam (e d) * q (e d) ^ 2 = 0 := by simp [hq, hxd]
    have hz : ∀ a, q (e a) = 0 := by
      have k2 : q (e 2) = 0 := by
        by_contra h
        have := mul_neg_of_neg_of_pos hb' (pow_two_pos_of_ne_zero h)
        rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have k3 : q (e 3) = 0 := by
        by_contra h
        have := mul_neg_of_neg_of_pos ha₀ (pow_two_pos_of_ne_zero h)
        rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have kc : q (e c) = 0 := by
        by_contra h
        have := mul_neg_of_neg_of_pos hc (pow_two_pos_of_ne_zero h)
        rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have kd : q (e d) = 0 := hxd
      intro a
      rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> assumption
    have hUi : ∀ i j, ∑ a, U i a * U j a = if i = j then 1 else 0 := fun i j => by
      rw [← one_apply, ← hUU, mul_apply]
      rfl
    have h00 := hUi 0 0; have h01' := hUi 0 1; have h11 := hUi 1 1
    have hq0 : ∀ a, q a = 0 := fun a => by simpa using hz (e.symm a)
    simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq] at h00 h01' h11
    simp only [hq] at hq0
    rcases hx with hx | hx <;> apply hx
    · linear_combination -x0 * h00 - x1 * h01' + U 0 0 * hq0 0 + U 0 1 * hq0 1 + U 0 2 * hq0 2 +
        U 0 3 * hq0 3
    · linear_combination -x0 * h01' - x1 * h11 + U 1 0 * hq0 0 + U 1 1 * hq0 1 + U 1 2 * hq0 2 +
        U 1 3 * hq0 3
  set e := Equiv.swap 0 a₀ with he
  refine ⟨fun i c => √|lam (e c)| * U i (e c), fun i j => ?_⟩
  rw [hsum, ← Equiv.sum_comp e, Fin.sum_univ_four]
  have hneg : |lam (e 0)| = -lam (e 0) := abs_of_neg (by rwa [he, Equiv.swap_apply_left])
  have hpos : ∀ c, c ≠ 0 → |lam (e c)| = lam (e c) := fun c hc => abs_of_nonneg <| huniq _ fun h =>
    hc (e.injective (h.trans (Equiv.swap_apply_left 0 a₀).symm))
  have hs : ∀ c, √|lam (e c)| * √|lam (e c)| = |lam (e c)| := fun c =>
    Real.mul_self_sqrt (abs_nonneg _)
  simp only [minkowskiPairing]
  linear_combination (U i (e 0) * U j (e 0)) * ((hs 0).trans hneg) -
    (U i (e 1) * U j (e 1)) * ((hs 1).trans (hpos 1 (by decide))) -
    (U i (e 2) * U j (e 2)) * ((hs 2).trans (hpos 2 (by decide))) -
    (U i (e 3) * U j (e 3)) * ((hs 3).trans (hpos 3 (by decide)))

/-- **Every six angles in `[0, π]` with sums below `π` at the vertices are the dihedral angles of a
truncated tetrahedron.** -/
theorem exists_angles_eq {α : Fin 6 → ℝ} (h : IsHyperidealAngles α)
    (hα : ∀ k, α k ∈ Set.Icc 0 π) : ∃ T : TruncatedTetrahedron, T.angles = α := by
  have hd := h.det_gramMatrix_neg
  obtain ⟨n, hn⟩ := exists_normals hd
  set w := gramDual α n with hw
  have hdual := gramDual_pairing hd.ne hn
  have hww := gramDual_pairing_gramDual hd.ne hn
  simp only [← hw] at hdual hww
  have hneg : ∀ t, minkowskiPairing (w t) (w t) < 0 := fun t => by
    rw [hww]
    exact div_neg_of_pos_of_neg (neg_pos.2 (h.adjugate_self_neg t)) hd
  set s := fun t => √(-minkowskiPairing (w t) (w t)) with hs
  have hs0 : ∀ t, 0 < s t := fun t => Real.sqrt_pos.2 (neg_pos.2 (hneg t))
  have hself : ∀ t, minkowskiPairing (w t) (w t) = -s t ^ 2 := fun t => by
    rw [hs, Real.sq_sqrt (neg_nonneg.2 (hneg t).le), neg_neg]
  have hoff : ∀ t u, t ≠ u → s t * s u ≤ minkowskiPairing (w t) (w u) := fun t u htu => by
    have hp : 0 < minkowskiPairing (w t) (w u) := by
      rw [hww]
      exact div_pos_of_neg_of_neg (neg_lt_zero.2 (h.adjugate_pos htu)) hd
    refine le_of_pow_le_pow_left₀ two_ne_zero hp.le ?_
    rw [mul_pow, ← neg_mul_neg, ← hself, ← hself, hww, hww, hww, div_mul_div_comm, div_pow, sq
      (gramMatrix α).det, neg_mul_neg, neg_sq]
    exact div_le_div_of_nonneg_right (h.mul_self_le_adjugate_sq htu) (mul_self_nonneg _)
  set X := ∑ t, (s t)⁻¹ • w t with hX
  have hXn : ∀ i, minkowskiPairing X (n i) = (s i)⁻¹ := fun i => by
    simp [hX, minkowskiPairing_sum_left, minkowskiPairing_smul_left, hdual]
  have hXw : ∀ u, 0 < minkowskiPairing X (w u) := fun u => by
    rw [hX, minkowskiPairing_sum_left, ← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    simp only [minkowskiPairing_smul_left]
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase u)
      (fun t => (s t)⁻¹ * minkowskiPairing (w t) (w u)) (s u) fun t ht => by
        rw [le_inv_mul_iff₀ (hs0 t)]; exact hoff t u (Finset.ne_of_mem_erase ht)
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 : (s u)⁻¹ * minkowskiPairing (w u) (w u) = -s u := by
      rw [hself]; have := hs0 u; field_simp
    push_cast at h1
    linarith [hs0 u]
  have hXX : 0 < minkowskiPairing X X := by
    nth_rw 2 [hX]
    simp only [minkowskiPairing_sum_right, minkowskiPairing_smul_right]
    exact Finset.sum_pos (fun t _ => mul_pos (inv_pos.2 (hs0 t)) (hXw t)) Finset.univ_nonempty
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * X 0 := by
    have hne : X 0 ≠ 0 := fun h0 => by
      simp only [minkowskiPairing, h0] at hXX
      nlinarith [sq_nonneg (X 1), sq_nonneg (X 2), sq_nonneg (X 3)]
    rcases hne.lt_or_gt with h0 | h0
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  have pair : ∀ x y, minkowskiPairing (ε • x) (ε • y) = minkowskiPairing x y := fun x y => by
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, hε, one_mul]
  obtain ⟨p, hp⟩ := exists_toMinkowski_eq (x := (√(minkowskiPairing X X))⁻¹ • ε • X) (by
      rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, pair, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hXX.le, inv_mul_cancel₀ hXX.ne'])
    (by simp only [Pi.smul_apply, smul_eq_mul]; positivity)
  refine ⟨⟨fun i => ε • n i, fun t => ε • w t, fun i => ?_, fun i t hit => ?_, fun t => ?_,
    fun t => ?_, ⟨p, fun i => ?_⟩, fun i j hij => ?_, fun i j hij q hq => ?_⟩, funext fun k => ?_⟩
  · rw [pair, hn]; simp [gramMatrix]
  · rw [pair, hdual, if_neg hit.symm]
  · simp [pair, hdual]
  · rw [pair]; exact hneg t
  · rw [hp, minkowskiPairing_smul_left, pair, hXn]
    exact mul_nonneg (by positivity) (inv_nonneg.2 (hs0 i).le)
  · obtain ⟨k, hk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
      clear hij
      revert i j
      decide
    obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hij hk.1 hk.2
    set z := (s (e 2))⁻¹ • w (e 2) + (s (e 3))⁻¹ • w (e 3) with hz
    have hzn : ∀ i, minkowskiPairing z (n i) =
        (if e 2 = i then (s (e 2))⁻¹ else 0) + if e 3 = i then (s (e 3))⁻¹ else 0 := fun i => by
      simp [hz, minkowskiPairing_add_left, minkowskiPairing_smul_left, hdual]
    refine ⟨ε • z, fun h0 => ?_, ?_, ?_, ?_, fun l => ?_⟩
    · have := hzn (e 2)
      rw [← pair, h0, if_pos rfl, if_neg (e.injective.ne (by decide))] at this
      simp [minkowskiPairing] at this
      exact (hs0 _).ne this
    · rw [pair, hz]
      simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
        minkowskiPairing_smul_right, hself, minkowskiPairing_comm (w (e 3)) (w (e 2))]
      have h1 : 1 ≤ (s (e 2))⁻¹ * ((s (e 3))⁻¹ * minkowskiPairing (w (e 2)) (w (e 3))) := by
        rw [le_inv_mul_iff₀ (hs0 _), le_inv_mul_iff₀ (hs0 _), mul_one, mul_comm]
        exact hoff _ _ (e.injective.ne (by decide))
      have := hs0 (e 2); have := hs0 (e 3)
      field_simp at h1 ⊢
      linarith
    · rw [pair, hzn, if_neg (e.injective.ne (by decide)), if_neg (e.injective.ne (by decide)),
        add_zero]
    · rw [pair, hzn, if_neg (e.injective.ne (by decide)), if_neg (e.injective.ne (by decide)),
        add_zero]
    · rw [pair, hzn]
      have := inv_nonneg.2 (hs0 (e 2)).le; have := inv_nonneg.2 (hs0 (e 3)).le
      split_ifs <;> linarith
  · obtain ⟨h1, h2⟩ := hq
    set z := s j • w i + s i • w j with hz
    have hne : ε • z ≠ 0 := fun h0 => by
      have h3 : minkowskiPairing z (n i) = s j := by
        simp [hz, minkowskiPairing_add_left, minkowskiPairing_smul_left, hdual, hij.symm]
      rw [← pair, h0] at h3
      simp [minkowskiPairing] at h3
      exact (hs0 _).ne' h3.symm
    have hlt := minkowskiPairing_self_neg hne ((toMinkowski_self q).symm ▸ one_pos) (by
      rw [minkowskiPairing_smul_right] at h1 h2
      rw [minkowskiPairing_comm, minkowskiPairing_smul_right, hz, minkowskiPairing_add_right,
        minkowskiPairing_smul_right, minkowskiPairing_smul_right]
      linear_combination s j * h1 + s i * h2)
    rw [pair, hz] at hlt
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hself, minkowskiPairing_comm (w j) (w i)] at hlt
    have := mul_le_mul_of_nonneg_left (hoff i j hij) (mul_pos (hs0 i) (hs0 j)).le
    linarith
  · simp only [angles, dihedralAngle, pair, hn]
    fin_cases k <;> simp [gramMatrix, edgeIndex, Real.arccos_cos (hα _).1 (hα _).2]

end UpperHalfSpace.TruncatedTetrahedron
