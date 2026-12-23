/-
The signs of the cofactors of the Gram matrix of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Gram

/-!
# Cofactors of the Gram matrix of six dihedral angles

At each of the four vertices of a truncated tetrahedron the three angles have sum below `π`.  For
such angles the diagonal cofactors of the Gram matrix are negative, the others are positive and
the determinant is negative.  Conversely these signs bound the sums of the angles.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.IsHyperidealAngles.adjugate_self_neg`, `adjugate_pos`,
  `det_gramMatrix_neg`.
* `UpperHalfSpace.TruncatedTetrahedron.adjugate_sq_sub_mul`: the identity of an edge.
* `UpperHalfSpace.TruncatedTetrahedron.isHyperidealAngles_of_adjugate`.
-/

noncomputable section

open Real Matrix

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The absolute values of the three angles at each vertex have sum below `π`. -/
def IsHyperidealAngles (α : Fin 6 → ℝ) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    |α (edgeIndex i j)| + |α (edgeIndex i k)| + |α (edgeIndex j k)| < π

/-- The four sums at the vertices suffice. -/
theorem isHyperidealAngles_iff {α : Fin 6 → ℝ} :
    IsHyperidealAngles α ↔ |α 0| + |α 1| + |α 2| < π ∧ |α 0| + |α 4| + |α 5| < π ∧
      |α 1| + |α 3| + |α 5| < π ∧ |α 2| + |α 3| + |α 4| < π := by
  constructor
  · intro h
    have h1 := h 0 1 2 (by decide) (by decide) (by decide)
    have h2 := h 0 1 3 (by decide) (by decide) (by decide)
    have h3 := h 0 2 3 (by decide) (by decide) (by decide)
    have h4 := h 1 2 3 (by decide) (by decide) (by decide)
    simp [edgeIndex] at h1 h2 h3 h4
    refine ⟨h1, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩ i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [edgeIndex] <;> linarith

/-- A permutation of the faces with two given values. -/
theorem exists_perm_apply_two_three {p q : Fin 4} (h : p ≠ q) :
    ∃ e : Equiv.Perm (Fin 4), e 2 = p ∧ e 3 = q := by
  refine ⟨Equiv.swap (Equiv.swap 2 p 3) q * Equiv.swap 2 p, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ h]
    intro hp
    exact absurd (((Equiv.swap 2 p).injective ((Equiv.swap_apply_left 2 p).trans hp))) (by decide)
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- A permutation of the faces with three given values. -/
theorem exists_perm_apply_zero_one_two {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  obtain ⟨l, h1, h2, h3⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
    clear hij hik hjk
    revert i j k
    decide
  have hinj : Function.Injective ![i, j, k, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl, rfl, rfl⟩

/-- Cofactors of a symmetric matrix with unit diagonal. -/
theorem adjugate_fin_four_unit {M : Matrix (Fin 4) (Fin 4) ℝ} (hs : M.IsSymm)
    (hd : ∀ i, M i i = 1) :
    M.adjugate 3 3 =
        1 - M 0 1 ^ 2 - M 0 2 ^ 2 - M 1 2 ^ 2 + 2 * M 0 1 * M 0 2 * M 1 2 ∧
      M.adjugate 2 3 = (M 0 1 * M 0 2 - M 1 2) * (M 0 1 * M 0 3 - M 1 3) +
        (1 - M 0 1 ^ 2) * (M 0 2 * M 0 3 - M 2 3) ∧
      M.adjugate 2 3 ^ 2 - M.adjugate 2 2 * M.adjugate 3 3 = -M.det * (1 - M 0 1 ^ 2) ∧
      M.adjugate 3 3 * M.adjugate 0 1 - M.adjugate 0 3 * M.adjugate 1 3 =
        M.det * (M 0 2 * M 1 2 - M 0 1) := by
  have h10 : M 1 0 = M 0 1 := hs.apply 0 1
  have h20 : M 2 0 = M 0 2 := hs.apply 0 2
  have h30 : M 3 0 = M 0 3 := hs.apply 0 3
  have h21 : M 2 1 = M 1 2 := hs.apply 1 2
  have h31 : M 3 1 = M 1 3 := hs.apply 1 3
  have h32 : M 3 2 = M 2 3 := hs.apply 2 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [adjugate_fin_succ_eq_det_submatrix, det_succ_row_zero, Fin.sum_univ_succ,
      Fin.succAbove, h10, h20, h30, h21, h31, h32, hd]
    ring

/-- The cofactors of the Gram matrix after a relabelling of the faces. -/
theorem adjugate_gramMatrix_perm (α : Fin 6 → ℝ) (e : Equiv.Perm (Fin 4)) :
    let c := fun i j => cos (α (edgeIndex (e i) (e j)))
    let C := fun i j => (gramMatrix α).adjugate (e i) (e j)
    C 3 3 = 1 - c 0 1 ^ 2 - c 0 2 ^ 2 - c 1 2 ^ 2 - 2 * c 0 1 * c 0 2 * c 1 2 ∧
      C 2 3 = (c 0 1 * c 0 2 + c 1 2) * (c 0 1 * c 0 3 + c 1 3) +
        (1 - c 0 1 ^ 2) * (c 0 2 * c 0 3 + c 2 3) ∧
      C 2 3 ^ 2 - C 2 2 * C 3 3 = -(gramMatrix α).det * (1 - c 0 1 ^ 2) ∧
      C 3 3 * C 0 1 - C 0 3 * C 1 3 = (gramMatrix α).det * (c 0 1 + c 0 2 * c 1 2) := by
  intro c C
  have hM : ∀ i j, i ≠ j → (gramMatrix α).submatrix e e i j = -c i j := fun i j h => by
    simp [gramMatrix, c, h]
  have hC : ∀ i j, ((gramMatrix α).submatrix e e).adjugate i j = C i j := fun i j => by
    rw [adjugate_submatrix_equiv_self]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := adjugate_fin_four_unit ((gramMatrix_isSymm α).submatrix e)
    (fun i => by simp [gramMatrix])
  rw [det_submatrix_equiv_self] at h3 h4
  simp only [hC, hM 0 1 (by decide), hM 0 2 (by decide), hM 0 3 (by decide), hM 1 2 (by decide),
    hM 1 3 (by decide), hM 2 3 (by decide)] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

/-- **The identity of an edge**: the cofactors at the ends of an edge and the determinant. -/
theorem adjugate_sq_sub_mul (α : Fin 6 → ℝ) (e : Equiv.Perm (Fin 4)) :
    (gramMatrix α).adjugate (e 2) (e 3) ^ 2 -
        (gramMatrix α).adjugate (e 2) (e 2) * (gramMatrix α).adjugate (e 3) (e 3) =
      -(gramMatrix α).det * sin (α (edgeIndex (e 0) (e 1))) ^ 2 := by
  rw [Real.sin_sq]
  exact (adjugate_gramMatrix_perm α e).2.2.1

/-- If `|x| + |y| + |z| < π` then `|sin x sin y| < cos x cos y + cos z`. -/
theorem abs_sin_mul_sin_lt {x y z : ℝ} (h : |x| + |y| + |z| < π) :
    |sin x * sin y| < cos x * cos y + cos z := by
  have h0 := abs_nonneg x; have h1 := abs_nonneg y; have h2 := abs_nonneg z
  have hlt : cos (π - (|x| + |y|)) < cos |z| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi h2 (by linarith) (by linarith)
  rw [Real.cos_pi_sub, Real.cos_add, Real.cos_abs, Real.cos_abs, Real.cos_abs] at hlt
  rw [abs_mul, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  linarith

/-- The same without the sines. -/
theorem cos_mul_cos_add_cos_pos {x y z : ℝ} (h : |x| + |y| + |z| < π) :
    0 < cos x * cos y + cos z :=
  (abs_nonneg _).trans_lt (abs_sin_mul_sin_lt h)

namespace IsHyperidealAngles

variable {α : Fin 6 → ℝ} (h : IsHyperidealAngles α)
include h

/-- Every angle is less than `π` in absolute value. -/
theorem abs_lt_pi (k : Fin 6) : |α k| < π := by
  obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 h
  have := fun i => abs_nonneg (α i)
  fin_cases k <;> simp <;> linarith [this 0, this 1, this 2, this 3, this 4, this 5]

/-- The diagonal cofactors are negative. -/
theorem adjugate_self_neg (t : Fin 4) : (gramMatrix α).adjugate t t < 0 := by
  obtain ⟨s, hs⟩ := exists_ne t
  obtain ⟨e, -, he⟩ := exists_perm_apply_two_three hs
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have hsum := h (e 0) (e 1) (e 2) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide))
  have hlt := pow_lt_pow_left₀ (abs_sin_mul_sin_lt hsum) (abs_nonneg _) two_ne_zero
  rw [sq_abs, mul_pow, Real.sin_sq, Real.sin_sq] at hlt
  have := (adjugate_gramMatrix_perm α e).1
  dsimp only at this
  rw [he] at this
  linarith

/-- The cofactors off the diagonal are positive. -/
theorem adjugate_pos {p q : Fin 4} (hpq : p ≠ q) : 0 < (gramMatrix α).adjugate p q := by
  obtain ⟨e, he2, he3⟩ := exists_perm_apply_two_three hpq
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have := (adjugate_gramMatrix_perm α e).2.1
  dsimp only at this
  rw [he2, he3] at this
  rw [this]
  have h1 := cos_mul_cos_add_cos_pos (h (e 0) (e 1) (e 2) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)))
  have h2 := cos_mul_cos_add_cos_pos (h (e 0) (e 1) (e 3) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)))
  have h3 := cos_mul_cos_add_cos_pos (h (e 0) (e 2) (e 3) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)))
  rw [he2] at h1
  rw [he3] at h2
  rw [he2, he3] at h3
  have hc := Real.cos_sq_le_one (α (edgeIndex (e 0) (e 1)))
  exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (mul_nonneg (by linarith) h3.le)

/-- The determinant is negative. -/
theorem det_gramMatrix_neg : (gramMatrix α).det < 0 := by
  by_cases hsin : ∃ e : Equiv.Perm (Fin 4), sin (α (edgeIndex (e 0) (e 1))) ≠ 0
  · obtain ⟨e, he⟩ := hsin
    have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
    obtain ⟨h33, h23, hid, -⟩ := adjugate_gramMatrix_perm α e
    obtain ⟨h22, -, -, -⟩ := adjugate_gramMatrix_perm α ((Equiv.swap 2 3).trans e)
    dsimp only at h33 h23 hid h22
    simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 2 by decide)
      (show (0 : Fin 4) ≠ 3 by decide), Equiv.swap_apply_of_ne_of_ne
      (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide),
      Equiv.swap_apply_left, Equiv.swap_apply_right] at h22
    have h1 := cos_mul_cos_add_cos_pos (h (e 0) (e 1) (e 2) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)))
    have h2 := cos_mul_cos_add_cos_pos (h (e 0) (e 1) (e 3) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)))
    have h3 := cos_mul_cos_add_cos_pos (h (e 0) (e 2) (e 3) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)))
    have hs2 : 0 < sin (α (edgeIndex (e 0) (e 1))) ^ 2 := by positivity
    rw [Real.sin_sq] at hs2
    set a := cos (α (edgeIndex (e 0) (e 1)))
    set b := cos (α (edgeIndex (e 0) (e 2)))
    set f := cos (α (edgeIndex (e 0) (e 3)))
    set P := a * b + cos (α (edgeIndex (e 1) (e 2))) with hP
    set Q := a * f + cos (α (edgeIndex (e 1) (e 3))) with hQ
    have hb : 0 ≤ 1 - b ^ 2 := by linarith [Real.cos_sq_le_one (α (edgeIndex (e 0) (e 2)))]
    have hf : 0 ≤ 1 - f ^ 2 := by linarith [Real.cos_sq_le_one (α (edgeIndex (e 0) (e 3)))]
    have e3 : -(gramMatrix α).adjugate (e 3) (e 3) ≤ P ^ 2 := by
      rw [h33, hP]; nlinarith [mul_nonneg hs2.le hb]
    have e2 : -(gramMatrix α).adjugate (e 2) (e 2) ≤ Q ^ 2 := by
      rw [h22, hQ]; nlinarith [mul_nonneg hs2.le hf]
    have hprod : (gramMatrix α).adjugate (e 2) (e 2) * (gramMatrix α).adjugate (e 3) (e 3) ≤
        (P * Q) ^ 2 := by
      calc _ = -(gramMatrix α).adjugate (e 2) (e 2) * -(gramMatrix α).adjugate (e 3) (e 3) := by
            ring
        _ ≤ Q ^ 2 * P ^ 2 :=
            mul_le_mul e2 e3 (by linarith [h.adjugate_self_neg (e 3)]) (sq_nonneg _)
        _ = _ := by ring
    have hlt : P * Q < (gramMatrix α).adjugate (e 2) (e 3) := by
      rw [h23]; linarith [mul_pos hs2 h3]
    have hpos : 0 < (gramMatrix α).adjugate (e 2) (e 3) ^ 2 - (P * Q) ^ 2 := by
      have := mul_pos h1 h2
      nlinarith
    by_contra hd
    have := mul_nonneg (not_lt.1 hd) hs2.le
    linarith
  · push Not at hsin
    have hcos : ∀ i j, i ≠ j → cos (α (edgeIndex i j)) = 1 := fun i j hij => by
      obtain ⟨k, hk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
        clear hsin hij h
        revert i j
        decide
      obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hij hk.1 hk.2
      have h0 := h.abs_lt_pi (edgeIndex (e 0) (e 1))
      rw [abs_lt] at h0
      rw [(Real.sin_eq_zero_iff_of_lt_of_lt h0.1 h0.2).1 (hsin e), Real.cos_zero]
    have hG : gramMatrix α = !![1, -1, -1, -1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1] := by
      ext i j
      rw [gramMatrix, of_apply]
      rcases eq_or_ne i j with rfl | hij
      · fin_cases i <;> simp
      · rw [if_neg hij, hcos i j hij]
        fin_cases i <;> fin_cases j <;> simp_all
    rw [hG]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num

/-- The normalised cofactor at the ends of an edge is at least one. -/
theorem mul_self_le_adjugate_sq {p q : Fin 4} (hpq : p ≠ q) :
    (gramMatrix α).adjugate p p * (gramMatrix α).adjugate q q ≤
      (gramMatrix α).adjugate p q ^ 2 := by
  obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hpq
  have := adjugate_sq_sub_mul α e
  have h0 := mul_nonneg (neg_nonneg.2 h.det_gramMatrix_neg.le)
    (sq_nonneg (sin (α (edgeIndex (e 0) (e 1)))))
  linarith

end IsHyperidealAngles

/-- Conversely, angles in `[0, π]` whose cofactors have these signs are hyperideal. -/
theorem isHyperidealAngles_of_adjugate {α : Fin 6 → ℝ} (hα : ∀ k, α k ∈ Set.Icc 0 π)
    (hdet : (gramMatrix α).det < 0) (hdiag : ∀ t, (gramMatrix α).adjugate t t < 0)
    (hoff : ∀ p q, p ≠ q → 0 < (gramMatrix α).adjugate p q) : IsHyperidealAngles α := by
  have key : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      0 < cos (α (edgeIndex i j)) + cos (α (edgeIndex i k)) * cos (α (edgeIndex j k)) := by
    intro i j k hij hik hjk
    obtain ⟨e, rfl, rfl, rfl⟩ := exists_perm_apply_zero_one_two hij hik hjk
    have h4 := (adjugate_gramMatrix_perm α e).2.2.2
    dsimp only at h4
    have h1 := mul_pos (hoff (e 0) (e 3) (e.injective.ne (by decide)))
      (hoff (e 1) (e 3) (e.injective.ne (by decide)))
    have h2 := mul_neg_of_neg_of_pos (hdiag (e 3))
      (hoff (e 0) (e 1) (e.injective.ne (by decide)))
    exact pos_of_mul_neg_right (a := (gramMatrix α).det) (by linarith) hdet.le
  intro i j k hij hik hjk
  have ka := key i j k hij hik hjk
  have kb := key i k j hik hij hjk.symm
  have kc := key j k i hjk hij.symm hik.symm
  rw [edgeIndex_comm k j] at kb
  rw [edgeIndex_comm j i, edgeIndex_comm k i] at kc
  have hG : 1 - cos (α (edgeIndex i j)) ^ 2 - cos (α (edgeIndex i k)) ^ 2 -
      cos (α (edgeIndex j k)) ^ 2 -
        2 * cos (α (edgeIndex i j)) * cos (α (edgeIndex i k)) * cos (α (edgeIndex j k)) < 0 := by
    obtain ⟨e, rfl, rfl, rfl⟩ := exists_perm_apply_zero_one_two hij hik hjk
    have := (adjugate_gramMatrix_perm α e).1
    dsimp only at this
    linarith [hdiag (e 3)]
  -- one vertex
  have aux : ∀ a b c : ℝ, a ∈ Set.Icc 0 π → b ∈ Set.Icc 0 π → c ∈ Set.Icc 0 π →
      1 - cos a ^ 2 - cos b ^ 2 - cos c ^ 2 - 2 * cos a * cos b * cos c < 0 →
      0 < cos a + cos b * cos c → a < π - (b + c) ∨ a < b + c - π := by
    intro a b c ha hb hc h1 h2
    have hs : sin b * sin c < cos a + cos b * cos c := by
      refine lt_of_pow_lt_pow_left₀ 2 h2.le ?_
      rw [mul_pow, Real.sin_sq, Real.sin_sq]
      linarith
    have hlt : cos (π - (b + c)) < cos a := by rw [Real.cos_pi_sub, Real.cos_add]; linarith
    rcases le_or_gt (b + c) π with hbc | hbc
    · left
      by_contra hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π - (b + c) by linarith) ha.2
        (not_lt.1 hle)
      linarith
    · right
      rw [← Real.cos_neg (π - _), neg_sub] at hlt
      by_contra hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ b + c - π by linarith) ha.2
        (not_lt.1 hle)
      linarith
  have ha := hα (edgeIndex i j); have hb := hα (edgeIndex i k); have hc := hα (edgeIndex j k)
  rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
  rcases aux _ _ _ ha hb hc (by linarith) ka with h | h
  · linarith
  · rcases aux _ _ _ hb ha hc (by linarith) (by linarith) with h' | h'
    · linarith
    · linarith [hc.2]

end UpperHalfSpace.TruncatedTetrahedron
