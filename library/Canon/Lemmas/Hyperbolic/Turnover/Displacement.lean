/-
A small product of two axes gives a point that both rotations move little.
-/
import Canon.Lemmas.Hyperbolic.Turnover.Relation

/-!
# Short common displacement

For a rotation or parabolic `c • 1 + A` with `c` real and `⟨A, A⟩ = 1 - c² ≥ 0`, the square of
the hyperbolic sine of half the displacement is `sin² φ sinh² r` at distance `r` from the axis.
Two such isometries have a point where both of these numbers are at most `‖⟨A, B⟩‖ / 2`, up to
an arbitrarily small error.  So if no point is moved little by both, their product is large.

## Main results

* `Hyperbolic.Turnover.exists_point_sinh_le`: such a point.
-/

open Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

namespace Turnover

open UpperHalfSpace

/-- The base point moves by half the excess of the sum of the squared entries over `2`. -/
theorem sinh_half_dist_basePoint_sq (g : SL(2, ℂ)) :
    Real.sinh (dist basePoint (g • basePoint) / 2) ^ 2 =
      (normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1) - 2) / 4 := by
  have h := normSq_entries_eq g
  rw [show dist basePoint (g • basePoint) = 2 * (dist basePoint (g • basePoint) / 2) by ring,
    Real.cosh_two_mul, Real.cosh_sq'] at h
  linarith

/-- The displacement at the translate of the base point from the conjugate matrix. -/
theorem sinh_half_dist_conj_sq (M h : SL(2, ℂ)) :
    Real.sinh (dist (h • basePoint) (M • h • basePoint) / 2) ^ 2 =
      (normSq ((h⁻¹ * M * h) 0 0) + normSq ((h⁻¹ * M * h) 0 1) + normSq ((h⁻¹ * M * h) 1 0) +
        normSq ((h⁻¹ * M * h) 1 1) - 2) / 4 := by
  rw [← sinh_half_dist_basePoint_sq, mul_smul, mul_smul,
    ← dist_smul h basePoint (h⁻¹ • M • h • basePoint), smul_inv_smul]

/-- The diagonal matrix with entries `√τ` and `1/√τ`. -/
def scaleMatrix {τ : ℝ} (hτ : 0 < τ) : SL(2, ℂ) :=
  ⟨!![((√τ : ℝ) : ℂ), 0; 0, ((√τ : ℝ) : ℂ)⁻¹], by
    rw [det_fin_two_of, mul_zero, sub_zero,
      mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 hτ).ne')]⟩

/-- Conjugation by the diagonal matrix scales the off-diagonal entries. -/
theorem scaleMatrix_conj {τ : ℝ} (hτ : 0 < τ) (N : SL(2, ℂ)) :
    let K := (scaleMatrix hτ)⁻¹ * N * scaleMatrix hτ
    K 0 0 = N 0 0 ∧ K 1 1 = N 1 1 ∧ K 0 1 = N 0 1 / τ ∧ K 1 0 = τ * N 1 0 := by
  intro K
  have hne : ((√τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  have hsq : ((√τ : ℝ) : ℂ) ^ 2 = (τ : ℂ) := by exact_mod_cast Real.sq_sqrt hτ.le
  have hK : (K : Matrix (Fin 2) (Fin 2) ℂ) = !![((√τ : ℝ) : ℂ)⁻¹, 0; 0, ((√τ : ℝ) : ℂ)] *
      (N : Matrix (Fin 2) (Fin 2) ℂ) * !![((√τ : ℝ) : ℂ), 0; 0, ((√τ : ℝ) : ℂ)⁻¹] := by
    simp only [K]
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      scaleMatrix, adjugate_fin_two_of, neg_zero]
  rw [hK]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [← hsq] <;> field_simp

variable {A B : Matrix (Fin 2) (Fin 2) ℂ} {MA MB : SL(2, ℂ)} {ca cb : ℝ}

/-- The displacement along the vertical axis of a matrix with vanishing diagonal traceless part. -/
theorem sinh_sq_antidiag (hAA : (ca : ℂ) ^ 2 - A 0 1 * A 1 0 = 1) (hA0 : A 0 0 = 0)
    (hA1 : A 1 1 = 0) (hca : ca ^ 2 ≤ 1) (hM : (MA : Matrix (Fin 2) (Fin 2) ℂ) = (ca : ℂ) • 1 + A)
    {τ : ℝ} (hτ : 0 < τ) :
    Real.sinh (dist (scaleMatrix hτ • basePoint) (MA • scaleMatrix hτ • basePoint) / 2) ^ 2 =
      (‖A 0 1‖ / τ - ‖A 1 0‖ * τ) ^ 2 / 4 := by
  obtain ⟨k00, k11, k01, k10⟩ := scaleMatrix_conj hτ MA
  rw [sinh_half_dist_conj_sq, k00, k11, k01, k10]
  have hp : ‖A 0 1‖ * ‖A 1 0‖ = 1 - ca ^ 2 := by
    rw [← norm_mul, show A 0 1 * A 1 0 = ((ca ^ 2 - 1 : ℝ) : ℂ) by
      push_cast; linear_combination -hAA, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  simp [hM, hA0, hA1, Complex.normSq_eq_norm_sq, abs_of_pos hτ, mul_pow]
  field_simp
  linear_combination 2 * τ ^ 2 * hp

/-- The displacement along the vertical axis of an upper triangular matrix. -/
theorem sinh_sq_triangular (hAA : (ca : ℂ) ^ 2 + dot A A = 1) (hA : A.trace = 0)
    (hA10 : A 1 0 = 0) (hca : ca ^ 2 ≤ 1)
    (hM : (MA : Matrix (Fin 2) (Fin 2) ℂ) = (ca : ℂ) • 1 + A) {τ : ℝ} (hτ : 0 < τ) :
    Real.sinh (dist (scaleMatrix hτ • basePoint) (MA • scaleMatrix hτ • basePoint) / 2) ^ 2 =
      ‖A 0 1‖ ^ 2 / τ ^ 2 / 4 := by
  obtain ⟨k00, k11, k01, k10⟩ := scaleMatrix_conj hτ MA
  rw [sinh_half_dist_conj_sq, k00, k11, k01, k10]
  have hsq : A 0 0 ^ 2 = ((ca ^ 2 - 1 : ℝ) : ℂ) := by
    rw [dot_eq hA hA, hA10] at hAA
    push_cast
    linear_combination -hAA
  have hre : (A 0 0).re = 0 ∧ (A 0 0).im ^ 2 = 1 - ca ^ 2 := by
    have h1 := congrArg Complex.re hsq
    have h2 := congrArg Complex.im hsq
    simp [sq] at h1 h2
    have h4 : (A 0 0).re * (A 0 0).im = 0 := by linarith
    have hr : (A 0 0).re = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · rw [h] at h1
        nlinarith
    rw [hr] at h1
    exact ⟨hr, by linarith⟩
  simp [hM, hA10, apply_one_one hA, Complex.normSq_apply, hre.1]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
  linear_combination 2 * τ ^ 2 * hre.2

/-- The elementary inequality behind the choice of the point. -/
theorem exists_scale {w₁ w₂ v₁ v₂ : ℂ} (h₁ : w₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : w₂ ≠ 0 ∨ v₂ ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ (‖w₁‖ / τ - ‖w₂‖ * τ) ^ 2 ≤ ‖w₁ * v₂ + w₂ * v₁‖ ∧
      (‖v₁‖ / τ - ‖v₂‖ * τ) ^ 2 ≤ ‖w₁ * v₂ + w₂ * v₁‖ := by
  set N := ‖w₁‖ + ‖v₁‖
  set D := ‖w₂‖ + ‖v₂‖
  have hN : 0 < N := by
    rcases h₁ with h | h <;> [skip; skip] <;>
      have := norm_pos_iff.2 h <;> positivity
  have hD : 0 < D := by
    rcases h₂ with h | h <;> [skip; skip] <;>
      have := norm_pos_iff.2 h <;> positivity
  refine ⟨√(N / D), Real.sqrt_pos.2 (div_pos hN hD), ?_⟩
  set τ := √(N / D)
  have hτ : 0 < τ := Real.sqrt_pos.2 (div_pos hN hD)
  have hτ2 : τ ^ 2 = N / D := Real.sq_sqrt (div_pos hN hD).le
  have e1 : (‖w₁‖ / τ - ‖w₂‖ * τ) ^ 2 = (‖w₁‖ * ‖v₂‖ - ‖w₂‖ * ‖v₁‖) ^ 2 / (N * D) := by
    rw [show ‖w₁‖ / τ - ‖w₂‖ * τ = (‖w₁‖ - ‖w₂‖ * τ ^ 2) / τ by field_simp, div_pow, hτ2]
    field_simp
    simp only [N, D]
    ring
  have e2 : (‖v₁‖ / τ - ‖v₂‖ * τ) ^ 2 = (‖w₁‖ * ‖v₂‖ - ‖w₂‖ * ‖v₁‖) ^ 2 / (N * D) := by
    rw [show ‖v₁‖ / τ - ‖v₂‖ * τ = (‖v₁‖ - ‖v₂‖ * τ ^ 2) / τ by field_simp, div_pow, hτ2]
    field_simp
    simp only [N, D]
    ring
  have hab : |‖w₁‖ * ‖v₂‖ - ‖w₂‖ * ‖v₁‖| ≤ ‖w₁ * v₂ + w₂ * v₁‖ := by
    have h := abs_norm_sub_norm_le (w₁ * v₂) (-(w₂ * v₁))
    rwa [norm_neg, sub_neg_eq_add, norm_mul, norm_mul] at h
  have hle : |‖w₁‖ * ‖v₂‖ - ‖w₂‖ * ‖v₁‖| ≤ N * D := by
    rw [abs_le]
    constructor <;>
      nlinarith [norm_nonneg w₁, norm_nonneg w₂, norm_nonneg v₁, norm_nonneg v₂,
        mul_nonneg (norm_nonneg w₁) (norm_nonneg w₂), mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂),
        mul_nonneg (norm_nonneg w₁) (norm_nonneg v₂), mul_nonneg (norm_nonneg v₁) (norm_nonneg w₂)]
  have key : (‖w₁‖ * ‖v₂‖ - ‖w₂‖ * ‖v₁‖) ^ 2 / (N * D) ≤ ‖w₁ * v₂ + w₂ * v₁‖ := by
    rw [div_le_iff₀ (mul_pos hN hD), ← sq_abs, sq]
    exact mul_le_mul hab hle (abs_nonneg _) (norm_nonneg _)
  exact ⟨e1.le.trans key, e2.le.trans key⟩

/-- A degenerate pair has a common eigenvector. -/
theorem exists_common_triangular (hA : A.trace = 0) (hB : B.trace = 0)
    (h : dot A B ^ 2 = dot A A * dot B B) :
    ∃ g : SL(2, ℂ), ((g⁻¹ : SL(2, ℂ)) * A * g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      ((g⁻¹ : SL(2, ℂ)) * B * g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [dot_eq hA hB, dot_eq hA hA, dot_eq hB hB] at h
  have a11 := apply_one_one hA
  have b11 := apply_one_one hB
  set a := A 0 0; set b := A 0 1; set c := A 1 0
  set p := B 0 0; set q := B 0 1; set r := B 1 0
  -- the two quadratic forms in the eigenvector share a root
  obtain ⟨u, v, huv, hu, hv⟩ : ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
      c * u ^ 2 - 2 * a * u * v - b * v ^ 2 = 0 ∧ r * u ^ 2 - 2 * p * u * v - q * v ^ 2 = 0 := by
    by_cases hs : b * r - c * q = 0 ∧ a * q - b * p = 0 ∧ c * p - a * r = 0
    · -- proportional forms: any root of one of them
      obtain ⟨hs1, hs2, hs3⟩ := hs
      by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
      · by_cases hr : r = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0.2.2], by simp [hr]⟩
        · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (p ^ 2 + q * r) two_pos
          exact ⟨p + s, r, Or.inr hr, by simp [h0.1, h0.2.1, h0.2.2],
            by linear_combination r * hs⟩
      · by_cases hc : c = 0
        · refine ⟨1, 0, Or.inl one_ne_zero, by simp [hc], ?_⟩
          rw [hc] at hs1 hs3
          by_cases hr : r = 0
          · simp [hr]
          · refine absurd ⟨?_, ?_, hc⟩ h0
            · simpa [hr] using hs3
            · simpa [hr] using hs1
        · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + b * c) two_pos
          refine ⟨a + s, c, Or.inr hc, by linear_combination c * hs, ?_⟩
          refine (mul_eq_zero.1 ?_).resolve_left hc
          linear_combination r * c * hs + c ^ 2 * hs1 - 2 * c * (a + s) * hs3
    · by_cases h2 : a * q - b * p = 0
      · have h1 : b * r - c * q = 0 := by
          refine pow_eq_zero_iff two_ne_zero |>.1 ?_
          linear_combination 4 * h - 4 * (c * p - a * r) * h2
        have h3 : c * p - a * r ≠ 0 := fun h3 => hs ⟨h1, h2, h3⟩
        have hb : b = 0 := (mul_eq_zero.1
          (show b * (c * p - a * r) = 0 by linear_combination -c * h2 - a * h1)).resolve_right h3
        have hq : q = 0 := (mul_eq_zero.1
          (show q * (c * p - a * r) = 0 by linear_combination -r * h2 - p * h1)).resolve_right h3
        exact ⟨0, 1, Or.inr one_ne_zero, by simp [hb], by simp [hq]⟩
      · exact ⟨2 * (a * q - b * p), -(b * r - c * q), Or.inl (by simpa using h2),
          by linear_combination (-4 * b) * h, by linear_combination (-4 * q) * h⟩
  obtain ⟨x, y, hdet⟩ : ∃ x y : ℂ, u * y - x * v = 1 := by
    rcases huv with h' | h'
    · exact ⟨0, u⁻¹, by simp [h']⟩
    · exact ⟨-v⁻¹, 0, by simp [h']⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) = !![u, x; v, y] :=
    ⟨⟨!![u, x; v, y], by rw [det_fin_two_of]; exact hdet⟩, rfl⟩
  refine ⟨g, ?_, ?_⟩ <;> rw [SpecialLinearGroup.coe_inv, hg, adjugate_fin_two_of] <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, show A 1 1 = -a from a11,
      show B 1 1 = -p from b11, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
  · linear_combination hu
  · linear_combination hv

/-- A nondegenerate pair can be moved to have both diagonals zero. -/
theorem exists_common_antidiag (hA : A.trace = 0) (hB : B.trace = 0)
    (h : dot A B ^ 2 ≠ dot A A * dot B B) :
    ∃ g : SL(2, ℂ), ∃ A' B' : Matrix (Fin 2) (Fin 2) ℂ,
      A' 0 0 = 0 ∧ A' 1 1 = 0 ∧ B' 0 0 = 0 ∧ B' 1 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) * A' = A * g ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) * B' = B * g ∧
      dot A' B' = dot A B ∧ dot A' A' = dot A A ∧ dot B' B' = dot B B ∧
      (A' 0 1 ≠ 0 ∨ B' 0 1 ≠ 0) ∧ (A' 1 0 ≠ 0 ∨ B' 1 0 ≠ 0) := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, dot A A * y ^ 2 - 2 * dot A B * y + dot B B = 0 := by
    by_cases h0 : dot A A = 0
    · have hd : dot A B ≠ 0 := fun e => h (by rw [e, h0]; ring)
      exact ⟨dot B B / (2 * dot A B), by rw [h0]; field_simp; ring⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (dot A B ^ 2 - dot A A * dot B B) two_pos
      exact ⟨(dot A B + s) / dot A A, by field_simp; linear_combination hs⟩
  set A' : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -dot A A, 0] with hA'
  set B' : Matrix (Fin 2) (Fin 2) ℂ := !![0, y; dot A A * y - 2 * dot A B, 0] with hB'
  have tA : A'.trace = 0 := by simp [hA', trace_fin_two]
  have tB : B'.trace = 0 := by simp [hB', trace_fin_two]
  have dAB : dot A' B' = dot A B := by rw [dot_eq tA tB]; simp [hA', hB']; ring
  have dAA : dot A' A' = dot A A := by rw [dot_eq tA tA]; simp [hA']
  have dBB : dot B' B' = dot B B := by
    rw [dot_eq tB tB]; simp [hB']; linear_combination -hy
  obtain ⟨g, hgA, hgB⟩ := exists_conj_pair tA tB hA hB dAA.symm dBB.symm dAB.symm
    (by rw [dAA, dBB, dAB]; exact h)
  refine ⟨g, A', B', by simp [hA'], by simp [hA'], by simp [hB'], by simp [hB'], hgA, hgB,
    dAB, dAA, dBB, Or.inl (by simp [hA']), ?_⟩
  by_contra hc
  simp [hA', hB'] at hc
  exact h (by rw [show dot A B = 0 by simpa [hc.1] using hc.2, hc.1]; ring)

/-- **A point moved little by both.** -/
theorem exists_point_sinh_le (hA : A.trace = 0) (hB : B.trace = 0)
    (hAA : (ca : ℂ) ^ 2 + dot A A = 1) (hBB : (cb : ℂ) ^ 2 + dot B B = 1)
    (hca : ca ^ 2 ≤ 1) (hcb : cb ^ 2 ≤ 1)
    (hMA : (MA : Matrix (Fin 2) (Fin 2) ℂ) = (ca : ℂ) • 1 + A)
    (hMB : (MB : Matrix (Fin 2) (Fin 2) ℂ) = (cb : ℂ) • 1 + B) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : UpperHalfSpace, Real.sinh (dist p (MA • p) / 2) ^ 2 ≤ ‖dot A B‖ / 2 + ε ∧
      Real.sinh (dist p (MB • p) / 2) ^ 2 ≤ ‖dot A B‖ / 2 + ε := by
  have move : ∀ (g M : SL(2, ℂ)) (q : UpperHalfSpace),
      dist (g • q) (M • g • q) = dist q ((g⁻¹ * M * g) • q) := fun g M q => by
    rw [mul_smul, mul_smul, ← dist_smul g q (g⁻¹ • M • g • q), smul_inv_smul]
  have hmat : ∀ {g M : SL(2, ℂ)} {X : Matrix (Fin 2) (Fin 2) ℂ} {k : ℂ},
      (M : Matrix (Fin 2) (Fin 2) ℂ) = k • 1 + X →
      ((g⁻¹ * M * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        k • 1 + (g⁻¹ : SL(2, ℂ)) * X * (g : Matrix (Fin 2) (Fin 2) ℂ) := fun {g M X k} e => by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, e, mul_add, add_mul,
      mul_smul_comm, mul_one, smul_mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one]
  have hinv : ∀ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) * (g⁻¹ : SL(2, ℂ)) = 1 ∧
      ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * g = 1 := fun g => by
    constructor <;> rw [← SpecialLinearGroup.coe_mul] <;> simp
  by_cases h : dot A B ^ 2 = dot A A * dot B B
  · obtain ⟨g, hga, hgb⟩ := exists_common_triangular hA hB h
    have conj0 : ∀ {X : Matrix (Fin 2) (Fin 2) ℂ}, X.trace = 0 →
        ((g⁻¹ : SL(2, ℂ)) * X * g : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := fun hX => by
      rw [trace_mul_comm, ← mul_assoc, (hinv g).1, one_mul, hX]
    have dot0 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        dot ((g⁻¹ : SL(2, ℂ)) * X * g) ((g⁻¹ : SL(2, ℂ)) * X * g) = dot X X := fun X => by
      refine dot_conj (P := ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
        (by rw [SpecialLinearGroup.det_coe]; exact isUnit_one) ?_ ?_ <;>
      rw [mul_assoc _ (g : Matrix (Fin 2) (Fin 2) ℂ), (hinv g).1, mul_one]
    set X := ((g⁻¹ : SL(2, ℂ)) * A * g : Matrix (Fin 2) (Fin 2) ℂ) with hX
    set Y := ((g⁻¹ : SL(2, ℂ)) * B * g : Matrix (Fin 2) (Fin 2) ℂ) with hY
    set K := ‖X 0 1‖ ^ 2 + ‖Y 0 1‖ ^ 2
    have hK : 0 ≤ K := by positivity
    have hτ : 0 < √(K / ε + 1) := Real.sqrt_pos.2 (by positivity)
    have hbound : ∀ x : ℝ, x ≤ K → x / √(K / ε + 1) ^ 2 / 4 ≤ ‖dot A B‖ / 2 + ε := fun x hx => by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : x / (K / ε + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hε.ne']
        linarith
      linarith [norm_nonneg (dot A B)]
    refine ⟨g • scaleMatrix hτ • basePoint, ?_, ?_⟩
    · rw [move, sinh_sq_triangular (A := X) (by rw [hX, dot0, hAA]) (conj0 hA) hga hca
        (hmat hMA) hτ]
      exact hbound _ (by simp [K])
    · rw [move, sinh_sq_triangular (A := Y) (by rw [hY, dot0, hBB]) (conj0 hB) hgb hcb
        (hmat hMB) hτ]
      exact hbound _ (by simp [K])
  · obtain ⟨g, A', B', a00, a11, b00, b11, gA, gB, dAB, dAA, dBB, n1, n2⟩ :=
      exists_common_antidiag hA hB h
    obtain ⟨τ, hτ, le1, le2⟩ := exists_scale n1 n2
    have back : ∀ {X X' : Matrix (Fin 2) (Fin 2) ℂ},
        (g : Matrix (Fin 2) (Fin 2) ℂ) * X' = X * g →
          ((g⁻¹ : SL(2, ℂ)) * X * g : Matrix (Fin 2) (Fin 2) ℂ) = X' := fun e => by
      rw [mul_assoc, ← e, ← mul_assoc, (hinv g).2, one_mul]
    have tA : A'.trace = 0 := by rw [trace_fin_two, a00, a11, add_zero]
    have tB : B'.trace = 0 := by rw [trace_fin_two, b00, b11, add_zero]
    have hd : ‖A' 0 1 * B' 1 0 + A' 1 0 * B' 0 1‖ = 2 * ‖dot A B‖ := by
      rw [← dAB, dot_eq tA tB, a00, neg_zero, zero_mul, zero_sub, norm_neg, norm_div,
        RCLike.norm_ofNat]
      ring
    refine ⟨g • scaleMatrix hτ • basePoint, ?_, ?_⟩
    · have e : (ca : ℂ) ^ 2 - A' 0 1 * A' 1 0 = 1 := by
        rw [← dAA, dot_eq tA tA, a00] at hAA
        linear_combination hAA
      rw [move, sinh_sq_antidiag e a00 a11 hca ((hmat hMA).trans (by rw [back gA])) hτ]
      linarith
    · have e : (cb : ℂ) ^ 2 - B' 0 1 * B' 1 0 = 1 := by
        rw [← dBB, dot_eq tB tB, b00] at hBB
        linear_combination hBB
      rw [move, sinh_sq_antidiag e b00 b11 hcb ((hmat hMB).trans (by rw [back gB])) hτ]
      linarith

end Turnover

end Hyperbolic
