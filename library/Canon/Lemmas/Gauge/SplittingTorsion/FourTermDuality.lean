/-
The duality of the torsion of a complex of four terms.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.FourTerm
import Canon.Lemmas.Torsion.Laplacian
import Mathlib.Analysis.Matrix.PosDef

/-!
# The torsion of the transposed complex

The transposed complex, with the degrees reversed, has the same torsion: the Laplacians are the
same in the reversed degrees, and in an acyclic complex of four terms the products of their
determinants over the even and over the odd degrees are equal.

* `Gauge.SplittingTorsion.fourTermTorsion_eq_rpow`: the torsion by the determinants of the
  Laplacians.
* `Gauge.SplittingTorsion.fourTermTorsion_transpose`.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

variable {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {d₀ : Matrix β α ℝ} {d₁ : Matrix γ β ℝ} {d₂ : Matrix δ γ ℝ}

/-- The Laplacians of a complex of four terms. -/
def fourTermLaplacian (d₀ : Matrix β α ℝ) (d₁ : Matrix γ β ℝ) (d₂ : Matrix δ γ ℝ) :
    ∀ n, Matrix (FourTerm α β γ δ n) (FourTerm α β γ δ n) ℝ
  | 0 => d₀ᵀ * d₀
  | 1 => d₀ * d₀ᵀ + d₁ᵀ * d₁
  | 2 => d₁ * d₁ᵀ + d₂ᵀ * d₂
  | 3 => d₂ * d₂ᵀ
  | _ + 4 => 1

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem fourTermLaplacian_succ (n : ℕ) :
    fourTermLaplacian d₀ d₁ d₂ (n + 1) =
      (fourTermDifferential d₀ d₁ d₂ n)ᵀ * fourTermDifferential d₀ d₁ d₂ n +
        fourTermDifferential d₀ d₁ d₂ (n + 1) * (fourTermDifferential d₀ d₁ d₂ (n + 1))ᵀ := by
  match n with
  | 0 =>
    change d₀ * d₀ᵀ + d₁ᵀ * d₁ = d₀ᵀᵀ * d₀ᵀ + d₁ᵀ * d₁ᵀᵀ
    rw [transpose_transpose, transpose_transpose]
  | 1 =>
    change d₁ * d₁ᵀ + d₂ᵀ * d₂ = d₁ᵀᵀ * d₁ᵀ + d₂ᵀ * d₂ᵀᵀ
    rw [transpose_transpose, transpose_transpose]
  | 2 =>
    change d₂ * d₂ᵀ = d₂ᵀᵀ * d₂ᵀ + (0 : Matrix δ Empty ℝ) * (0 : Matrix δ Empty ℝ)ᵀ
    rw [transpose_transpose, Matrix.zero_mul, add_zero]
  | m + 3 =>
    ext i
    exact (show Empty from i).elim

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem fourTermLaplacian_zero :
    fourTermLaplacian d₀ d₁ d₂ 0 =
      fourTermDifferential d₀ d₁ d₂ 0 * (fourTermDifferential d₀ d₁ d₂ 0)ᵀ := by
  change d₀ᵀ * d₀ = d₀ᵀ * d₀ᵀᵀ
  rw [transpose_transpose]

/-- The torsion is zero exactly when a Laplacian is singular. -/
theorem acyclic_iff_det_fourTermLaplacian_ne_zero (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0) :
    (Torsion.matrixComplex _ (fourTermDifferential_mul h₁ h₂)).Acyclic ↔
      (d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧ (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧
        (d₂ * d₂ᵀ).det ≠ 0 := by
  rw [Torsion.acyclic_matrixComplex_iff_det_ne_zero _ _ (fourTermLaplacian d₀ d₁ d₂)
    fourTermLaplacian_zero fourTermLaplacian_succ]
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h n => ?_⟩
  match n with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2.1
  | 3 => exact h.2.2.2
  | _ + 4 =>
    change (1 : Matrix Empty Empty ℝ).det ≠ 0
    simp

/-- The torsion by the determinants of the Laplacians. -/
theorem fourTermTorsion_eq_rpow (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (hdet : (d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧
      (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧ (d₂ * d₂ᵀ).det ≠ 0) :
    fourTermTorsion d₀ d₁ d₂ = (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ^ ((1 : ℝ) / 2) *
      (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ^ (-1 : ℝ) * (d₂ * d₂ᵀ).det ^ ((3 : ℝ) / 2) := by
  have hA := (acyclic_iff_det_fourTermLaplacian_ne_zero h₁ h₂).2 hdet
  have hΔ := (Torsion.acyclic_matrixComplex_iff_det_ne_zero _ _ (fourTermLaplacian d₀ d₁ d₂)
    fourTermLaplacian_zero fourTermLaplacian_succ).1 hA
  rw [fourTermTorsion_eq h₁ h₂ hA fun n => Fintype.equivFin (FourTerm α β γ δ n),
    Torsion.inv_abs_acyclicTorsion_matrixComplex _ _ _ 3 (fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      exact Fintype.card_eq_zero_iff.2 ⟨fun x : Empty => x.elim⟩) _ fourTermLaplacian_zero
      fourTermLaplacian_succ hΔ]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num
  rfl

/-- In an acyclic complex of four terms the determinants of the Laplacians of the even degrees
and of the odd degrees have the same product. -/
theorem det_even_eq_det_odd (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (hdet : (d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧
      (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧ (d₂ * d₂ᵀ).det ≠ 0) :
    (d₀ᵀ * d₀).det * (d₁ * d₁ᵀ + d₂ᵀ * d₂).det =
      (d₀ * d₀ᵀ + d₁ᵀ * d₁).det * (d₂ * d₂ᵀ).det := by
  set K : Matrix (β ⊕ δ) (α ⊕ γ) ℝ := fromBlocks d₀ d₁ᵀ 0 d₂ with hK
  have e₁ : Kᵀ * K = fromBlocks (d₀ᵀ * d₀) 0 0 (d₁ * d₁ᵀ + d₂ᵀ * d₂) := by
    rw [hK, fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      h₁, ← transpose_mul]
  have e₂ : K * Kᵀ = fromBlocks (d₀ * d₀ᵀ + d₁ᵀ * d₁) 0 0 (d₂ * d₂ᵀ) := by
    rw [hK, fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      h₂, ← transpose_mul]
  have hd₁ : (Kᵀ * K).det ≠ 0 := by
    rw [e₁, det_fromBlocks_zero₂₁]
    exact mul_ne_zero hdet.1 hdet.2.2.1
  have hd₂ : (K * Kᵀ).det ≠ 0 := by
    rw [e₂, det_fromBlocks_zero₂₁]
    exact mul_ne_zero hdet.2.1 hdet.2.2.2
  have hr₁ := Matrix.rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 hd₁.isUnit)
  have hr₂ := Matrix.rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 hd₂.isUnit)
  rw [rank_transpose_mul_self] at hr₁
  rw [rank_self_mul_transpose, hr₁] at hr₂
  let f : β ⊕ δ ≃ α ⊕ γ := Fintype.equivOfCardEq hr₂.symm
  have h := det_mul_comm (Kᵀ.submatrix f id) (K.submatrix id f)
  have hl : (Kᵀ * K).submatrix f f = Kᵀ.submatrix f id * K.submatrix id f := by
    ext i j; rfl
  rw [← hl, det_submatrix_equiv_self, e₁, det_fromBlocks_zero₂₁] at h
  rw [h, submatrix_mul_equiv, e₂, submatrix_id_id, det_fromBlocks_zero₂₁]

/-- **Duality.**  The transposed complex, with the degrees reversed, has the same torsion. -/
theorem fourTermTorsion_transpose (d₀ : Matrix β α ℝ) (d₁ : Matrix γ β ℝ) (d₂ : Matrix δ γ ℝ) :
    fourTermTorsion d₂ᵀ d₁ᵀ d₀ᵀ = fourTermTorsion d₀ d₁ d₂ := by
  by_cases h : d₁ * d₀ = 0 ∧ d₂ * d₁ = 0
  · obtain ⟨h₁, h₂⟩ := h
    have h₁' : d₁ᵀ * d₂ᵀ = 0 := by rw [← transpose_mul, h₂, transpose_zero]
    have h₂' : d₀ᵀ * d₁ᵀ = 0 := by rw [← transpose_mul, h₁, transpose_zero]
    have key := acyclic_iff_det_fourTermLaplacian_ne_zero h₁' h₂'
    rw [transpose_transpose, transpose_transpose, transpose_transpose,
      add_comm (d₂ᵀ * d₂), add_comm (d₁ᵀ * d₁)] at key
    by_cases hdet : (d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧
        (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧ (d₂ * d₂ᵀ).det ≠ 0
    · have hrev := fourTermTorsion_eq_rpow h₁' h₂' (by
        simp only [transpose_transpose]
        rw [add_comm (d₂ᵀ * d₂), add_comm (d₁ᵀ * d₁)]
        exact ⟨hdet.2.2.2, hdet.2.2.1, hdet.2.1, hdet.1⟩)
      simp only [transpose_transpose] at hrev
      rw [hrev, fourTermTorsion_eq_rpow h₁ h₂ hdet, add_comm (d₂ᵀ * d₂), add_comm (d₁ᵀ * d₁)]
      have hid := det_even_eq_det_odd h₁ h₂ hdet
      have hpos : ∀ {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] (A : Matrix k m ℝ),
          (Aᵀ * A).PosSemidef := fun A => by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
      have hneg : ∀ {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] (A : Matrix m k ℝ),
          (A * Aᵀ).PosSemidef := fun A => by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
      have pa : 0 < (d₀ᵀ * d₀).det := (hpos d₀).det_nonneg.lt_of_ne' hdet.1
      have pb : 0 < (d₀ * d₀ᵀ + d₁ᵀ * d₁).det :=
        ((hneg d₀).add (hpos d₁)).det_nonneg.lt_of_ne' hdet.2.1
      have pc : 0 < (d₁ * d₁ᵀ + d₂ᵀ * d₂).det :=
        ((hneg d₁).add (hpos d₂)).det_nonneg.lt_of_ne' hdet.2.2.1
      have pe : 0 < (d₂ * d₂ᵀ).det := (hneg d₂).det_nonneg.lt_of_ne' hdet.2.2.2
      revert hid pa pb pc pe
      generalize (d₀ᵀ * d₀).det = a
      generalize (d₀ * d₀ᵀ + d₁ᵀ * d₁).det = b
      generalize (d₁ * d₁ᵀ + d₂ᵀ * d₂).det = c
      generalize (d₂ * d₂ᵀ).det = e
      intro hid pa pb pc pe
      have ha : a = b * e / c := by rw [← hid, mul_div_cancel_right₀ _ pc.ne']
      rw [ha, Real.div_rpow (mul_pos pb pe).le pc.le, Real.mul_rpow pb.le pe.le,
        show b ^ ((3 : ℝ) / 2) = b ^ ((1 : ℝ) / 2) * b by
          rw [← Real.rpow_add_one pb.ne']; norm_num,
        show c ^ ((3 : ℝ) / 2) = c ^ ((1 : ℝ) / 2) * c by
          rw [← Real.rpow_add_one pc.ne']; norm_num,
        Real.rpow_neg_one, Real.rpow_neg_one]
      field_simp
    · have hA : ¬(Torsion.matrixComplex _ (fourTermDifferential_mul h₁ h₂)).Acyclic := fun hA =>
        hdet ((acyclic_iff_det_fourTermLaplacian_ne_zero h₁ h₂).1 hA)
      have hA' : ¬(Torsion.matrixComplex _ (fourTermDifferential_mul h₁' h₂')).Acyclic := fun hA =>
        hdet ⟨(key.1 hA).2.2.2, (key.1 hA).2.2.1, (key.1 hA).2.1, (key.1 hA).1⟩
      rw [fourTermTorsion, fourTermTorsion, dif_pos ⟨h₁', h₂'⟩, dif_pos ⟨h₁, h₂⟩, if_neg hA,
        if_neg hA']
  · rw [fourTermTorsion, fourTermTorsion, dif_neg h, dif_neg]
    rintro ⟨a, b⟩
    rw [← transpose_mul, transpose_eq_zero] at a b
    exact h ⟨b, a⟩

end Gauge.SplittingTorsion
