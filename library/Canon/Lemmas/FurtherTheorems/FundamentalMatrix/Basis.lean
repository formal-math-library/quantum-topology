/-
The matrices of fundamental solutions up to another basis of the solutions.
-/
import Canon.Lemmas.FurtherTheorems.FundamentalMatrix.Constants
import Canon.FurtherTheorems.FundamentalMatrix

/-!
# Matrices of fundamental solutions

The matrices of given fundamental solutions at given integer vectors are determined up to invertible
matrices of numbers, on the right.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.isFundamentalMatrixPair_iff_exists_mul`
-/

noncomputable section

open scoped Matrix

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {D : NeumannZagierDatum ι} {r : ℕ} {W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ} {l : κ → ι → ℤ}
  {U U' V V' : Matrix κ κ (LaurentSeries ℂ)}

/-- **The columns are values of solutions** of the q-difference equations. -/
theorem IsFundamentalMatrixPair.exists_mem_solutions (h : IsFundamentalMatrixPair D W W' l U U')
    (j : κ) :
    let q : LaurentSeries ℂ := HahnSeries.single 1 1
    ∃ y ∈ solutions D q, ∃ y' ∈ solutions D q⁻¹, ∀ i, U i j = y (l i) ∧ U' i j = y' (l i) := by
  obtain ⟨⟨⟨-, h₁⟩, -, h₂⟩, -, -, B, B', rfl, rfl⟩ := h
  refine ⟨∑ k, HahnSeries.C (B k j) • W k, h₁.le (sum_mem fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, rfl⟩)), ∑ k, HahnSeries.C (B' k j) • W' k, h₂.le (sum_mem fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)), fun i => ?_⟩
  simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]

/-- **Another basis of the solutions**: the matrices of the same fundamental solutions at the same
places are the multiples of one pair, on the right, by invertible matrices of numbers. -/
theorem isFundamentalMatrixPair_iff_exists_mul (h : IsFundamentalMatrixPair D W W' l U U') :
    IsFundamentalMatrixPair D W W' l V V' ↔ ∃ C C' : Matrix κ κ ℂ, (IsUnit C ∧ IsUnit C') ∧
      V = U * C.map HahnSeries.C ∧ V' = U' * C'.map HahnSeries.C := by
  obtain ⟨h₁, hr, ⟨hU, hU'⟩, B, B', rfl, rfl⟩ := h
  constructor
  · rintro ⟨-, -, ⟨hV, hV'⟩, A, A', rfl, rfl⟩
    obtain ⟨C, hC⟩ := exists_eq_mul hr hU A
    obtain ⟨C', hC'⟩ := exists_eq_mul hr hU' A'
    rw [hC, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hV
    rw [hC', Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hV'
    exact ⟨C, C', ⟨isUnit_of_map ((Matrix.isUnit_iff_isUnit_det _).2 hV.2),
      isUnit_of_map ((Matrix.isUnit_iff_isUnit_det _).2 hV'.2)⟩, hC, hC'⟩
  · rintro ⟨C, C', ⟨hC, hC'⟩, rfl, rfl⟩
    exact ⟨h₁, hr, ⟨hU.mul (hC.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ).mapMatrix),
      hU'.mul (hC'.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ).mapMatrix)⟩, B * C, B' * C',
      by rw [Matrix.map_mul, Matrix.mul_assoc], by rw [Matrix.map_mul, Matrix.mul_assoc]⟩

end FurtherTheorems.NeumannZagierIntegral

end
