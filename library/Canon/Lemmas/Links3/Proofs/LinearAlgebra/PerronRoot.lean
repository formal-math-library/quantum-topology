import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.PerronFrobenius.Basic
import Canon.Lemmas.PerronFrobenius.SubInvariant

/-!
# The Perron–Frobenius eigenvalue by sub-invariant vectors

For a matrix with non-negative entries the least factor `Matrix.subInvariantRadius` by which some
positive vector is stretched at most is the official `Matrix.perronRoot`, the largest non-negative
eigenvalue.

## Main results

* `Published3.Links.subInvariantRadius_eq_perronRoot`: the two numbers agree.
-/

open Filter Topology
open scoped Matrix

namespace Published3.Links

variable {n : Type*} [Fintype n] {M : Matrix n n ℝ}

/-- The largest non-negative eigenvalue is the supremum of the Collatz–Wielandt set. -/
theorem perronRoot_eq_sSup_cwSet [Nonempty n] (hM : ∀ i j, 0 ≤ M i j) :
    M.perronRoot = PerronFrobenius.perronRoot M := by
  have key : ∀ (r : ℝ) (v : n → ℝ), (∀ i, ∑ᶠ j, M i j * v j = r * v i) ↔ M *ᵥ v = r • v :=
    fun r v => by
      simp only [finsum_eq_sum_of_fintype, funext_iff, Pi.smul_apply, smul_eq_mul]
      rfl
  refine IsGreatest.csSup_eq ⟨⟨PerronFrobenius.perronRoot_nonneg hM, ?_⟩, ?_⟩
  · obtain ⟨x, hx, h⟩ := PerronFrobenius.exists_eigenvector_mem_stdSimplex hM
    obtain ⟨j, hj⟩ := PerronFrobenius.exists_pos_of_mem_stdSimplex hx
    exact ⟨x, Function.ne_iff.2 ⟨j, hj.ne'⟩, (key _ _).2 h⟩
  · rintro r ⟨-, v, hv, h⟩
    exact (le_abs_self r).trans (PerronFrobenius.abs_le_perronRoot hM hv ((key _ _).1 h))

/-- The radius is attained in the Collatz–Wielandt set: the positive eigenvectors of the matrices
with slightly larger entries have a limit. -/
theorem subInvariantRadius_mem_cwSet [Nonempty n] (hM : ∀ i j, 0 ≤ M i j) :
    M.subInvariantRadius ∈ PerronFrobenius.cwSet M := by
  let ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hε : ∀ N, 0 < ε N := fun N => Nat.one_div_pos_of_nat
  choose x hx hpos heq _ using fun N => PerronFrobenius.exists_pos_eigenvector
    (B := Matrix.of fun i j => M i j + ε N) fun i j => add_pos_of_nonneg_of_pos (hM i j) (hε N)
  have hsplit : ∀ N i, ((Matrix.of fun i j => M i j + ε N) *ᵥ x N) i = (M *ᵥ x N) i + ε N :=
    fun N i => by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (hx N).2, mul_one]
  have hle : ∀ N i, M.subInvariantRadius * x N i ≤ (M *ᵥ x N) i + ε N := fun N i => by
    rw [← hsplit, heq]
    refine mul_le_mul_of_nonneg_right (Matrix.subInvariantRadius_le hM
      ⟨x N, hpos N, fun j => ?_⟩) (hpos N i).le
    refine (le_add_of_nonneg_right (hε N).le).trans_eq ((hsplit N j).symm.trans ?_)
    rw [heq, Pi.smul_apply, smul_eq_mul]
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (isCompact_stdSimplex ℝ n).tendsto_subseq hx
  refine ⟨Matrix.subInvariantRadius_nonneg hM, y, hy, fun i => ?_⟩
  have h1 := ((PerronFrobenius.continuous_mulVec_apply M i).tendsto y).comp hlim
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have h3 := ((continuous_apply i).tendsto y).comp hlim
  exact (le_of_tendsto_of_tendsto' (h3.const_mul M.subInvariantRadius) (h1.add h2)
    fun k => hle (φ k) i).trans_eq (add_zero _)

/-- **The two numbers agree** on matrices with non-negative entries. -/
theorem subInvariantRadius_eq_perronRoot (hM : ∀ i j, 0 ≤ M i j) :
    M.subInvariantRadius = M.perronRoot := by
  cases isEmpty_or_nonempty n
  · have h : {r : ℝ | 0 ≤ r ∧ ∃ v : n → ℝ, v ≠ 0 ∧ ∀ i, ∑ᶠ j, M i j * v j = r * v i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r ⟨_, v, hv, _⟩ => hv (Subsingleton.elim _ _)
    rw [Matrix.subInvariantRadius_eq_zero, Matrix.perronRoot, h, Real.sSup_empty]
  rw [perronRoot_eq_sSup_cwSet hM]
  refine le_antisymm (PerronFrobenius.le_perronRoot M (subInvariantRadius_mem_cwSet hM))
    (Matrix.le_subInvariantRadius ?_)
  rintro r ⟨w, hw, h⟩
  -- compare a non-negative eigenvector with `w` where it is largest in proportion
  obtain ⟨x, hx, hMx⟩ := PerronFrobenius.exists_eigenvector_mem_stdSimplex hM
  obtain ⟨j, hj⟩ := PerronFrobenius.exists_pos_of_mem_stdSimplex hx
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => x i / w i
  have hxw : ∀ k, x k ≤ x i / w i * w k := fun k => (div_le_iff₀ (hw k)).1 (hi k)
  have ht : 0 < x i / w i := (div_pos hj (hw j)).trans_le (hi j)
  have hxi : 0 < x i := by simpa [hw i] using mul_pos ht (hw i)
  refine le_of_mul_le_mul_right ?_ hxi
  calc PerronFrobenius.perronRoot M * x i = (M *ᵥ x) i := by rw [hMx, Pi.smul_apply, smul_eq_mul]
    _ ≤ (M *ᵥ ((x i / w i) • w)) i := Matrix.mulVec_mono hM hxw i
    _ = x i / w i * (M *ᵥ w) i := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    _ ≤ x i / w i * (r * w i) := mul_le_mul_of_nonneg_left (h i) ht.le
    _ = r * x i := by rw [mul_left_comm, div_mul_cancel₀ _ (hw i).ne']

end Published3.Links
