import Canon.Lemmas.FreeFermion.SpinEnds

/-!
# The localizer at the spin weights

With weights given by the spin matrices and the position scaled by the spin, the localizer of the
trigonometric loop is carried by the eigenbasis to the chain of two-level blocks.
-/

namespace FreeFermion

open Matrix Finset
open scoped Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {e : G.ι → ℤˣ} {n : Type} [Fintype n] [DecidableEq n]

/-- The spin weights between two sites, zero outside `-j, …, j`. -/
noncomputable def spinWeight (j : ℕ) {M : ℕ} (i l : Site M) : ℝ :=
  if |i.pos| ≤ j ∧ |l.pos| ≤ j then (if i.pos = l.pos then 1 else ladder j i.pos l.pos / j) else 0

/-- The spin weights are symmetric and even. -/
lemma isWeight_spinWeight (j : ℕ) {M : ℕ} : IsWeight (spinWeight j (M := M)) := by
  refine ⟨fun i l => ?_, fun r i l => ?_⟩
  · simp only [spinWeight, and_comm, eq_comm (a := i.pos), ladder_comm j i.pos]
  · rcases Int.units_eq_one_or r with rfl | rfl <;>
      simp [spinWeight, siteAct_pos, ladder_neg]

omit [TopologicalSpace X] in
/-- The compression of the trigonometric loop at the spin weights. -/
lemma locMat_linCoef (R : Rep (G.ext e) n) (A B : X → Matrix n n ℂ) {j : ℕ} (x : X) :
    locMat (linCoef R A B) (spinWeight j (M := j)) x =
      (1 / 2 : ℂ) • ((A x + B x) ⊗ₖ 1) +
      ((j : ℂ)⁻¹ / 2) • ((A x - B x) ⊗ₖ spinX j) - (Complex.I / j) • (R.gam ⊗ₖ spinY j) := by
  ext ⟨s, i⟩ ⟨t, l⟩
  have hi : |i.pos| ≤ (j : ℤ) := abs_le.2 (Finset.mem_Icc.1 i.2)
  have hl : |l.pos| ≤ (j : ℤ) := abs_le.2 (Finset.mem_Icc.1 l.2)
  have hil : i = l ↔ i.pos = l.pos := Subtype.ext_iff
  simp only [locMat, of_apply, spinWeight, hi, hl, and_self, if_true, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply, hil, spinX, spinY, spinUp,
    conjTranspose_apply, smul_eq_mul]
  by_cases h0 : i.pos = l.pos
  · simp [linCoef, h0]
  by_cases h1 : i.pos = l.pos + 1
  · have hd : i.pos - l.pos = 1 := by omega
    have h1' : ¬ l.pos = i.pos + 1 := by omega
    rw [hd]
    simp [linCoef, h0, h1']
    simp [h1]
    ring
  by_cases h2 : l.pos = i.pos + 1
  · have hd : i.pos - l.pos = -1 := by omega
    rw [hd]
    simp [linCoef, h0, h1]
    simp [h2, ladder_comm j i.pos]
    ring
  · have hd₀ : i.pos - l.pos ≠ 0 := by omega
    have hd₁ : i.pos - l.pos ≠ 1 := by omega
    have hd₂ : i.pos - l.pos ≠ -1 := by omega
    simp [linCoef, h0, h1, h2, hd₀, hd₁, hd₂]

omit [Fintype n] in
/-- The position operator at scale `j` is the third spin matrix. -/
lemma posMat_prof (j : ℕ) :
    posMat n (prof (M := j) (j : ℝ)) = (j : ℂ)⁻¹ • ((1 : Matrix n n ℂ) ⊗ₖ spinZ j) := by
  rw [← diagonal_one, spinZ, diagonal_kronecker_diagonal, ← diagonal_smul]
  refine congrArg diagonal (funext fun p => ?_)
  simp [prof, div_eq_inv_mul]

/-- The chain with nothing scaled down, on the eigenvalues of the first spin matrix. -/
lemma spinPath_one (R : Rep (G.ext e) n) (j : ℕ) (A B : Matrix n n ℂ) :
    spinPath R j A B 1 =
      fromBlocks (A ⊗ₖ 1 + ((j : ℂ)⁻¹ / 2) • ((B - A) ⊗ₖ diagonal fun k : Fin (2 * j + 1) => ((k : ℕ) : ℂ)))
        ((-(Complex.I / j)) • (R.gam ⊗ₖ (stepUp j)ᴴ)) ((Complex.I / j) • (R.gam ⊗ₖ stepUp j))
        (A ⊗ₖ 1 + ((j : ℂ)⁻¹ / 2) • ((B - A) ⊗ₖ diagonal fun k : Fin (2 * j + 1) => ((k : ℕ) : ℂ))) := by
  have h : ∀ m, blockComb A B (fun k => endScale j 1 m k * (1 - endShare j k))
      (fun k => endScale j 1 m k * endShare j k) =
      A ⊗ₖ 1 + ((j : ℂ)⁻¹ / 2) • ((B - A) ⊗ₖ
        diagonal fun k : Fin (2 * j + 1) => ((k : ℕ) : ℂ)) := fun m => by
    ext ⟨s, k⟩ ⟨t, l⟩
    simp only [blockComb, endScale, ite_self, one_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, kroneckerMap_apply, diagonal_apply, one_apply, endShare, smul_eq_mul]
    by_cases hkl : k = l
    · simp only [hkl, if_true]; push_cast; ring
    · simp [hkl]
  simp only [spinPath, spinOp, h]

/-- The change of basis carries the chain to the localizer at the spin weights. -/
lemma localizer_mul_spinChange {R : Rep (G.ext e) n} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B) {j : ℕ} (hj : 0 < j) (x : X) :
    spinChange R j * spinPath R j (A x) (B x) 1 =
      localizer (linCoef R A B) (fun _ => spinWeight j (M := j)) (fun _ => prof (j : ℝ)) x *
        spinChange R j := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hX : spinX j * spinBasis j = (j : ℂ) • spinBasis j -
      spinBasis j * diagonal fun k : Fin (2 * j + 1) => ((k : ℕ) : ℂ) := by
    rw [spinX_mul_spinBasis]
    ext i k; simp only [mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hY : spinY j * spinBasis j =
      (1 / 2 : ℂ) • (spinBasis j * (stepUp j)ᴴ - spinBasis j * stepUp j) := by
    rw [spinY_eq, Matrix.smul_mul, Matrix.sub_mul, spinMinus_mul_spinBasis, spinPlus_mul_spinBasis]
  have hZ : spinZ j * spinBasis j =
      (1 / 2 : ℂ) • (spinBasis j * stepUp j + spinBasis j * (stepUp j)ᴴ) := by
    rw [spinZ_eq, Matrix.smul_mul, Matrix.add_mul, spinMinus_mul_spinBasis, spinPlus_mul_spinBasis]
  rw [spinPath_one, localizer, locMat_linCoef, posMat_prof, spinChange]
  simp only [fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, R.gam_mul_self, hA.gam_anticomm, hB.gam_anticomm, hX, hY, hZ,
    add_kronecker, kronecker_add, kronecker_smul, neg_kronecker', sub_eq_add_neg,
    kronecker_neg', smul_add, smul_neg, neg_add, neg_neg, smul_smul]
  congr 1 <;> match_scalars <;> field_simp <;>
    first | ring1 | linear_combination Complex.I_mul_I | linear_combination -Complex.I_mul_I

/-- The localizer at the spin weights is invertible for a large spin. -/
lemma isUnit_localizer_spin {R : Rep (G.ext e) n} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B) {j : ℕ} (hj : 0 < j) (x : X)
    {C : ℝ} (hC : ∀ v, nrm ((B x - A x) *ᵥ v) ≤ C * nrm v) (hCj : C ^ 2 < 32 * j) :
    IsUnit (localizer (linCoef R A B) (fun _ => spinWeight j (M := j))
      (fun _ => prof (j : ℝ)) x) := by
  refine isUnit_of_intertwine (W := (spinChange R j)ᴴ) (by simpa using spinChange_coisometry R j) ?_
    (isUnit_spinPath hj (hA.herm x) (hB.herm x) (hA.unit x) (hB.unit x) (hA.gam_anticomm x)
      (hB.gam_anticomm x) hC hCj (s := 1) (by norm_num))
  rw [eq_compression (spinChange_isometry R j) (localizer_mul_spinChange hA hB hj x),
    Matrix.mul_assoc, spinChange_coisometry, Matrix.mul_one]

end FreeFermion
