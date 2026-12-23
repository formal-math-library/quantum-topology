/-
The determinant of forms on vectors that come in blocks.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants of blocks

The equations of a building are those of its discs, one after the other, and so are the fields on
which they are read.  Those of a disc vanish on the fields of later discs, up to combinations of the
fields of the first disc.  So the determinant is the product of those of the discs.

## Main results

* `KnotContact.det_append`: two blocks.
* `KnotContact.det_finSigma`: matrices of blocks below each other.
* `KnotContact.det_append_blocks`: a first block and several others below each other.
* `KnotContact.det_hanging`, `KnotContact.det_covered`: one disc that hangs at another one, and
  discs at all its punctures.
-/

namespace KnotContact

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {a b m : ℕ} {n : Fin m → ℕ}

/-- **The determinant of two blocks.** -/
theorem det_append (Q : Fin (a + b) → Z →ₗ[ℝ] ℝ) (S : Fin a → Z) (W : Fin b → Z)
    (x : Fin a → Fin b → ℝ) (h : ∀ i j, Q (Fin.castAdd b i) (W j + ∑ l, x l j • S l) = 0) :
    (Matrix.of fun i j => Q i (Fin.append S W j)).det =
      (Matrix.of fun i j => Q (Fin.castAdd b i) (S j)).det *
        (Matrix.of fun i j => Q (Fin.natAdd a i) (W j + ∑ l, x l j • S l)).det := by
  let M := Matrix.of fun i j => Q i (Fin.append S W j)
  let X : Matrix (Fin a) (Fin b) ℝ := Matrix.of x
  have h1 : M.submatrix finSumFinEquiv finSumFinEquiv * Matrix.fromBlocks 1 X 0 1 =
      Matrix.fromBlocks (Matrix.of fun i j => Q (Fin.castAdd b i) (S j)) 0
        (Matrix.of fun i j => Q (Fin.natAdd a i) (S j))
        (Matrix.of fun i j => Q (Fin.natAdd a i) (W j + ∑ l, x l j • S l)) := by
    ext (i | i) (j | j)
    · simp [M, Matrix.mul_apply, Matrix.one_apply]
    · have h2 := h i j
      simp only [map_add, map_sum, map_smul, smul_eq_mul] at h2
      simpa [M, X, Matrix.mul_apply, Matrix.one_apply, mul_comm, add_comm] using h2
    · simp [M, Matrix.mul_apply, Matrix.one_apply]
    · simp [M, X, Matrix.mul_apply, Matrix.one_apply, mul_comm, add_comm]
  have h2 := congrArg Matrix.det h1
  rwa [Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one, mul_one] at h2

/-- **The determinant of blocks below each other** is the product of those of the blocks. -/
theorem det_finSigma {M : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) ℝ}
    (h : ∀ x y : Σ i, Fin (n i), x.1 < y.1 → M (finSigmaFinEquiv x) (finSigmaFinEquiv y) = 0) :
    M.det = ∏ i, (M.submatrix (fun a => finSigmaFinEquiv ⟨i, a⟩)
      fun a => finSigmaFinEquiv ⟨i, a⟩).det := by
  let N := (M.submatrix finSigmaFinEquiv finSigmaFinEquiv).transpose
  have h1 : N.BlockTriangular Sigma.fst := fun x y hxy => h y x hxy
  rw [← Matrix.det_submatrix_equiv_self finSigmaFinEquiv, ← Matrix.det_transpose, h1.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm, ← Matrix.det_transpose]
  rfl

/-- **The determinant of a building**: a first block, and several others below each other. -/
theorem det_append_blocks (Q : Fin (a + ∑ i, n i) → Z →ₗ[ℝ] ℝ) (S : Fin a → Z)
    (W : ∀ i, Fin (n i) → Z) (x : Fin a → ∀ i, Fin (n i) → ℝ)
    (h : ∀ i k j, Q (Fin.castAdd _ i) (W k j + ∑ l, x l k j • S l) = 0)
    (h' : ∀ i k, i < k → ∀ i' j,
      Q (Fin.natAdd a (finSigmaFinEquiv ⟨i, i'⟩)) (W k j + ∑ l, x l k j • S l) = 0) :
    (Matrix.of fun i j => Q i (Fin.append S (fun l => W (finSigmaFinEquiv.symm l).1
        (finSigmaFinEquiv.symm l).2) j)).det =
      (Matrix.of fun i j => Q (Fin.castAdd _ i) (S j)).det * ∏ k, (Matrix.of fun i j =>
        Q (Fin.natAdd a (finSigmaFinEquiv ⟨k, i⟩)) (W k j + ∑ l, x l k j • S l)).det := by
  let V (y : Σ i, Fin (n i)) : Z := W y.1 y.2 + ∑ l, x l y.1 y.2 • S l
  rw [det_append Q S _ (fun l j => x l (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2)
    fun i j => h i _ _, det_finSigma fun y z hyz => ?_]
  · congr 1
    refine Finset.prod_congr rfl fun k _ => congrArg Matrix.det (Matrix.ext fun i j => ?_)
    change Q _ (V (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k, j⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change Q _ (V (finSigmaFinEquiv.symm (finSigmaFinEquiv z))) = 0
    rw [Equiv.symm_apply_apply]
    exact h' y.1 z.1 hyz y.2 z.2

/-- **The determinant of a building with one disc hanging**, on the fields `S` and one more, and on
two fields that only the forms `Q'` read. -/
theorem det_hanging (Q : Fin a → Z →ₗ[ℝ] ℝ) (Q' : Fin 1 → Fin 3 → Z →ₗ[ℝ] ℝ) (S : Fin a → Z) (ξ : Z)
    (Θ : Fin 1 → Fin 2 → Z) (x : Fin a → ℝ) (h : ∀ i, Q i (ξ + ∑ l, x l • S l) = 0)
    (h' : ∀ i ε, Q i (Θ 0 ε) = 0) (hM : a + ∑ _i : Fin 1, 3 = a + 1 + 1 * 2) :
    (Matrix.of fun i j => Fin.append Q (fun y => Q' (finSigmaFinEquiv.symm y).1
      (finSigmaFinEquiv.symm y).2) i (Fin.append (Fin.snoc (α := fun _ => Z) S ξ)
        (fun b => Θ b.divNat b.modNat) (Fin.cast hM j))).det =
      (Matrix.of fun i j => Q i (S j)).det *
        (Matrix.of fun i j => Q' 0 i (![ξ + ∑ l, x l • S l, Θ 0 0, Θ 0 1] j)).det := by
  let f : Fin 3 ≃ Fin (∑ _i : Fin 1, 3) := finCongr (by simp)
  have hf (i) : finSigmaFinEquiv.symm (f i) = (⟨0, i⟩ : Σ _ : Fin 1, Fin 3) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [f, finSigmaFinEquiv_apply]
  let W (i : Fin 3) : Z := ![ξ, Θ 0 0, Θ 0 1] i
  have hcol (j) : Fin.append (Fin.snoc (α := fun _ => Z) S ξ) (fun b => Θ b.divNat b.modNat)
      (Fin.cast hM j) = Fin.append S (fun y => W (f.symm y)) j := by
    refine j.addCases (fun i => ?_) fun y => ?_
    · rw [Fin.append_left, show Fin.cast hM (Fin.castAdd _ i) = Fin.castAdd (1 * 2) i.castSucc
        from rfl, Fin.append_left, Fin.snoc_castSucc]
    · obtain ⟨i, rfl⟩ := f.surjective y
      rw [Fin.append_right, Equiv.symm_apply_apply]
      fin_cases i
      · exact (Fin.append_left _ _ (Fin.last a)).trans (Fin.snoc_last _ _)
      · exact Fin.append_right _ _ (0 : Fin (1 * 2))
      · exact Fin.append_right _ _ (1 : Fin (1 * 2))
  simp only [hcol]
  rw [det_append _ S _ (fun l y => if f.symm y = 0 then x l else 0) fun i y => ?_]
  · simp only [Fin.append_left, Fin.append_right]
    congr 1
    rw [← Matrix.det_submatrix_equiv_self f]
    congr 1
    ext i i'
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply, hf]
    fin_cases i' <;> simp [W]
  · rw [Fin.append_left]
    obtain ⟨i', rfl⟩ := f.surjective y
    rw [Equiv.symm_apply_apply]
    fin_cases i'
    · simpa [W] using h i
    · simpa [W] using h' i 0
    · simpa [W] using h' i 1

/-- **The determinant of a building with discs at all punctures**, on fields that only the forms of
one disc read. -/
theorem det_covered (Q : Fin a → Z →ₗ[ℝ] ℝ) (Q' : Fin m → Fin 2 → Z →ₗ[ℝ] ℝ) (S : Fin a → Z)
    (Θ : Fin m → Fin 2 → Z) (h : ∀ i b ε, Q i (Θ b ε) = 0)
    (h' : ∀ b b', b' ≠ b → ∀ i ε, Q' b' i (Θ b ε) = 0) (hM : a + ∑ _i : Fin m, 2 = a + m * 2) :
    (Matrix.of fun i j => Fin.append Q (fun y => Q' (finSigmaFinEquiv.symm y).1
      (finSigmaFinEquiv.symm y).2) i (Fin.append S (fun b => Θ b.divNat b.modNat)
        (Fin.cast hM j))).det =
      (Matrix.of fun i j => Q i (S j)).det * ∏ b, (Matrix.of fun i ε => Q' b i (Θ b ε)).det := by
  have hcol (j) : Fin.append S (fun b => Θ b.divNat b.modNat) (Fin.cast hM j) =
      Fin.append S (fun y => Θ (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2) j := by
    refine j.addCases (fun i => ?_) fun y => ?_
    · exact (Fin.append_left _ _ i).trans (Fin.append_left _ _ i).symm
    · obtain ⟨⟨i, ε⟩, rfl⟩ := finSigmaFinEquiv.surjective y
      have h1 : Fin.cast hM (Fin.natAdd a (finSigmaFinEquiv ⟨i, ε⟩)) =
          Fin.natAdd a (finProdFinEquiv (i, ε)) := by
        ext
        simp [finSigmaFinEquiv_apply, finProdFinEquiv, add_comm, mul_comm]
      have h2 := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i, ε))
      rw [h1, Fin.append_right, Fin.append_right, Equiv.symm_apply_apply, h2.1, h2.2]
  simp only [hcol]
  rw [det_append_blocks _ S Θ (fun _ _ _ => 0) (fun i b ε => ?_) fun i b hib i' ε => ?_]
  · simp
  · simpa using h i b ε
  · simpa using h' b i hib.ne i' ε

/-- Numbers that are not zero have signs. -/
theorem exists_units_mul_pos {a : ℝ} (ha : a ≠ 0) : ∃ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) * a := by
  obtain h | h := ha.lt_or_gt
  exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]

/-- The third of three vectors is replaced by a combination of them with a new one. -/
theorem det_eq_neg_mul (Q : Fin 3 → Z →ₗ[ℝ] ℝ) {S T U ξ : Z} {a b ρ : ℝ}
    (h : ∀ i, Q i (ξ + a • S + b • T - ρ • U) = 0) :
    (Matrix.of fun i j => Q i (![S, T, ξ] j)).det =
      -ρ * (Matrix.of fun i j => Q i (![T, S, U] j)).det := by
  have h1 (i) : Q i ξ = ρ * Q i U - a * Q i S - b * Q i T := by
    have h2 := h i
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h2
    linarith
  simp [Matrix.det_fin_three, h1]
  ring

/-- The first of three vectors is replaced by a combination of them with a new one. -/
theorem det_eq_mul (Q : Fin 3 → Z →ₗ[ℝ] ℝ) {S T U ξ S' T' : Z} {a b ρ κ : ℝ}
    (h : ∀ i, Q i (ξ + a • S + b • T + ρ • U) = 0)
    (h' : ∀ i, Q i S' = κ * Q i S ∧ Q i T' = Q i T) :
    (Matrix.of fun i j => Q i (![ξ, S', T'] j)).det =
      ρ * κ * (Matrix.of fun i j => Q i (![T, S, U] j)).det := by
  have h1 (i) : Q i ξ = -(ρ * Q i U) - a * Q i S - b * Q i T := by
    have h2 := h i
    simp only [map_add, map_smul, smul_eq_mul] at h2
    linarith
  simp [Matrix.det_fin_three, h1, h']
  ring

end KnotContact
