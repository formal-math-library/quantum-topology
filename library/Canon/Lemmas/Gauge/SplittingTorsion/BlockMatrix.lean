/-
Matrices of blocks: signs of incidence and changes of the bases block by block.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.TreeReduction

/-!
# Incidence signs and block diagonal changes of bases

The block of a coboundary at a face and a facet is the incidence sign times the transition
matrix.  A family of orthogonal blocks gives a block diagonal matrix whose determinant has square
`1`, hence a change of bases that keeps the torsion of a complex of four terms.

* `Gauge.SplittingTorsion.incidenceSign` and `Gauge.SplittingTorsion.coboundary_apply`.
* `Gauge.SplittingTorsion.blockRows` and `Gauge.SplittingTorsion.det_blockRows_sq`.
* `Gauge.SplittingTorsion.fourTermTorsion_blockRows`: the change of bases.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

/-! ### Incidence signs -/

section Incidence

variable {N : ℕ}

/-- The incidence of a face `a` and a set `b`: `(-1)` to the position of `v` in `a` if `b` is
`a` without `v`, and `0` if `b` is no facet of `a`. -/
def incidenceSign (a b : Finset (Fin N)) : ℝ :=
  ∑ v ∈ a, if b = a.erase v then (-1) ^ (a.filter (· < v)).card else 0

/-- A coboundary is made of incidences times transition matrices. -/
theorem coboundary_apply {r : ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (p q : ℕ)
    (a : IsReidemeisterTorsion.Face F p) (b : IsReidemeisterTorsion.Face F q) (i j : Fin r) :
    IsReidemeisterTorsion.coboundary F g p q (a, i) (b, j) =
      incidenceSign a.1 b.1 * g b.1 a.1 i j := by
  simp only [IsReidemeisterTorsion.coboundary, incidenceSign, Finset.sum_mul, ite_mul, zero_mul]

theorem incidenceSign_of_not_subset {a b : Finset (Fin N)} (h : ¬ b ⊆ a) :
    incidenceSign a b = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun e => h (by rw [e]; exact Finset.erase_subset _ _)

theorem incidenceSign_erase {a : Finset (Fin N)} {v : Fin N} (hv : v ∈ a) :
    incidenceSign a (a.erase v) = (-1) ^ (a.filter (· < v)).card := by
  rw [incidenceSign, Finset.sum_eq_single v (fun w hw hwv => if_neg fun e => ?_)
    fun h => absurd hv h, if_pos rfl]
  exact Finset.notMem_erase w a (e ▸ Finset.mem_erase.2 ⟨hwv, hw⟩)

theorem incidenceSign_sq {a b : Finset (Fin N)} (h : b ⊆ a) (hc : a.card = b.card + 1) :
    incidenceSign a b * incidenceSign a b = 1 := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1
    (show (a \ b).card = 1 by rw [Finset.card_sdiff_of_subset h]; omega)
  have hva : v ∈ a ∧ v ∉ b := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  have hb : b = a.erase v := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2
      ⟨fun e => hva.2 (e ▸ hx), h hx⟩) ?_
    rw [Finset.card_erase_of_mem hva.1]
    omega
  rw [hb, incidenceSign_erase hva.1, ← mul_pow]
  norm_num

/-- The two ends of an edge have opposite signs. -/
theorem incidenceSign_pair {a b : Fin N} (hab : a ≠ b) :
    incidenceSign {a, b} {a} + incidenceSign {a, b} {b} = 0 := by
  wlog h : a < b generalizing a b
  · rw [Finset.pair_comm, add_comm]
    exact this hab.symm (hab.lt_or_gt.resolve_left h)
  have ea : ({a, b} : Finset (Fin N)).erase b = {a} := by
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.2 hab.symm)]
  have eb : ({a, b} : Finset (Fin N)).erase a = {b} :=
    Finset.erase_insert (Finset.notMem_singleton.2 hab)
  have h1 := incidenceSign_erase (a := ({a, b} : Finset (Fin N))) (v := b) (by simp)
  have h2 := incidenceSign_erase (a := ({a, b} : Finset (Fin N))) (v := a) (by simp)
  rw [ea] at h1
  rw [eb] at h2
  rw [h1, h2, Finset.filter_insert, Finset.filter_singleton, if_pos h, if_neg (lt_irrefl b),
    Finset.filter_insert, Finset.filter_singleton, if_neg (lt_irrefl a), if_neg h.not_gt]
  simp

end Incidence

/-! ### Block diagonal matrices -/

section Block

variable {ι κ V m n : Type} [DecidableEq ι]

/-- The matrix with the blocks `P i` on the diagonal. -/
def blockRows (P : ι → Matrix n n ℝ) : Matrix (ι × n) (ι × n) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then P x.1 x.2 y.2 else 0

theorem blockRows_apply (P : ι → Matrix n n ℝ) (x y : ι × n) :
    blockRows P x y = if x.1 = y.1 then P x.1 x.2 y.2 else 0 :=
  rfl

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype n]

omit [Fintype κ] [DecidableEq κ] in
theorem blockRows_mul_apply (P : ι → Matrix n n ℝ) (X : Matrix (ι × n) m ℝ) (i : ι) (a : n)
    (b : m) : (blockRows P * X) (i, a) b = ∑ c, P i a c * X (i, c) b := by
  simp [Matrix.mul_apply, blockRows_apply, Fintype.sum_prod_type]

omit [Fintype κ] [DecidableEq κ] in
theorem mul_blockRows_apply (P : ι → Matrix n n ℝ) (X : Matrix m (ι × n) ℝ) (a : m) (i : ι)
    (b : n) : (X * blockRows P) a (i, b) = ∑ c, X a (i, c) * P i c b := by
  simp [Matrix.mul_apply, blockRows_apply, Fintype.sum_prod_type]

omit [Fintype κ] [DecidableEq κ] in
/-- A row of blocks of a product with a block diagonal matrix on the left. -/
theorem blockRows_mul_row (P : ι → Matrix n n ℝ) (X : Matrix (ι × n) m ℝ) (i : ι) (a : n)
    (b : m) : (blockRows P * X) (i, a) b = (P i * X.submatrix (Prod.mk i) id) a b :=
  (blockRows_mul_apply P X i a b).trans (Matrix.mul_apply).symm

omit [Fintype κ] [DecidableEq κ] in
/-- A column of blocks of a product with a block diagonal matrix on the right. -/
theorem mul_blockRows_column (P : ι → Matrix n n ℝ) (X : Matrix m (ι × n) ℝ) (a : m) (i : ι)
    (b : n) : (X * blockRows P) a (i, b) = (X.submatrix id (Prod.mk i) * P i) a b :=
  (mul_blockRows_apply P X a i b).trans (by simp [Matrix.mul_apply])

omit [Fintype κ] [DecidableEq κ] in
theorem blockRows_mul (P Q : ι → Matrix n n ℝ) :
    blockRows P * blockRows Q = blockRows fun i => P i * Q i := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [blockRows_mul_apply]
  rcases eq_or_ne i j with rfl | h
  · simp [blockRows_apply, Matrix.mul_apply]
  · simp [blockRows_apply, h]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype n] in
theorem blockRows_transpose (P : ι → Matrix n n ℝ) :
    (blockRows P)ᵀ = blockRows fun i => (P i)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases eq_or_ne i j with rfl | h
  · simp [blockRows_apply]
  · simp [blockRows_apply, h, h.symm]

variable [DecidableEq n]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype n] in
theorem blockRows_one : blockRows (fun _ => (1 : Matrix n n ℝ)) = (1 : Matrix (ι × n) _ ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases eq_or_ne i j with rfl | h
  · simp [blockRows_apply, Matrix.one_apply]
  · simp [blockRows_apply, h]

omit [Fintype κ] [DecidableEq κ] in
theorem det_blockRows_sq {P : ι → Matrix n n ℝ} (hP : ∀ i, (P i).det ^ 2 = 1) :
    (blockRows P).det ^ 2 = 1 := by
  have h : blockRows P = (Matrix.blockDiagonal P).submatrix (Equiv.prodComm ι n)
      (Equiv.prodComm ι n) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [blockRows_apply, Matrix.blockDiagonal_apply]
  rw [h, det_submatrix_equiv_self, det_blockDiagonal, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => hP i

/-- **Changes of the bases block by block.**  The torsion of a complex is that of any complex
obtained from it by orthogonal matrices at the ends and orthogonal blocks in the middle. -/
theorem fourTermTorsion_blockRows {d₀ d₀' : Matrix (ι × n) n ℝ}
    {d₁ d₁' : Matrix (κ × n) (ι × n) ℝ} {d₂ d₂' : Matrix n (κ × n) ℝ} {A D : Matrix n n ℝ}
    {B : ι → Matrix n n ℝ} {C : κ → Matrix n n ℝ} (hA : Aᵀ * A = 1) (hD : Dᵀ * D = 1)
    (hB : ∀ x, (B x)ᵀ * B x = 1) (hC : ∀ x, (C x)ᵀ * C x = 1)
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (e₀ : d₀ = blockRows B * d₀' * Aᵀ) (e₁ : d₁ = blockRows C * d₁' * (blockRows B)ᵀ)
    (e₂ : d₂ = D * d₂' * (blockRows C)ᵀ) :
    fourTermTorsion d₀ d₁ d₂ = fourTermTorsion d₀' d₁' d₂' ∧ d₁' * d₀' = 0 ∧ d₂' * d₁' = 0 := by
  have hA' := mul_eq_one_comm.1 hA
  have hBB : (blockRows B)ᵀ * blockRows B = 1 := by
    rw [blockRows_transpose, blockRows_mul, funext hB, blockRows_one]
  have hCC : (blockRows C)ᵀ * blockRows C = 1 := by
    rw [blockRows_transpose, blockRows_mul, funext hC, blockRows_one]
  have hdet : ∀ (P : Matrix n n ℝ), Pᵀ * P = 1 → P.det ^ 2 = 1 := fun P h => by
    have := congrArg Matrix.det h
    rw [det_mul, det_transpose, det_one] at this
    rw [sq, this]
  have q₀ : (blockRows B)ᵀ * d₀ = d₀' * Aᵀ := by
    rw [e₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBB, Matrix.one_mul]
  have q₁ : (blockRows C)ᵀ * d₁ = d₁' * (blockRows B)ᵀ := by
    rw [e₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
  have q₂ : Dᵀ * d₂ = d₂' * (blockRows C)ᵀ := by
    rw [e₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.one_mul]
  refine ⟨(fourTermTorsion_mul (Equiv.refl n) (Equiv.refl _) (Equiv.refl _) (Equiv.refl n)
    (A := Aᵀ) (B := (blockRows B)ᵀ) (C := (blockRows C)ᵀ) (D := Dᵀ) ?_ ?_ ?_ ?_ h₁ h₂
    q₀.symm q₁.symm q₂.symm).symm, ?_, ?_⟩
  · simpa using hdet A hA
  · simpa using det_blockRows_sq fun i => hdet _ (hB i)
  · simpa using det_blockRows_sq fun i => hdet _ (hC i)
  · simpa using hdet D hD
  · calc d₁' * d₀' = d₁' * ((blockRows B)ᵀ * d₀) * A := by
          rw [q₀, ← Matrix.mul_assoc, Matrix.mul_assoc (d₁' * d₀'), hA, Matrix.mul_one]
      _ = 0 := by
          rw [← Matrix.mul_assoc d₁', ← q₁, Matrix.mul_assoc _ d₁, h₁, Matrix.mul_zero,
            Matrix.zero_mul]
  · calc d₂' * d₁' = d₂' * ((blockRows C)ᵀ * d₁) * blockRows B := by
          rw [q₁, ← Matrix.mul_assoc, Matrix.mul_assoc (d₂' * d₁'), hBB, Matrix.mul_one]
      _ = 0 := by
          rw [← Matrix.mul_assoc d₂', ← q₂, Matrix.mul_assoc _ d₂, h₂, Matrix.mul_zero,
            Matrix.zero_mul]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- Rows that vanish outside the kept ones do not enter a product. -/
theorem submatrix_mul_kept {P ρ : Type} [Fintype P] [Fintype ρ] (eE : ι ⊕ P ≃ ρ)
    (A : Matrix V (ρ × n) ℝ) (B : Matrix (ρ × n) m ℝ) (f : κ → V)
    (h : ∀ x i j, B (eE (Sum.inr x), i) j = 0) :
    A.submatrix f (Prod.map (eE ∘ Sum.inl) id : ι × n → ρ × n) *
        B.submatrix (Prod.map (eE ∘ Sum.inl) id : ι × n → ρ × n) id =
      (A * B).submatrix f id := by
  ext p q
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← eE.sum_comp, Fintype.sum_sum_type]
  simp [h]

end Block

end Gauge.SplittingTorsion
