import Canon.Lemmas.Homology.Cancellation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cancellation for the differential of a based module

Let `A` be a square matrix over a ring `R`, indexed by a finite type `G` of generators, with
`A * A = 0`, and let `d` be the endomorphism `x ↦ x ᵥ* A` of `G → R` (so `A g g'` is the
coefficient of `g'` in `d g`).  Suppose the generators are divided into three families
`U`, `V`, `W` such that the block of `A` from `U` to `V` is invertible, with inverse `ψ`.  Then
`U` and `V` can be cancelled, which leaves the matrix `A_WW - A_WV * ψ * A_UW` on `W`.  This
file translates the block form of the cancellation into matrices; the equivalences of
homologies, degree by degree, are in `Canon.Lemmas.Homology.GradedCancellation`.

## Main definitions and results

* `Cancellation.splitEquiv`: functions on `G` as triples of functions on the three families,
  and `Cancellation.splitEquiv_vecMul`: the endomorphism `x ↦ x ᵥ* A` as a block endomorphism.
* `Cancellation.redMatrix`: the matrix `A_WW - A_WV * ψ * A_UW`, with its entries
  `Cancellation.redMatrix_apply`; `Cancellation.redDiff_vecMul`: it is the matrix of the reduced
  differential.
* `Cancellation.matching_mul_diagonal`, `Cancellation.matching_diagonal_mul`,
  `Cancellation.redMatrix_diagonal`: the case of a matching, where the block from `U` to `V` is
  diagonal with unit entries.
* `Cancellation.scaleEquiv`: the change of generators to unit multiples of themselves.
-/

open LinearMap Matrix

namespace Cancellation

variable {R : Type*} [Ring R]
variable {G ιU ιV ιW : Type*}

/-- Functions on `G` as triples of functions on the three families of a partition
`e : ιU ⊕ ιV ⊕ ιW ≃ G` of `G`. -/
def splitEquiv (e : ιU ⊕ ιV ⊕ ιW ≃ G) :
    (G → R) ≃ₗ[R] (ιU → R) × (ιV → R) × (ιW → R) where
  toFun x := (fun u => x (e (Sum.inl u)), fun v => x (e (Sum.inr (Sum.inl v))),
    fun w => x (e (Sum.inr (Sum.inr w))))
  invFun y := fun g => Sum.elim y.1 (Sum.elim y.2.1 y.2.2) (e.symm g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with u | v | w <;> simp
  right_inv y := by
    obtain ⟨yu, yv, yw⟩ := y
    simp

@[simp] theorem splitEquiv_apply (e : ιU ⊕ ιV ⊕ ιW ≃ G) (x : G → R) :
    splitEquiv e x = (fun u => x (e (Sum.inl u)), fun v => x (e (Sum.inr (Sum.inl v))),
      fun w => x (e (Sum.inr (Sum.inr w)))) := rfl

@[simp] theorem splitEquiv_symm_apply (e : ιU ⊕ ιV ⊕ ιW ≃ G)
    (y : (ιU → R) × (ιV → R) × (ιW → R)) (g : G) :
    (splitEquiv e).symm y g = Sum.elim y.1 (Sum.elim y.2.1 y.2.2) (e.symm g) := rfl

variable [Fintype G] [Fintype ιU] [Fintype ιV] [Fintype ιW]

/-- The sum over the generators, family by family. -/
theorem sum_eq_sum_add (e : ιU ⊕ ιV ⊕ ιW ≃ G) (f : G → R) :
    ∑ g, f g = ∑ u, f (e (Sum.inl u)) + (∑ v, f (e (Sum.inr (Sum.inl v))) +
      ∑ w, f (e (Sum.inr (Sum.inr w)))) := by
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- The differential `x ↦ x ᵥ* A`, read through the partition, is the block endomorphism whose
components are given by the nine blocks of `A`. -/
theorem splitEquiv_vecMul (e : ιU ⊕ ιV ⊕ ιW ≃ G) (A : Matrix G G R)
    (y : (ιU → R) × (ιV → R) × (ιW → R)) :
    splitEquiv e ((splitEquiv e).symm y ᵥ* A) =
      block
        (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inl) (e ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear y := by
  obtain ⟨yu, yv, yw⟩ := y
  simp only [splitEquiv_apply, block_apply, Matrix.vecMulLinear_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [sum_eq_sum_add e]
    simp

variable [DecidableEq ιU] [DecidableEq ιV]

/-- The matrix left on the family `W` after cancelling the family `U` against the family `V`:
`A_WW - A_WV * ψ * A_UW`, where `ψ` is the inverse of the block of `A` from `U` to `V`. -/
def redMatrix (A : Matrix G G R) (e : ιU ⊕ ιV ⊕ ιW ≃ G) (ψ : Matrix ιV ιU R) :
    Matrix ιW ιW R :=
  A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inr) -
    A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl) * ψ *
      A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)

/-- The linear equivalence given by an invertible matrix acting on row vectors. -/
def vecMulEquiv (B : Matrix ιU ιV R) (ψ : Matrix ιV ιU R) (h₁ : B * ψ = 1) (h₂ : ψ * B = 1) :
    (ιU → R) ≃ₗ[R] (ιV → R) :=
  LinearEquiv.ofLinearMap (f := B.vecMulLinear) (g := ψ.vecMulLinear)
    (by
      refine LinearMap.ext fun x => ?_
      simp [Matrix.vecMul_vecMul, h₂])
    (by
      refine LinearMap.ext fun x => ?_
      simp [Matrix.vecMul_vecMul, h₁])

@[simp] theorem vecMulEquiv_apply (B : Matrix ιU ιV R) (ψ : Matrix ιV ιU R) (h₁ : B * ψ = 1)
    (h₂ : ψ * B = 1) (x : ιU → R) : vecMulEquiv B ψ h₁ h₂ x = x ᵥ* B := rfl

@[simp] theorem vecMulEquiv_symm_apply (B : Matrix ιU ιV R) (ψ : Matrix ιV ιU R)
    (h₁ : B * ψ = 1) (h₂ : ψ * B = 1) (x : ιV → R) :
    (vecMulEquiv B ψ h₁ h₂).symm x = x ᵥ* ψ := rfl

omit [Fintype G] in
/-- The reduced differential of the block endomorphism of a partitioned matrix is given by the
reduced matrix. -/
theorem redDiff_vecMul (A : Matrix G G R) (e : ιU ⊕ ιV ⊕ ιW ≃ G) (ψ : Matrix ιV ιU R)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1) :
    redDiff (vecMulEquiv _ ψ h₁ h₂)
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear
        (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear =
      (redMatrix A e ψ).vecMulLinear := by
  refine LinearMap.ext fun x => ?_
  simp only [redDiff_apply, Matrix.vecMulLinear_apply, vecMulEquiv_symm_apply, redMatrix,
    Matrix.vecMul_sub, Matrix.vecMul_vecMul]

omit [Fintype ιU] [Fintype ιV] [Fintype ιW] [DecidableEq ιU] [DecidableEq ιV] in
/-- The block endomorphism of a partitioned matrix with `A * A = 0` squares to zero. -/
theorem block_vecMul_comp (A : Matrix G G R) (hA : A * A = 0) (e : ιU ⊕ ιV ⊕ ιW ≃ G)
    (D : ((ιU → R) × (ιV → R) × (ιW → R)) →ₗ[R] ((ιU → R) × (ιV → R) × (ιW → R)))
    (hD : ∀ y, splitEquiv e ((splitEquiv e).symm y ᵥ* A) = D y) : D ∘ₗ D = 0 := by
  refine LinearMap.ext fun y => ?_
  simp only [coe_comp, Function.comp_apply, LinearMap.zero_apply]
  rw [← hD, ← hD, LinearEquiv.symm_apply_apply, Matrix.vecMul_vecMul, hA, Matrix.vecMul_zero,
    map_zero]

/-- Functions on the generators after a change of generators: the generator `β g'` of the old
family is replaced by its multiple by the unit `s g'`, so that the coefficient of `g'` in the new
family is the coefficient of `β g'` in the old one multiplied on the right by `s g'`. -/
def scaleEquiv {G' : Type*} (β : G' ≃ G) (s : G' → Rˣ) : (G → R) ≃ₗ[R] (G' → R) where
  toFun x := fun g' => x (β g') * (s g' : R)
  invFun y := fun g => y (β.symm g) * (((s (β.symm g))⁻¹ : Rˣ) : R)
  map_add' x y := by
    funext g'
    simp [add_mul]
  map_smul' r x := by
    funext g'
    simp [mul_assoc]
  left_inv x := by
    funext g
    simp [mul_assoc]
  right_inv y := by
    funext g'
    simp [mul_assoc]

omit [Fintype G] in
@[simp] theorem scaleEquiv_apply {G' : Type*} (β : G' ≃ G) (s : G' → Rˣ) (x : G → R) (g' : G') :
    scaleEquiv β s x g' = x (β g') * (s g' : R) := rfl

omit [Fintype G] in
@[simp] theorem scaleEquiv_symm_apply {G' : Type*} (β : G' ≃ G) (s : G' → Rˣ) (y : G' → R)
    (g : G) : (scaleEquiv β s).symm y g = y (β.symm g) * (((s (β.symm g))⁻¹ : Rˣ) : R) := rfl

omit [Fintype G] [Fintype ιW] [DecidableEq ιU] [DecidableEq ιV] in
/-- The entries of the reduced matrix. -/
theorem redMatrix_apply (A : Matrix G G R) (e : ιU ⊕ ιV ⊕ ιW ≃ G) (ψ : Matrix ιV ιU R)
    (w w' : ιW) :
    redMatrix A e ψ w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ u, (∑ v, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl v))) * ψ v u) *
        A (e (Sum.inl u)) (e (Sum.inr (Sum.inr w'))) := by
  simp [redMatrix, Matrix.mul_apply]

omit [Fintype G] [Fintype ιW] [Fintype ιU] [Fintype ιV] [DecidableEq ιU] [DecidableEq ιV] in
/-- If the block of `A` between two families indexed by the same type `K` is diagonal with unit
entries `ε k`, the diagonal matrix of the inverses `(ε k)⁻¹` is a right inverse of it. -/
theorem matching_mul_diagonal {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix G G R)
    (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0) :
    A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) *
      Matrix.diagonal (fun k => (((ε k)⁻¹ : Rˣ) : R)) = 1 := by
  ext k k'
  rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, hε, Matrix.one_apply]
  by_cases h : k = k'
  · subst h
    simp
  · simp [h]

omit [Fintype G] [Fintype ιW] [Fintype ιU] [Fintype ιV] [DecidableEq ιU] [DecidableEq ιV] in
/-- If the block of `A` between two families indexed by the same type `K` is diagonal with unit
entries `ε k`, the diagonal matrix of the inverses `(ε k)⁻¹` is a left inverse of it. -/
theorem matching_diagonal_mul {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix G G R)
    (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0) :
    Matrix.diagonal (fun k => (((ε k)⁻¹ : Rˣ) : R)) *
      A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1 := by
  ext k k'
  rw [Matrix.diagonal_mul, Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, hε, Matrix.one_apply]
  by_cases h : k = k'
  · subst h
    simp
  · simp [h]

omit [Fintype G] [Fintype ιW] [Fintype ιU] [Fintype ιV] [DecidableEq ιU] [DecidableEq ιV] in
/-- The reduced matrix of a matching: cancelling the family `U` against the family `V` along the
diagonal matrix of the inverses `(ε k)⁻¹` leaves the matrix with entries
`A w w' - ∑ k, A w (e (inr (inl k))) * (ε k)⁻¹ * A (e (inl k)) w'`. -/
theorem redMatrix_diagonal {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix G G R)
    (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ) (B : Matrix ιW ιW R)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) :
    redMatrix A e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) = B := by
  ext w w'
  rw [redMatrix_apply, hB]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- A sum over the generators satisfying `S` of a function that vanishes on the others is the
sum over all generators. -/
theorem sum_subtype_of_zero {ι : Type*} [Fintype ι] (S : ι → Prop) [DecidablePred S] (F : ι → R)
    (h : ∀ i, ¬ S i → F i = 0) : ∑ i : {i // S i}, F i.1 = ∑ i, F i := by
  rw [← Finset.sum_subtype (Finset.univ.filter S) (by simp) F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : S i
    · rw [if_pos hi]
    · rw [if_neg hi, h i hi]

end Cancellation
