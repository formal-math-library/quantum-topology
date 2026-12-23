import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bases, matrices and exact sequences of modules

For a finite family `e` in a module over a ring `A`, the family is a basis if and only if the map
`Fintype.linearCombination A e` is bijective. In this form we show how bases behave in short exact
sequences, that the rank of the matrix of a linear map at a point of the ring does not depend on the
bases, and that linearly independent rows can be extended to an invertible matrix by standard ones.

## Main results

* `bijective_linearCombination_of_exact`: bases of extensions.
* `bijective_linearCombination_kernel`: bases of kernels.
* `rank_map_matrix_le`: the rank at a point of the ring.
* `exists_det_sumElim_ne_zero`: extension of linearly independent rows by standard ones.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

section Module

variable {A M₁ M₂ M₃ I K Q : Type*} [Ring A] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module A M₁] [Module A M₂] [Module A M₃] [Fintype I] [Fintype K] [Fintype Q]

/-- Linear combinations of the linear combinations given by the rows of a matrix. -/
theorem linearCombination_vecMul (t : I → M₁) (M : Matrix K I A) (c : K → A) :
    Fintype.linearCombination A t (Matrix.vecMul c M) =
      Fintype.linearCombination A (fun a ↦ Fintype.linearCombination A t (M a)) c := by
  simp only [Fintype.linearCombination_apply, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- The rows of the identity matrix give the members of the family. -/
theorem linearCombination_one [DecidableEq I] (t : I → M₁) (i : I) :
    Fintype.linearCombination A t ((1 : Matrix I I A) i) = t i := by
  have h : (1 : Matrix I I A) i = Pi.single i 1 := funext fun j ↦ Matrix.one_eq_pi_single
  rw [h, Fintype.linearCombination_apply_single, one_smul]

/-- Linear combinations of the members of two families. -/
theorem linearCombination_sumElim (s : K → M₁) (t : Q → M₁) (x : K → A) (y : Q → A) :
    Fintype.linearCombination A (Sum.elim s t) (Sum.elim x y) =
      Fintype.linearCombination A s x + Fintype.linearCombination A t y := by
  simp [Fintype.linearCombination_apply]

/-- Linear maps preserve linear combinations. -/
theorem map_linearCombination (f : M₁ →ₗ[A] M₂) (s : I → M₁) (x : I → A) :
    f (Fintype.linearCombination A s x) = Fintype.linearCombination A (fun i ↦ f (s i)) x := by
  simp [Fintype.linearCombination_apply]

variable {φ : M₁ →ₗ[A] M₂} {ψ : M₂ →ₗ[A] M₃}

/-- Bases of the ends of a short exact sequence give a basis of the module in the middle. -/
theorem bijective_linearCombination_of_exact (hφ : Function.Injective φ) (h : Function.Exact φ ψ)
    {a : K → M₁} {b : Q → M₂} (h₁ : Function.Bijective (Fintype.linearCombination A a))
    (h₃ : Function.Bijective (Fintype.linearCombination A fun i ↦ ψ (b i))) :
    Function.Bijective (Fintype.linearCombination A (Sum.elim (fun i ↦ φ (a i)) b)) := by
  have key (x : K → A) (y : Q → A) :
      Fintype.linearCombination A (Sum.elim (fun i ↦ φ (a i)) b) (Sum.elim x y) =
        φ (Fintype.linearCombination A a x) + Fintype.linearCombination A b y := by
    rw [linearCombination_sumElim, map_linearCombination]
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨⟨x, y⟩, rfl⟩ := (Equiv.sumArrowEquivProdArrow K Q A).symm.surjective c
    change Fintype.linearCombination A _ (Sum.elim x y) = 0 at hc
    change Sum.elim x y = 0
    rw [key] at hc
    have h₄ := congrArg ψ hc
    rw [map_add, h.apply_apply_eq_zero, zero_add, map_linearCombination, map_zero] at h₄
    obtain rfl := (map_eq_zero_iff _ h₃.1).1 h₄
    rw [map_zero, add_zero, map_eq_zero_iff _ hφ, map_eq_zero_iff _ h₁.1] at hc
    exact hc ▸ Sum.elim_zero_zero
  · obtain ⟨y, hy⟩ := h₃.2 (ψ x)
    obtain ⟨z, hz⟩ := (h (x - Fintype.linearCombination A b y)).1 (by
      rw [map_sub, map_linearCombination, hy, sub_self])
    obtain ⟨x', rfl⟩ := h₁.2 z
    exact ⟨Sum.elim x' y, by rw [key, hz, sub_add_cancel]⟩

/-- If the images of a part of a basis are linearly independent, the rest of the basis gives a basis
of the kernel. -/
theorem bijective_linearCombination_kernel (hφ : Function.Injective φ) (h : ∀ x, ψ (φ x) = 0)
    {s : K → M₂} {t : Q → M₂} (h₂ : Function.Bijective (Fintype.linearCombination A (Sum.elim s t)))
    (h₃ : Function.Injective (Fintype.linearCombination A fun k ↦ ψ (s k))) {a : Q → M₁}
    {B : Matrix Q K A} (ha : ∀ q, φ (a q) = Fintype.linearCombination A s (B q) + t q) :
    Function.Bijective (Fintype.linearCombination A a) := by
  have h₄ (y : Q → A) : φ (Fintype.linearCombination A a y) =
      Fintype.linearCombination A (Sum.elim s t) (Sum.elim (Matrix.vecMul y B) y) := by
    rw [linearCombination_sumElim, linearCombination_vecMul, map_linearCombination]
    simp only [ha, Fintype.linearCombination_apply, smul_add, Finset.sum_add_distrib]
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun x ↦ ?_⟩
  · have h₅ := (map_eq_zero_iff _ h₂.1).1 ((h₄ y).symm.trans ((congrArg φ hy).trans (map_zero φ)))
    exact funext fun q ↦ congrFun h₅ (.inr q)
  · obtain ⟨z, hz⟩ := h₂.2 (φ x)
    obtain ⟨⟨k, y⟩, rfl⟩ := (Equiv.sumArrowEquivProdArrow K Q A).symm.surjective z
    change Fintype.linearCombination A _ (Sum.elim k y) = _ at hz
    have h₅ := (congrArg ψ hz).trans (h x)
    have h₆ := (congrArg ψ (h₄ y)).symm.trans (h _)
    rw [linearCombination_sumElim, map_add, map_linearCombination] at h₅ h₆
    have h₇ := h₃ (add_right_cancel (h₅.trans h₆.symm))
    exact ⟨y, hφ ((h₄ y).trans (h₇ ▸ hz))⟩

/-- If linear combinations `B k` of a family map to a basis, the matrix `B` has linearly independent
rows at every point of the ring. -/
theorem linearIndependent_map_of_basis {κ : Type*} [Field κ] (ev : A →+* κ) (φ : M₁ →ₗ[A] M₂)
    {t : I → M₁} {e : K → M₂} (he : Function.Bijective (Fintype.linearCombination A e))
    {B : Matrix K I A} (hB : ∀ k, φ (Fintype.linearCombination A t (B k)) = e k) :
    LinearIndependent κ (B.map ev) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : Matrix I K A, ∀ i, Fintype.linearCombination A e (N i) = φ (t i) :=
    Classical.skolem.1 fun i ↦ he.2 (φ (t i))
  have h : B * N = 1 := funext fun k ↦ he.1 <| by
    rw [Matrix.mul_apply_eq_vecMul, linearCombination_vecMul, linearCombination_one]
    simp only [hN, ← map_linearCombination, hB]
  have h₁ : B.map ev * N.map ev = 1 := by
    rw [← Matrix.map_mul, h]
    simp
  exact Matrix.vecMul_injective_iff.1 (Function.LeftInverse.injective
    (g := fun x ↦ Matrix.vecMul x (N.map ev)) fun x ↦
      (Matrix.vecMul_vecMul x (B.map ev) _).trans (h₁ ▸ Matrix.vecMul_one x))

/-- The rank of the matrix of a linear map at a point of the ring does not depend on the bases. -/
theorem rank_map_matrix_le {κ I' K' : Type*} [Fintype K'] [Field κ] (ev : A →+* κ)
    (φ : M₁ →ₗ[A] M₂) {e : I → M₁} {e' : I' → M₁} {t : K → M₂} {t' : K' → M₂}
    (he : Function.Surjective (Fintype.linearCombination A e))
    (ht' : Function.Bijective (Fintype.linearCombination A t')) {M : Matrix I K A}
    {M' : Matrix I' K' A} (hM : ∀ a, φ (e a) = Fintype.linearCombination A t (M a))
    (hM' : ∀ a, φ (e' a) = Fintype.linearCombination A t' (M' a)) :
    (M'.map ev).rank ≤ (M.map ev).rank := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix I' I A, ∀ a, Fintype.linearCombination A e (P a) = e' a :=
    Classical.skolem.1 fun a ↦ he (e' a)
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix K K' A, ∀ j, Fintype.linearCombination A t' (Q j) = t j :=
    Classical.skolem.1 fun j ↦ ht'.2 (t j)
  have h : M' = P * M * Q := funext fun a ↦ ht'.1 <| by
    simp only [Matrix.mul_apply_eq_vecMul, linearCombination_vecMul, hQ, ← hM, ← hM', ← hP]
    exact map_linearCombination φ e (P a)
  rw [h, Matrix.map_mul, Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Module

section Matrix

/-- Linearly independent rows can be extended to an invertible matrix by standard ones. -/
theorem exists_det_sumElim_ne_zero {κ K J : Type*} [Field κ] [Finite K] [Fintype J] [DecidableEq J]
    {x : K → J → κ} (hx : LinearIndependent κ x) :
    ∃ (q : ℕ) (c : Fin q → J) (σ : J ≃ K ⊕ Fin q),
      (Matrix.of fun j ↦ Sum.elim x (fun k ↦ Pi.single (c k) 1) (σ j)).det ≠ 0 := by
  let N := Submodule.span κ (Set.range x)
  obtain ⟨Q, c, -, hc, hc'⟩ := exists_linearIndependent' κ fun j : J ↦ N.mkQ (Pi.single j (1 : κ))
  have : Finite Q := hc'.finite
  let c' : Fin (Nat.card Q) → J := fun k ↦ c ((Finite.equivFin Q).symm k)
  have h₁ : LinearIndependent κ (Sum.elim x fun k ↦ Pi.single (c' k) 1) :=
    LinearIndependent.sumElim_of_quotient (M' := N)
      (f := fun k ↦ ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩) (.of_comp N.subtype hx) _
      (hc'.comp _ (Finite.equivFin Q).symm.injective)
  have h₂ : ⊤ ≤ Submodule.span κ (Set.range (Sum.elim x fun k ↦ Pi.single (c' k) 1)) := by
    rw [Set.Sum.elim_range, Submodule.span_union, top_le_iff, ← Submodule.map_mkQ_eq_top,
      Submodule.map_span, ← Set.range_comp]
    refine Eq.trans ?_ (hc.trans ?_)
    · exact congrArg _ ((Finite.equivFin Q).symm.surjective.range_comp fun k ↦
        N.mkQ (Pi.single (c k) (1 : κ)))
    · rw [show (fun j : J ↦ N.mkQ (Pi.single j (1 : κ))) = N.mkQ ∘ Pi.basisFun κ J from
        funext fun j ↦ by simp, Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq,
        Submodule.map_top, Submodule.range_mkQ]
  let σ := (Pi.basisFun κ J).indexEquiv (Module.Basis.mk h₁ h₂)
  exact ⟨_, c', σ, ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (h₁.comp σ σ.injective))).ne_zero⟩

/-- If a matrix of rank at most `Fintype.card Q` contains the standard rows with indices in `Q`, its
other columns are zero. -/
theorem apply_inr_eq_zero_of_rank_le {κ I Q P : Type*} [Field κ] [Finite I] [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P] {N : Matrix I (Q ⊕ P) κ} (c : Q → I)
    (hc : ∀ k, N (c k) = Pi.single (.inl k) 1) (h : N.rank ≤ Fintype.card Q) (i : I) (p : P) :
    N i (.inr p) = 0 := by
  let s : Q → Q ⊕ P → κ := fun k ↦ Pi.single (.inl k) 1
  have hs : LinearIndependent κ s :=
    (Pi.linearIndependent_single_one (Q ⊕ P) κ).comp Sum.inl Sum.inl_injective
  have h₁ : Submodule.span κ (Set.range s) = Submodule.span κ (Set.range N) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨c k, hc k⟩
    · rw [finrank_span_eq_card hs]
      exact N.rank_eq_finrank_span_row ▸ h
  have h₂ : Submodule.span κ (Set.range s) ≤ LinearMap.ker (LinearMap.proj (.inr p)) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp [s]
  exact h₂ (h₁ ▸ Submodule.subset_span ⟨i, rfl⟩)

/-- A matrix whose determinant, after a reindexing of the rows, is a unit has an inverse. -/
theorem exists_mul_eq_one_of_isUnit_det {A I J : Type*} [CommRing A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {D : Matrix I J A} (σ : J ≃ I)
    (h : IsUnit (D.submatrix σ id).det) : ∃ N : Matrix J I A, D * N = 1 ∧ N * D = 1 := by
  refine ⟨(D.submatrix σ id)⁻¹.submatrix id σ.symm, ?_, ?_⟩
  · have h₁ := congrArg (Matrix.submatrix · σ.symm σ.symm) (Matrix.mul_nonsing_inv _ h)
    rwa [Matrix.submatrix_one_equiv, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_submatrix, σ.self_comp_symm] at h₁
  · have h₁ := Matrix.nonsing_inv_mul _ h
    rwa [← Matrix.submatrix_id_id (_ * _), ← Matrix.submatrix_mul_equiv _ _ _ σ.symm _,
      Matrix.submatrix_submatrix, σ.self_comp_symm] at h₁

end Matrix

end ComparisonTheorems.GeometricCanonicalBasis
