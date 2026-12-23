/-
Exactness of square-zero matrices over commutative rings.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Exact matrices

A square matrix acting on row vectors is exact when every vector that it sends to zero is the
image of one.  For a matrix with square zero exactness passes to the quotient by a regular
element, descends from a nontrivial algebra over a field to the field, and is not changed by the
cancellation of a summand that carries a contracting homotopy.

## Main declarations

* `FloerLinks.Detection.IsExactMatrix`.
* `FloerLinks.Detection.IsExactMatrix.map_of_regular`: the quotient by a regular element.
* `FloerLinks.Detection.IsExactMatrix.of_map_algebraMap`: descent to a field.
* `FloerLinks.Detection.IsExactMatrix.of_fromBlocks_left`,
  `FloerLinks.Detection.IsExactMatrix.of_fromBlocks_right`: cancellation.
-/

open Matrix

namespace FloerLinks.Detection

variable {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- A matrix is exact when its left kernel is its row image. -/
def IsExactMatrix (M : Matrix σ σ R) : Prop :=
  ∀ x : σ → R, x ᵥ* M = 0 → ∃ y, y ᵥ* M = x

namespace IsExactMatrix

/-- Exactness does not see a renaming of the indices. -/
theorem submatrix_equiv {M : Matrix σ σ R} (hM : IsExactMatrix M) (e : τ ≃ σ) :
    IsExactMatrix (M.submatrix e e) := by
  intro x hx
  have h0 : (x ∘ e.symm) ᵥ* M = 0 := by
    rw [Matrix.submatrix_vecMul_equiv] at hx
    funext i
    simpa using congrFun hx (e.symm i)
  obtain ⟨y, hy⟩ := hM _ h0
  refine ⟨y ∘ e, ?_⟩
  rw [Matrix.submatrix_vecMul_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, hy, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

omit [Fintype τ] in
/-- A change of rings commutes with the product of a row vector and a matrix. -/
theorem map_vecMul {S : Type*} [CommRing S] (φ : R →+* S) (M : Matrix σ τ R) (x : σ → R) :
    φ ∘ (x ᵥ* M) = (φ ∘ x) ᵥ* M.map φ :=
  funext fun i => RingHom.map_vecMul φ M x i

/-- **The quotient by a regular element keeps exactness**: if `φ` is onto and its kernel consists
of the multiples of a regular `u`, the image of an exact matrix of square zero is exact. -/
theorem map_of_regular {S : Type*} [CommRing S] {M : Matrix σ σ R} (hM : IsExactMatrix M)
    (hsq : M * M = 0) (φ : R →+* S) (hφ : Function.Surjective φ) {u : R}
    (hu : ∀ a, u * a = 0 → a = 0) (hker : ∀ a, φ a = 0 ↔ u ∣ a) :
    IsExactMatrix (M.map φ) := by
  intro x hx
  obtain ⟨x', hx'⟩ : ∃ x' : σ → R, φ ∘ x' = x :=
    ⟨fun i => (hφ (x i)).choose, funext fun i => (hφ (x i)).choose_spec⟩
  have hdiv : ∀ i, u ∣ (x' ᵥ* M) i := fun i => (hker _).1 (by
    have h := congrFun (map_vecMul φ M x') i
    rw [hx', hx] at h
    exact h)
  choose z hz using hdiv
  have hzu : x' ᵥ* M = u • z := funext hz
  have hzc : z ᵥ* M = 0 := by
    funext i
    refine hu _ ?_
    have h := congrArg (· ᵥ* M) hzu
    simp only [vecMul_vecMul, hsq, vecMul_zero, smul_vecMul] at h
    exact (congrFun h i).symm
  obtain ⟨w, hw⟩ := hM z hzc
  obtain ⟨y, hy⟩ := hM (x' - u • w) (by rw [sub_vecMul, smul_vecMul, hzu, hw, sub_self])
  refine ⟨φ ∘ y, ?_⟩
  rw [← map_vecMul, hy, ← hx']
  funext i
  simp [(hker u).2 dvd_rfl]

/-- **Exactness descends to a field**: a matrix over a field that becomes exact over a nontrivial
algebra is exact. -/
theorem of_map_algebraMap {K L : Type*} [Field K] [CommRing L] [Nontrivial L] [Algebra K L]
    {M : Matrix σ σ K} (hM : IsExactMatrix (M.map (algebraMap K L))) : IsExactMatrix M := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective K L))
  intro x hx
  obtain ⟨y, hy⟩ := hM (algebraMap K L ∘ x) (by
    rw [← map_vecMul, hx]
    funext i
    simp)
  refine ⟨fun i => r (y i), funext fun j => ?_⟩
  have h := congrArg r (congrFun hy j)
  have hx' : r (algebraMap K L (x j)) = x j := LinearMap.congr_fun hr (x j)
  rw [show ((algebraMap K L ∘ x) j) = algebraMap K L (x j) from rfl, hx'] at h
  rw [← h]
  simp only [vecMul, dotProduct, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A summand with a contracting homotopy is exact. -/
theorem of_homotopy [DecidableEq σ] {B h : Matrix σ σ R} (hh : B * h + h * B = 1) :
    IsExactMatrix B := fun x hx => ⟨x ᵥ* h, by
  have := congrArg (x ᵥ* ·) hh
  simp only [vecMul_add, ← vecMul_vecMul, hx, zero_vecMul, zero_add, vecMul_one] at this
  exact this⟩

variable [DecidableEq τ] {A : Matrix σ σ R} {B h : Matrix τ τ R}

/-- A contractible quotient can be cancelled: the subcomplex is exact with the whole. -/
theorem of_fromBlocks_left {E : Matrix σ τ R} (hh : B * h + h * B = 1)
    (hE : A * E + E * B = 0) (hM : IsExactMatrix (fromBlocks A E 0 B)) : IsExactMatrix A := by
  intro x hx
  have hc : (x ᵥ* E) ᵥ* B = 0 := by
    have := congrArg (x ᵥ* ·) hE
    simp only [vecMul_add, ← vecMul_vecMul, hx, zero_vecMul, zero_add, vecMul_zero] at this
    exact this
  obtain ⟨b, hb⟩ := of_homotopy hh _ hc
  obtain ⟨y, hy⟩ := hM (Sum.elim x (-b)) (by
    rw [vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr, hx, vecMul_zero, add_zero,
      neg_vecMul, hb, add_neg_cancel]
    funext i
    cases i <;> rfl)
  refine ⟨y ∘ Sum.inl, ?_⟩
  have h1 := congrArg (· ∘ Sum.inl) hy
  simpa [vecMul_fromBlocks] using h1

/-- A contractible subcomplex can be cancelled: the quotient is exact with the whole. -/
theorem of_fromBlocks_right {E : Matrix τ σ R} (hh : B * h + h * B = 1)
    (hE : B * E + E * A = 0) (hM : IsExactMatrix (fromBlocks B E 0 A)) : IsExactMatrix A := by
  intro x hx
  obtain ⟨y, hy⟩ := hM (Sum.elim 0 x) (by
    rw [vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr, hx, zero_vecMul, zero_vecMul,
      vecMul_zero, add_zero]
    funext i
    cases i <;> simp)
  rw [vecMul_fromBlocks, Sum.elim_eq_iff, vecMul_zero, add_zero] at hy
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨b, hb⟩ := of_homotopy hh _ h1
  refine ⟨y ∘ Sum.inr - b ᵥ* E, ?_⟩
  have h3 := congrArg (b ᵥ* ·) (eq_neg_of_add_eq_zero_left hE)
  simp only [← vecMul_vecMul, hb, vecMul_neg] at h3
  rw [sub_vecMul, ← h2, h3, add_comm, sub_eq_add_neg]

end IsExactMatrix

end FloerLinks.Detection
