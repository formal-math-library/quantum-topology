/-
Derivations along a matrix representation whose traces vanish.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Derivations along a matrix representation

A derivation `e` along a representation `R` of a monoid by matrices satisfies
`e (u * v) = e u * R v + R u * e v`, as the derivative of a family of representations does.  If some
matrices `R u` span all matrices and the traces of `e` vanish on the products of up to three such
elements `u`, then `e` is the commutator with a matrix.

## Main results

* `FurtherTheory.Faithful.exists_eq_mul_sub_mul`: derivations of the algebra of matrices are inner.
* `FurtherTheory.Faithful.exists_eq_mul_sub_mul_of_trace`: derivations along a representation.
-/

open Matrix Module

namespace FurtherTheory.Faithful

variable {K ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Derivations of the algebra of matrices are inner.** -/
theorem exists_eq_mul_sub_mul [CommRing K] (D : Matrix ι ι K →ₗ[K] Matrix ι ι K)
    (hD : ∀ A B, D (A * B) = D A * B + A * D B) : ∃ X, ∀ A, D A = X * A - A * X := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨o⟩⟩
  · exact ⟨0, fun A => Subsingleton.elim _ _⟩
  refine ⟨∑ i, D (single i o 1) * single o i 1, fun A => ?_⟩
  have h1 : ∀ i, A * single i o 1 = ∑ k, A k i • single k o (1 : K) := fun i => by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  have h2 : ∀ k, single o k 1 * A = ∑ i, A k i • single o i (1 : K) := fun k => by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  have h3 : ∑ i, D (A * single i o 1) * single o i 1 =
      (∑ i, D (single i o 1) * single o i 1) * A := by
    simp only [h1, map_sum, map_smul, Finset.sum_mul, mul_assoc, h2, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm]
    exact Finset.sum_comm
  have h4 : ∑ i, single i o (1 : K) * single o i 1 = 1 := by
    ext a b
    simp [Matrix.sum_apply, single_apply, one_apply, ite_and]
  rw [← h3]
  simp only [hD, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h4, mul_one,
    add_sub_cancel_right]

/-- **A derivation along a representation is inner** when its traces vanish on the products of up to
three elements of a set that spans the matrices. -/
theorem exists_eq_mul_sub_mul_of_trace [Field K] {G : Type*} [Monoid G] {R : G →* Matrix ι ι K}
    {e : G → Matrix ι ι K} (he : ∀ u v, e (u * v) = e u * R v + R u * e v) {T : Set G}
    (hT : Submodule.span K (R '' T) = ⊤) (h2 : ∀ u ∈ T, ∀ v ∈ T, (e (u * v)).trace = 0)
    (h3 : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, (e (u * v * w)).trace = 0) :
    ∃ X, ∀ u ∈ T, e u = X * R u - R u * X := by
  let b := Basis.ofSpan hT.ge
  have hb : ∀ i, ∃ u ∈ T, R u = b i := fun i => Basis.ofSpan_subset hT.ge ⟨i, rfl⟩
  choose t htT htb using hb
  let D := b.constr K fun i => e (t i)
  have hDb : ∀ i, D (b i) = e (t i) := fun i => b.constr_basis K _ i
  have hext : ∀ {L L' : Matrix ι ι K →ₗ[K] K}, (∀ w ∈ T, L (R w) = L' (R w)) → L = L' := fun h =>
    LinearMap.ext_on hT (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)
  -- the linear map takes the value at an element to the derivation there
  have key : ∀ u, (∀ w ∈ T, (e (u * w)).trace = 0) → D (R u) = e u := fun u hu => by
    have h4 : ∀ w ∈ T, ∀ A, (D A * R w).trace + (A * e w).trace = 0 := fun w hw A => by
      have h5 := b.ext (f₁ := traceLinearMap ι K K ∘ₗ (LinearMap.mulRight K (R w) ∘ₗ D +
        LinearMap.mulRight K (e w))) (f₂ := 0) fun i => by
          have h6 := h2 (t i) (htT i) w hw
          rw [he, htb] at h6
          simpa [hDb] using h6
      simpa using LinearMap.congr_fun h5 A
    refine ext_iff_trace_mul_right.2 fun B => ?_
    have h5 := hext (L := traceLinearMap ι K K ∘ₗ LinearMap.mulLeft K (D (R u)))
      (L' := traceLinearMap ι K K ∘ₗ LinearMap.mulLeft K (e u)) fun w hw => by
        have h6 := hu w hw
        rw [he, trace_add] at h6
        exact (eq_neg_of_add_eq_zero_left (h4 w hw (R u))).trans
          (eq_neg_of_add_eq_zero_left h6).symm
    exact LinearMap.congr_fun h5 B
  have h4 : ∀ A j, D (A * b j) = D A * b j + A * D (b j) := fun A j => by
    refine LinearMap.congr_fun (b.ext (f₁ := D ∘ₗ LinearMap.mulRight K (b j))
      (f₂ := LinearMap.mulRight K (b j) ∘ₗ D + LinearMap.mulRight K (D (b j))) fun i => ?_) A
    have h5 := key (t i * t j) fun w hw => h3 _ (htT i) _ (htT j) w hw
    rw [he, map_mul] at h5
    simpa [hDb, htb] using h5
  obtain ⟨X, hX⟩ := exists_eq_mul_sub_mul D fun A => LinearMap.congr_fun
    (b.ext (f₁ := D ∘ₗ LinearMap.mulLeft K A)
      (f₂ := LinearMap.mulLeft K (D A) + LinearMap.mulLeft K A ∘ₗ D) fun j => h4 A j)
  exact ⟨X, fun u hu => (key u fun w hw => h2 u hu w hw).symm.trans (hX (R u))⟩

end FurtherTheory.Faithful
