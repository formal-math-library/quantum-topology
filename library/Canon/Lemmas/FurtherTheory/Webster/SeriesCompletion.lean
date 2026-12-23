import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Completions of free modules over Laurent polynomials

Let `K` be an algebra over `ℤ[T, T⁻¹]` whose elements are given by their coefficients, all families
of integers that vanish for small exponents of `T⁻¹`, those of a Laurent polynomial being its own.
For a free module `V` of finite rank the tensor product `K ⊗ V` is the completion of `V` for the
filtration by the powers of `T⁻¹` on the lattice of a basis.

## Main results

* `FurtherTheory.WebsterCompletion.exists_filtration`
* `FurtherTheory.WebsterCompletion.existsUnique_action_baseChange`
-/

open scoped LaurentPolynomial TensorProduct

namespace FurtherTheory.WebsterCompletion

/-- The action of a ring on a module extends in exactly one way to an extension of scalars. -/
theorem existsUnique_action_baseChange {R A M U : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Ring U] (ρ₀ : U →+* Module.End R M) :
    ∃! ρ : U →+* Module.End A (A ⊗[R] M), ∀ a v, ρ a (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] ρ₀ a v :=
  ⟨(Module.End.baseChangeHom R A M).toRingHom.comp ρ₀, fun _ _ => rfl, fun _ h =>
    RingHom.ext fun a => TensorProduct.AlgebraTensorModule.curry_injective <|
      LinearMap.ext_ring <| LinearMap.ext fun v => h a v⟩

variable {K : Type*} [CommRing K] [Algebra ℤ[T;T⁻¹] K] (c : K →+ (ℤ → ℤ))
  {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] {ι : Type*} [Finite ι]

/-- The tensor product of a free module of finite rank with a ring of series in `T⁻¹` is the
completion of the module: there is a filtration which induces on the module that by powers of
`T⁻¹`, for which the module is dense and every sequence whose steps tend to zero has exactly one
limit. -/
theorem exists_filtration (hinj : Function.Injective c)
    (hc : ∀ (p : ℤ[T;T⁻¹]) j, c (algebraMap ℤ[T;T⁻¹] K p) j = p.coeff (-j))
    (hmul : ∀ f j, c (algebraMap ℤ[T;T⁻¹] K (LaurentPolynomial.T (-1)) * f) (j + 1) = c f j)
    (hbdd : ∀ f, ∃ m, ∀ j < m, c f j = 0)
    (hsurj : ∀ (g : ℤ → ℤ) (m : ℤ), (∀ j < m, g j = 0) → ∃ f, c f = g)
    (b : Module.Basis ι ℤ[T;T⁻¹] V) :
    ∃ U : ℕ → AddSubgroup (K ⊗[ℤ[T;T⁻¹]] V),
      (∀ N v, (1 : K) ⊗ₜ[ℤ[T;T⁻¹]] v ∈ U N ↔
        ∀ i, ∀ j < (N : ℤ), (b.repr v i).coeff (-j) = 0) ∧
      (∀ N x, algebraMap ℤ[T;T⁻¹] K (LaurentPolynomial.T (-1)) • x ∈ U (N + 1) ↔ x ∈ U N) ∧
      (∀ N x, ∃ v, x - (1 : K) ⊗ₜ[ℤ[T;T⁻¹]] v ∈ U N) ∧
      ∀ x : ℕ → K ⊗[ℤ[T;T⁻¹]] V, (∀ N, x (N + 1) - x N ∈ U N) → ∃! y, ∀ N, y - x N ∈ U N := by
  classical
  have := Fintype.ofFinite ι
  let B := b.baseChange K
  let U : ℕ → AddSubgroup (K ⊗[ℤ[T;T⁻¹]] V) := fun N =>
    { carrier := {x | ∀ i, ∀ j < (N : ℤ), c (B.repr x i) j = 0}
      zero_mem' := fun i j _ => by simp
      add_mem' := fun hx hy i j hj => by simp [hx i j hj, hy i j hj]
      neg_mem' := fun hx i j hj => by simp [hx i j hj] }
  have hU : ∀ N x, x ∈ U N ↔ ∀ i, ∀ j < (N : ℤ), c (B.repr x i) j = 0 := fun _ _ => Iff.rfl
  have hone : ∀ v i, B.repr ((1 : K) ⊗ₜ[ℤ[T;T⁻¹]] v) i = algebraMap ℤ[T;T⁻¹] K (b.repr v i) :=
    fun v i => by simp [B, Module.Basis.baseChange_repr_tmul, Algebra.algebraMap_eq_smul_one]
  refine ⟨U, fun N v => ?_, fun N x => ?_, fun N x => ?_, fun x hx => ?_⟩
  · simp only [hU, hone, hc]
  · simp only [hU, map_smul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    refine forall_congr' fun i => ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · rw [← hmul]
      exact h _ (by omega)
    · rw [← sub_add_cancel j 1, hmul]
      exact h _ (by omega)
  · have hp : ∀ i, ∃ p : ℤ[T;T⁻¹], ∀ j < (N : ℤ), p.coeff (-j) = c (B.repr x i) j := fun i => by
      obtain ⟨m, hm⟩ := hbdd (B.repr x i)
      refine ⟨∑ k ∈ Finset.Ico m N, AddMonoidAlgebra.single (-k) (c (B.repr x i) k),
        fun j hj => ?_⟩
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
        Finsupp.single_apply, neg_inj, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact (hm j (lt_of_not_ge fun h' => h (Finset.mem_Ico.2 ⟨h', hj⟩))).symm
    choose p hp using hp
    refine ⟨∑ i, p i • b i, fun i j hj => ?_⟩
    rw [map_sub, Finsupp.sub_apply, hone, map_sub, Pi.sub_apply, hc, Module.Basis.repr_sum_self,
      hp i j hj, sub_self]
  · have hstep : ∀ (i) (j : ℤ) (N : ℕ), j < N → ∀ M, N ≤ M →
        c (B.repr (x M) i) j = c (B.repr (x N) i) j := fun i j N hj M hM => by
      induction M, hM using Nat.le_induction with
      | base => rfl
      | succ M hM ih =>
        have := (hU _ _).1 (hx M) i j (by omega)
        rw [map_sub, Finsupp.sub_apply, map_sub, Pi.sub_apply, sub_eq_zero] at this
        rw [this, ih]
    have hf : ∀ i, ∃ f, c f = fun j => c (B.repr (x (j + 1).toNat) i) j := fun i => by
      obtain ⟨m, hm⟩ := hbdd (B.repr (x 0) i)
      refine hsurj _ (min m 0) fun j hj => ?_
      rw [show (j + 1).toNat = 0 by omega]
      exact hm j (by omega)
    choose f hf using hf
    have hy : ∀ i, B.repr (∑ i, f i • B i) i = f i := fun i => by rw [Module.Basis.repr_sum_self]
    refine ⟨∑ i, f i • B i, fun N i j hj => ?_, fun z hz => ?_⟩
    · rw [map_sub, Finsupp.sub_apply, hy, map_sub, Pi.sub_apply, hf, sub_eq_zero]
      exact (hstep i j _ (by omega) N (by omega)).symm
    · refine B.ext_elem fun i => hinj (funext fun j => ?_)
      have := hz (j + 1).toNat i j (by omega)
      rw [map_sub, Finsupp.sub_apply, map_sub, Pi.sub_apply, sub_eq_zero] at this
      rw [hy, hf, this]

end FurtherTheory.WebsterCompletion
