import Mathlib.Algebra.Algebra.Epi
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.Ideal.Pure

/-!
# Weakly étale algebras over fields

A weakly étale algebra over a field is von Neumann regular. If it has no non-trivial idempotents and
the field is separably closed, then it is the field itself.

## Main results

* `WeaklyEtale.flat_of_flat`: an algebra over a weakly étale `A`-algebra `B` that is flat over `A`
  is flat over `B`.
* `WeaklyEtale.bijective_of_isEpi`: a faithfully flat epimorphism of rings is an isomorphism.
* `WeaklyEtale.bijective_of_forall_isIdempotentElem`: a separably closed field has no weakly étale
  algebras without non-trivial idempotents.
-/

universe u

open TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis.WeaklyEtale

/-- An algebra over a weakly étale `A`-algebra `B` that is flat over `A` is flat over `B`. -/
theorem flat_of_flat (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] [Algebra.WeaklyEtale A B] [Module.Flat A C] :
    Module.Flat B C := by
  have h₁ : (algebraMap B (B ⊗[A] C)).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have h₂ := (Algebra.WeaklyEtale.flat_lmul' A B).mapOfCompatibleSMul B C
  have h₃ : (Algebra.TensorProduct.lid B C : B ⊗[B] C →+* C).Flat :=
    .of_bijective (Algebra.TensorProduct.lid B C).bijective
  have := (h₁.comp h₂).comp h₃
  rw [← RingHom.flat_algebraMap_iff]
  convert this
  ext b
  simp [Algebra.algebraMap_eq_smul_one]

/-- A faithfully flat epimorphism of rings is an isomorphism. -/
theorem bijective_of_isEpi (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [Algebra.IsEpi A B] : Function.Bijective (algebraMap A B) := by
  refine Module.FaithfullyFlat.bijective_of_tensorProduct (S := B) ⟨?_, fun x => ?_⟩
  · exact Function.LeftInverse.injective (g := Algebra.TensorProduct.lmul' A (S := B))
      fun b => by simp
  · induction x with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | tmul a b =>
      refine ⟨a * b, ?_⟩
      have := (Algebra.isEpi_iff_forall_one_tmul_eq A B).1 ‹_› b
      rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, this]
      simp

section Regular

variable (k F : Type u) [Field k] [CommRing F] [Algebra k F] [Algebra.WeaklyEtale k F]

include k

/-- A weakly étale algebra over a field is von Neumann regular. -/
theorem exists_mul_mul_eq (x : F) : ∃ z, x * (x * z) = x := by
  have : (Ideal.span {x}).Pure := flat_of_flat k F _
  obtain ⟨y, hy, h⟩ := Ideal.exists_eq_mul_of_pure (Ideal.mem_span_singleton_self x)
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨z, by rw [mul_comm x z]; exact h.symm⟩

/-- A weakly étale algebra over a field is reduced. -/
theorem isReduced : IsReduced F := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun x hx => ?_
  obtain ⟨z, hz⟩ := exists_mul_mul_eq k F x
  rw [← hz, ← mul_assoc, ← sq, hx, zero_mul]

/-- A weakly étale algebra over a field without non-trivial idempotents is a field. -/
theorem isField [Nontrivial F] (h : ∀ e : F, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField F where
  exists_pair_ne := exists_pair_ne F
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    obtain ⟨z, hz⟩ := exists_mul_mul_eq k F x
    refine ⟨z, (h (x * z) ?_).resolve_left fun h0 => hx ?_⟩
    · rw [IsIdempotentElem, ← mul_assoc, mul_comm (x * z) x, hz]
    · rw [← hz, h0, mul_zero]

end Regular

section Field

variable (k F : Type u) [Field k] [Field F] [Algebra k F]

/-- If some non-zero element of `F ⊗ F` has the same product with `x ⊗ 1` and `1 ⊗ x`, then `x` is
algebraic over `k`. -/
theorem isIntegral_of_tmul_mul_eq {x : F} {f : F ⊗[k] F} (hf : f ≠ 0)
    (h : (x ⊗ₜ 1) * f = (1 ⊗ₜ x) * f) : IsIntegral k x := by
  classical
  let b := Module.Basis.ofVectorSpace k F
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := F) b
  have he (u v : F) i : e (u ⊗ₜ v) i = b.repr u i • v :=
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply _ _ _ _
  have hmul (g : F ⊗[k] F) i : e (1 ⊗ₜ x * g) i = x * e g i := by
    induction g with
    | zero => simp
    | add g g' hg hg' => simp only [mul_add, map_add, Finsupp.add_apply, hg, hg']
    | tmul u v => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he, he, mul_smul_comm]
  have hmem i : e (x ⊗ₜ 1 * f) i ∈ Submodule.span k (Set.range (e f)) := by
    have hf' : f = ∑ j ∈ (e f).support, b j ⊗ₜ e f j := by
      rw [← Finsupp.sum, ← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, e.symm_apply_apply]
    rw [congr_arg (x ⊗ₜ 1 * ·) hf', Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine isIntegral_of_smul_mem_submodule (Submodule.span k (Set.range (e f))) ?_ ?_ x ?_
  · intro h0
    refine hf (e.injective (Finsupp.ext fun i => ?_))
    rw [map_zero]
    exact (Submodule.span_eq_bot.1 h0) _ ⟨i, rfl⟩
  · exact Submodule.fg_span (Finsupp.finite_range _)
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨i, rfl⟩ := hn
      rw [smul_eq_mul, ← hmul, ← h]
      exact hmem i
    | zero => simp
    | add m n _ _ hm hn => rw [smul_add]; exact add_mem hm hn
    | smul a m _ hm => rw [smul_comm]; exact Submodule.smul_mem _ _ hm

variable [Algebra.WeaklyEtale k F]

/-- A weakly étale field extension is algebraic. -/
theorem isAlgebraic : Algebra.IsAlgebraic k F where
  isAlgebraic x := by
    rw [isAlgebraic_iff_isIntegral]
    obtain ⟨z, hz⟩ := exists_mul_mul_eq F (F ⊗[k] F) (x ⊗ₜ 1 - 1 ⊗ₜ x)
    refine isIntegral_of_tmul_mul_eq k F (f := 1 - (x ⊗ₜ 1 - 1 ⊗ₜ x) * z) (fun h => ?_) ?_
    · simpa using congr(Algebra.TensorProduct.lmul' k $h)
    · rw [← sub_eq_zero, ← sub_mul, mul_sub, mul_one, hz, sub_self]

/-- A separably closed field has no non-trivial weakly étale field extensions. -/
theorem bijective_of_isSepClosed [IsSepClosed k] : Function.Bijective (algebraMap k F) := by
  have := isAlgebraic k F
  have := isReduced F (F ⊗[k] F)
  have : Algebra.IsEpi k F := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro x
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem k (ringExpChar k) x
    have : ExpChar (F ⊗[k] F) (ringExpChar k) :=
      expChar_of_injective_algebraMap (algebraMap k (F ⊗[k] F)).injective _
    rw [← sub_eq_zero]
    refine eq_zero_of_pow_eq_zero (n := ringExpChar k ^ n) ?_
    rw [sub_pow_expChar_pow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      one_pow, ← ha, Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  exact bijective_of_isEpi k F

end Field

/-- A separably closed field has no non-trivial weakly étale algebras without non-trivial
idempotents. -/
theorem bijective_of_forall_isIdempotentElem (k F : Type u) [Field k] [CommRing F] [Algebra k F]
    [Algebra.WeaklyEtale k F] [IsSepClosed k] [Nontrivial F]
    (h : ∀ e : F, IsIdempotentElem e → e = 0 ∨ e = 1) : Function.Bijective (algebraMap k F) := by
  let := (isField k F h).toField
  exact bijective_of_isSepClosed k F

end ComparisonTheorems.GeometricCanonicalBasis.WeaklyEtale
