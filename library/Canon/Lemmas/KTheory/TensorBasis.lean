/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Tensor products of Hilbert spaces from bases

A Hilbert space with a basis indexed by pairs of elements of bases of two others is their tensor
product: there is a bilinear map to it that multiplies inner products and has dense span.

## Main results

* `KTheory.exists_tensor_of_hilbertBasis`: this tensor product.
* `KTheory.exists_tensor_absorbing`: a Hilbert space that absorbs a given one.
-/

open Set

noncomputable section

namespace KTheory

variable {E₁ E₂ E : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A Hilbert space with a basis of pairs is a tensor product.** -/
theorem exists_tensor_of_hilbertBasis {ι₁ ι₂ ι : Type*} (b₁ : HilbertBasis ι₁ ℂ E₁)
    (b₂ : HilbertBasis ι₂ ℂ E₂) (b : HilbertBasis ι ℂ E) (e : ι ≃ ι₁ × ι₂) :
    ∃ T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E,
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤ := by
  classical
  have h₁ (v : E₁) : Summable fun i => ‖b₁.repr v i‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp (b₁.repr v)).summable (by norm_num)
  have h₂ (w : E₂) : Summable fun i => ‖b₂.repr w i‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp (b₂.repr w)).summable (by norm_num)
  have hmem : ∀ v w, Memℓp (fun k => b₁.repr v (e k).1 * b₂.repr w (e k).2) 2 := fun v w => by
    refine memℓp_gen ?_
    simpa [norm_mul, mul_pow, Function.comp_def] using
      ((h₁ v).mul_of_nonneg (h₂ w) (fun i => by positivity) fun i => by positivity).comp_injective
        e.injective
  let T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E := LinearMap.mk₂ ℂ
    (fun v w => b.repr.symm ⟨fun k => b₁.repr v (e k).1 * b₂.repr w (e k).2, hmem v w⟩)
    (fun v v' w => by
      rw [← map_add]
      exact congrArg b.repr.symm (lp.ext (funext fun k => by
        simp only [map_add, lp.coeFn_add, Pi.add_apply]; ring)))
    (fun c v w => by
      rw [← map_smul]
      exact congrArg b.repr.symm (lp.ext (funext fun k => by simp [mul_assoc])))
    (fun v w w' => by
      rw [← map_add]
      exact congrArg b.repr.symm (lp.ext (funext fun k => by
        simp only [map_add, lp.coeFn_add, Pi.add_apply]; ring)))
    (fun c v w => by
      rw [← map_smul]
      exact congrArg b.repr.symm (lp.ext (funext fun k => by simp [mul_left_comm])))
  refine ⟨T, fun v v' w w' => ?_, ?_⟩
  · have hn₁ : ∀ x y : lp (fun _ : ι₁ => ℂ) 2, Summable fun i => ‖inner ℂ (x i) (y i)‖ :=
      fun x y => summable_norm_iff.2 (lp.summable_inner x y)
    have hn₂ : ∀ x y : lp (fun _ : ι₂ => ℂ) 2, Summable fun i => ‖inner ℂ (x i) (y i)‖ :=
      fun x y => summable_norm_iff.2 (lp.summable_inner x y)
    have hprod := tsum_mul_tsum_of_summable_norm (hn₁ (b₁.repr v) (b₁.repr v'))
      (hn₂ (b₂.repr w) (b₂.repr w'))
    rw [← lp.inner_eq_tsum, ← lp.inner_eq_tsum, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map] at hprod
    rw [hprod, ← e.tsum_eq]
    simp only [T, LinearMap.mk₂_apply]
    rw [LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    simp only [RCLike.inner_apply, map_mul]
    ring
  · refine le_antisymm le_top (b.dense_span.ge.trans (Submodule.topologicalClosure_mono
      (Submodule.span_mono ?_)))
    rintro _ ⟨k, rfl⟩
    refine ⟨(b₁ (e k).1, b₂ (e k).2), b.repr.injective (lp.ext (funext fun j => ?_))⟩
    simp only [T, LinearMap.mk₂_apply, LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self,
      lp.single_apply]
    by_cases hj : j = k
    · subst hj
      simp
    · have : (e j).1 ≠ (e k).1 ∨ (e j).2 ≠ (e k).2 := by
        by_contra! hne
        exact hj (e.injective (Prod.ext hne.1 hne.2))
      rcases this with h1 | h1 <;> simp [hj, h1]

/-- **Every Hilbert space other than zero is absorbed by another one**, which is isomorphic to its
tensor product with the given one. -/
theorem exists_tensor_absorbing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (T : E →ₗ[ℂ] K →ₗ[ℂ] K),
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : E × K => T q.1 q.2)).topologicalClosure = ⊤ := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ E
  have hs : Nonempty s := by
    by_contra h
    have : IsEmpty s := not_nonempty_iff.1 h
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (b.repr.injective (lp.ext (funext fun i => isEmptyElim i)))
  obtain ⟨e⟩ : Nonempty (s × ℕ ≃ s × (s × ℕ)) := Cardinal.eq.1 (by
    rw [Cardinal.mk_prod s (s × ℕ), Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mul_eq_right (Cardinal.aleph0_le_mk _)
        (Cardinal.mk_le_of_injective (f := fun i => (i, 0)) fun i j h => (Prod.ext_iff.1 h).1)
        (Cardinal.mk_ne_zero s)])
  let c : HilbertBasis (s × ℕ) ℂ (lp (fun _ : s × ℕ => ℂ) 2) := .ofRepr (.refl ℂ _)
  exact ⟨_, inferInstance, inferInstance, inferInstance, ⟨⟨c (Classical.arbitrary _), 0,
    c.orthonormal.ne_zero _⟩⟩, exists_tensor_of_hilbertBasis b c c e⟩

end KTheory
