/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Hilbert spaces that absorb others

A Hilbert space of large dimension is its tensor product with any of a family of given Hilbert
spaces.

## Main results

* `KTheory.exists_tensor_of_equiv`: tensor products of Hilbert spaces with bases.
* `KTheory.exists_absorbing`: a Hilbert space that absorbs given ones.
-/

open Set

noncomputable section

namespace KTheory

/-- **Hilbert spaces with bases indexed by `s₁`, `s₂` and `s₁ × s₂`**: the third is the tensor
product of the first two. -/
theorem exists_tensor_of_equiv {E₁ E₂ E s₁ s₂ s : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b₁ : HilbertBasis s₁ ℂ E₁)
    (b₂ : HilbertBasis s₂ ℂ E₂) (b : HilbertBasis s ℂ E) (e : s ≃ s₁ × s₂) :
    ∃ T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E,
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤ := by
  classical
  have hsq₁ : ∀ v : E₁, Summable fun i => ‖b₁.repr v i‖ ^ (2 : ℝ) := fun v => by
    simpa using (lp.memℓp (b₁.repr v)).summable (by norm_num)
  have hsq₂ : ∀ v : E₂, Summable fun i => ‖b₂.repr v i‖ ^ (2 : ℝ) := fun v => by
    simpa using (lp.memℓp (b₂.repr v)).summable (by norm_num)
  have hmem : ∀ v w, Memℓp (fun k => b₁.repr v (e k).1 * b₂.repr w (e k).2) 2 := fun v w => by
    refine memℓp_gen ?_
    simpa [norm_mul, mul_pow, Function.comp_def] using
      ((hsq₁ v).mul_of_nonneg (hsq₂ w) (fun i => by positivity) fun i => by
        positivity).comp_injective e.injective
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
  · have hn₁ : ∀ x y : lp (fun _ : s₁ => ℂ) 2, Summable fun i => ‖inner ℂ (x i) (y i)‖ :=
      fun x y => summable_norm_iff.2 (lp.summable_inner x y)
    have hn₂ : ∀ x y : lp (fun _ : s₂ => ℂ) 2, Summable fun i => ‖inner ℂ (x i) (y i)‖ :=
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
      rcases this with h | h <;> simp [h, hj]

/-- **A Hilbert space that absorbs given ones**: it has infinite dimension and is its tensor product
with each of them, and with itself. -/
theorem exists_absorbing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] {I : Type} (E₁ E₂ : I → Type) [∀ i, NormedAddCommGroup (E₁ i)]
    [∀ i, InnerProductSpace ℂ (E₁ i)] [∀ i, CompleteSpace (E₁ i)] [∀ i, Nontrivial (E₁ i)]
    [∀ i, NormedAddCommGroup (E₂ i)] [∀ i, InnerProductSpace ℂ (E₂ i)] [∀ i, CompleteSpace (E₂ i)]
    [∀ i, Nontrivial (E₂ i)] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K), ¬ FiniteDimensional ℂ K ∧
      (∃ T : E →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (range fun q : E × K => T q.1 q.2)).topologicalClosure = ⊤) ∧
      (∀ i, ∃ T : E₁ i →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (range fun q : E₁ i × K => T q.1 q.2)).topologicalClosure = ⊤) ∧
      (∀ i, ∃ T : E₂ i →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (range fun q : E₂ i × K => T q.1 q.2)).topologicalClosure = ⊤) ∧
      ∃ T : K →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤ := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ E
  choose s₁ b₁ _ using fun i => exists_hilbertBasis ℂ (E₁ i)
  choose s₂ b₂ _ using fun i => exists_hilbertBasis ℂ (E₂ i)
  let J : Type := ℕ ⊕ s ⊕ (Σ i, s₁ i) ⊕ Σ i, s₂ i
  let K : Type := lp (fun _ : J => ℂ) 2
  let c : HilbertBasis J ℂ K := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ K)
  have hJ := Cardinal.aleph0_le_mk J
  have h : ∀ {F t : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Nontrivial F]
      (a : HilbertBasis t ℂ F) {f : t → J}, Function.Injective f → ∃ T : F →ₗ[ℂ] K →ₗ[ℂ] K,
        (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (range fun q : F × K => T q.1 q.2)).topologicalClosure = ⊤ :=
    fun {F t} _ _ _ a {f} hf => by
      have : Nonempty t := by
        by_contra h
        rw [not_nonempty_iff] at h
        obtain ⟨v, hv⟩ := exists_ne (0 : F)
        exact hv (a.repr.injective (lp.ext (funext fun j => h.elim j)))
      obtain ⟨e⟩ := Cardinal.eq.1 (show Cardinal.mk J = Cardinal.mk (t × J) by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mul_eq_right hJ
          (Cardinal.mk_le_of_injective hf) (Cardinal.mk_ne_zero _)])
      exact exists_tensor_of_equiv a c c e
  have : Nontrivial K := by
    refine ⟨0, c (.inl 0), fun h => ?_⟩
    have h1 := c.orthonormal.1 (.inl 0)
    rw [← h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨K, inferInstance, inferInstance, inferInstance, this,
    fun _ => not_finite_iff_infinite.2
      (inferInstanceAs (Infinite (ℕ ⊕ s ⊕ (Σ i, s₁ i) ⊕ Σ i, s₂ i)))
      c.orthonormal.linearIndependent.finite_of_isNoetherian,
    h b (Sum.inr_injective.comp Sum.inl_injective),
    fun i => h (b₁ i) (f := fun x => .inr (.inr (.inl ⟨i, x⟩)))
      (Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inl_injective.comp sigma_mk_injective))),
    fun i => h (b₂ i) (f := fun x => .inr (.inr (.inr ⟨i, x⟩)))
      (Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp sigma_mk_injective))),
    h c Function.injective_id⟩

end KTheory
