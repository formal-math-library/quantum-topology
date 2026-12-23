import Canon.Lemmas.GradedModule.Examples

/-!
# Linear maps that raise the degree by a fixed amount

Restatements of the decomposition of a linear map between graded modules into homogeneous
parts, for maps that raise the degree: a linear map out of a finitely generated graded module
is a finite sum of linear maps raising the degree by fixed amounts, and such maps for
different amounts are independent. A degree-preserving linear map out of the ring is determined
by its value at `1`, an element of degree `0`.
-/

universe u w

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Every linear map out of a finitely generated graded module is a finite sum of linear maps
that raise the degree by a fixed amount. -/
theorem exists_raising_sum_eq (M N : GradedModuleCatB 𝒜) [Module.Finite A M] (f : M →ₗ[A] N) :
    ∃ (s : Finset ℤ) (g : ℤ → M →ₗ[A] N),
      (∀ (t n : ℤ) (x : M), x ∈ M.deg n → g t x ∈ N.deg (n + t)) ∧ f = ∑ t ∈ s, g t := by
  obtain ⟨s, g, hg, hf⟩ := exists_linearMap_sum_eq M N f
  refine ⟨s.image Neg.neg, fun t => g (-t), fun t n x hx => ?_, ?_⟩
  · have h := hg (-t) n x hx
    rwa [sub_neg_eq_add] at h
  · rw [hf, Finset.sum_image fun _ _ _ _ h => neg_injective h]
    exact Finset.sum_congr rfl fun a _ => by rw [neg_neg]

/-- Linear maps that raise the degree by different amounts are independent: if a finite sum of
such maps is zero, each of them is zero. -/
theorem eq_zero_of_raising_sum_eq_zero (M N : GradedModuleCatB 𝒜) (s : Finset ℤ)
    (g : ℤ → M →ₗ[A] N) (hg : ∀ (t n : ℤ) (x : M), x ∈ M.deg n → g t x ∈ N.deg (n + t))
    (h : ∑ t ∈ s, g t = 0) {t : ℤ} (ht : t ∈ s) : g t = 0 := by
  have h1 : ∑ a ∈ s.image Neg.neg, g (-a) = 0 := by
    rw [Finset.sum_image fun _ _ _ _ h => neg_injective h, ← h]
    exact Finset.sum_congr rfl fun a _ => by rw [neg_neg]
  have h2 := eq_zero_of_sum_linearMap_eq_zero M N (s.image Neg.neg) (fun a => g (-a))
    (fun a n x hx => by
      have h3 := hg (-a) n x hx
      rwa [← sub_eq_add_neg] at h3) h1 (Finset.mem_image_of_mem _ ht)
  rwa [neg_neg] at h2

/-- A degree-preserving linear map out of the ring, as a graded module over itself, is zero
when the target has no element of degree `0` other than zero. -/
theorem hom_regular_eq_zero {N : GradedModuleCatB 𝒜} (h : ∀ y : N, y ∈ N.deg 0 → y = 0)
    (f : regular 𝒜 ⟶ N) : f = 0 := by
  have h1 : f.1 (1 : A) = 0 :=
    h _ (hom_mem_deg f (mem_regular_deg (A := A).2 (SetLike.one_mem_graded 𝒜)))
  refine hom_ext_apply fun (a : A) => ?_
  have h2 : f.1 (a • (1 : A)) = a • f.1 (1 : A) := map_smul f.1 a (1 : A)
  rw [smul_eq_mul, mul_one, h1, smul_zero] at h2
  exact h2

/-- A degree-preserving linear map out of the ring, as a graded module over itself, is not
zero when its value at `1` is not zero. -/
theorem hom_regular_ne_zero {N : GradedModuleCatB 𝒜} (f : regular 𝒜 ⟶ N)
    (h : f.1 (1 : A) ≠ 0) : f ≠ 0 := fun hf => h (by rw [hf]; rfl)

end GradedModuleCatB
