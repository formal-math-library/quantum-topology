import Canon.Lemmas.LanglandsStatement.WeylEuler

/-!
# Combinations of commuting monodromic actions

If `E` and `F` commute and each acts semisimply on a module, so does every combination of them:
it has joint eigenvectors. Euler elements of the Weyl algebra are linear in their weights and
commute with each other.

## Main results

* `Monodromic.IsMonodromic.add`, `Monodromic.IsMonodromic.smul`: combinations.
* `Monodromic.Weyl.euler_add`, `Monodromic.Weyl.euler_smul`, `Monodromic.Weyl.euler_commute`.
-/

universe u v

namespace Monodromic

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {E F : A} {M : Type*}
  [AddCommGroup M] [Module A M]

/-- Monodromy for a multiple. -/
theorem IsMonodromic.smul (hE : IsMonodromic k E M) (c : k) : IsMonodromic k (c • E) M := by
  intro x
  refine AddSubmonoid.closure_mono ?_ (hE x)
  rintro y ⟨a, ha⟩
  exact ⟨c * a, by rw [Algebra.smul_def, mul_smul, ha, ← mul_smul, ← map_mul]⟩

/-- Monodromy for a sum of commuting elements. -/
theorem IsMonodromic.add (hE : IsMonodromic k E M) (hF : IsMonodromic k F M) (h : Commute E F) :
    IsMonodromic k (E + F) M := by
  classical
  intro x
  refine AddSubmonoid.closure_le.2 ?_ (hE x)
  rintro y ⟨a, ha⟩
  obtain ⟨f, hf, hy⟩ := hF.exists_eq_sum y
  let G := E - algebraMap k A a
  let g : k → M := fun c => G • f c
  have hG : Commute F G := h.symm.sub_right (Algebra.commute_algebraMap_right a F)
  have hg : ∀ c ∈ f.support, F • g c = algebraMap k A c • g c := fun c _ => by
    rw [← mul_smul, hG.eq, mul_smul, hf c, ← mul_smul, ← Algebra.commutes, mul_smul]
  have hsum : ∑ c ∈ f.support, g c ∈ (⊥ : Submodule A M) := by
    rw [← Finset.smul_sum, Submodule.mem_bot, show ∑ c ∈ f.support, f c = y from hy, sub_smul, ha,
      sub_self]
  rw [← hy]
  refine sum_mem fun c hc => AddSubmonoid.subset_closure ⟨a + c, ?_⟩
  have h0 := (Submodule.mem_bot A).1 (mem_of_sum_mem ⊥ f.support g hg hsum c hc)
  change (E - algebraMap k A a) • f c = 0 at h0
  rw [sub_smul, sub_eq_zero] at h0
  change (E + F) • f c = algebraMap k A (a + c) • f c
  rw [add_smul, h0, hf c, map_add, add_smul]

namespace Weyl

variable {ι : Type*} [Fintype ι]

/-- Euler elements add with their weights. -/
theorem euler_add (w w' : ι → k) :
    (euler (w + w') : WeylAlgebra k ι) = euler w + euler w' := by
  simp only [euler, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Euler elements scale with their weights. -/
theorem euler_smul (c : k) (w : ι → k) : (euler (c • w) : WeylAlgebra k ι) = c • euler w := by
  simp only [euler, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Euler elements commute. -/
theorem euler_commute (w w' : ι → k) : Commute (euler w : WeylAlgebra k ι) (euler w') := by
  refine Commute.sum_right _ _ _ fun j _ => Commute.smul_right ?_ _
  change euler w * (WeylAlgebra.X j * WeylAlgebra.D j) =
    WeylAlgebra.X j * WeylAlgebra.D j * euler w
  rw [← mul_assoc, euler_mul_X, add_mul, mul_assoc, euler_mul_D, smul_mul_assoc, mul_add,
    mul_smul_comm, ← mul_assoc, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

end Weyl

end Monodromic
