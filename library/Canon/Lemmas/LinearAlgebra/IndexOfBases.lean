/-
The index of a linear map from bases of its kernel and of a complement of its range.
-/
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# The index of a linear map from bases

## Main result

* `LinearMap.index_eq_iff_exists_bases`: kernel and cokernel have finite dimension, with difference
  `d`, if and only if there are bases of the kernel and of a complement of the range, with `d` more
  vectors in the first.
-/

open Module

/-- **The index of a linear map** from bases of its kernel and of a complement of its range. -/
theorem LinearMap.index_eq_iff_exists_bases {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} {d : ℤ} :
    (FiniteDimensional K f.ker ∧ FiniteDimensional K (W ⧸ f.range) ∧ f.index = d) ↔
      ∃ (k m : ℕ) (v : Fin k → V) (z : Fin m → W), (k : ℤ) - m = d ∧ LinearIndependent K v ∧
        (∀ j, f (v j) = 0) ∧ (∀ u, f u = 0 → u ∈ Submodule.span K (Set.range v)) ∧
          ∀ y, ∃! c : Fin m → K, ∃ u, f u + ∑ j, c j • z j = y := by
  have hq {m : ℕ} (z : Fin m → W) (c : Fin m → K) (y : W) :
      (∃ u, f u + ∑ j, c j • z j = y) ↔ ∑ j, c j • f.range.mkQ (z j) = f.range.mkQ y := by
    simp only [← map_smul, ← map_sum, eq_comm (b := f.range.mkQ y)]
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_range, eq_sub_iff_add_eq]
  simp only [hq]
  constructor
  · rintro ⟨_, _, rfl⟩
    let b := finBasis K f.ker
    let e := finBasis K (W ⧸ f.range)
    choose z hz using fun j => f.range.mkQ_surjective (e j)
    refine ⟨_, _, fun j => b j, z, f.index_eq_finrank_sub.symm,
      b.linearIndependent.map' f.ker.subtype (Submodule.ker_subtype _), fun j => (b j).2,
      fun u hu => ?_, fun y => ?_⟩
    · have h1 := Submodule.mem_map_of_mem (f := f.ker.subtype)
        (b.span_eq ▸ Submodule.mem_top : (⟨u, hu⟩ : f.ker) ∈ Submodule.span K (Set.range b))
      rwa [Submodule.map_span, ← Set.range_comp] at h1
    · simp only [hz]
      exact ⟨e.repr _, e.sum_repr _, fun c hc => by rw [← hc]; exact (e.repr_sum_self c).symm⟩
  · rintro ⟨k, m, v, z, rfl, hv, hk, hs, hz⟩
    have h1 : f.ker = Submodule.span K (Set.range v) :=
      le_antisymm (fun u hu => hs u hu) (Submodule.span_le.2 (Set.range_subset_iff.2 hk))
    have h2 : Function.Bijective (Fintype.linearCombination K fun j => f.range.mkQ (z j)) :=
      ⟨fun c c' h => by
        obtain ⟨y, hy⟩ := f.range.mkQ_surjective
          (Fintype.linearCombination K (fun j => f.range.mkQ (z j)) c)
        exact (hz y).unique hy.symm (h.symm.trans hy.symm),
      fun y => by
        obtain ⟨y, rfl⟩ := f.range.mkQ_surjective y
        exact (hz y).exists⟩
    have h3 := LinearEquiv.ofBijective _ h2
    refine ⟨?_, h3.finiteDimensional, ?_⟩
    · rw [h1]
      exact .span_of_finite K (Set.finite_range v)
    · rw [f.index_eq_finrank_sub, h1, finrank_span_eq_card hv, ← h3.finrank_eq]
      simp
