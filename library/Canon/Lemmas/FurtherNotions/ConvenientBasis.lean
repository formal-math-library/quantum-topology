/-
Coordinates of an infinite basis do not give a convenient vector space.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinates of an infinite basis

The sums of the first members of an infinite basis form a sequence that is Mackey Cauchy for the
coordinates of the basis, and it does not converge.
-/

open Filter Topology

namespace FurtherNotions.ConvenientBasis

/-- **The coordinates of an infinite basis do not make a vector space convenient.** -/
theorem not_isConvenientOn {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Infinite ι]
    (b : Module.Basis ι ℝ V) :
    ¬IsConvenientOn (fun φ : Set.range fun i => ⇑(b.coord i) => φ.1) Set.univ := fun h => by
  classical
  let f := Infinite.natEmbedding ι
  let x (j : ℕ) : V := ∑ k ∈ Finset.range j, b (f k)
  have hx (i : ι) (j : ℕ) : b.coord i (x j) = if ∃ k < j, f k = i then 1 else 0 := by
    rw [map_sum]
    split_ifs with hk
    · obtain ⟨k, hk, rfl⟩ := hk
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun l _ hl => by
        simp [f.injective.eq_iff, hl]]
      simp
    · exact Finset.sum_eq_zero fun k hj => by
        have : f k ≠ i := fun e => hk ⟨k, Finset.mem_range.1 hj, e⟩
        simp [this]
  let t (j l : ℕ) : ℝ := 1 / ((min j l : ℕ) + 1 : ℝ)
  have ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_atTop.2 fun m => eventually_atTop.2 ⟨(m, m), fun p hp => le_min hp.1 hp.2⟩)
  obtain ⟨a, -, ha⟩ := h.exists_tendsto x t
    {v | ∃ j l : ℕ, v = ((min j l : ℕ) + 1 : ℝ) • (x j - x l)} (fun _ => trivial)
    (Set.subset_univ _) (by
      rintro ⟨_, i, rfl⟩
      by_cases hi : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hi
        refine ⟨k + 1, ?_⟩
        rintro _ ⟨j, l, rfl⟩
        have e (j : ℕ) : b.coord (f k) (x j) = if k < j then 1 else 0 := by
          simp [hx, f.injective.eq_iff]
        simp only [map_smul, map_sub, e, smul_eq_mul]
        rcases lt_or_ge k (min j l) with hk | hk
        · rw [if_pos (by omega), if_pos (by omega), sub_self, mul_zero, abs_zero]
          positivity
        · have hm : ((min j l : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine (mul_le_of_le_one_right (by positivity) ?_).trans (add_le_add_left hm 1)
          split_ifs <;> norm_num
      · refine ⟨0, ?_⟩
        rintro _ ⟨j, l, rfl⟩
        have e (j : ℕ) : b.coord i (x j) = 0 := by
          rw [hx, if_neg fun ⟨k, _, hk⟩ => hi ⟨k, hk⟩]
        simp [e, -Module.Basis.coord_apply]) ht fun j l =>
      ⟨_, ⟨j, l, rfl⟩, by rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]⟩
  have hone (k : ℕ) : b.repr a (f k) = 1 :=
    tendsto_nhds_unique (ha ⟨_, f k, rfl⟩) (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨k + 1, fun j hj => ((hx _ j).trans (if_pos ⟨k, by omega, rfl⟩)).symm⟩))
  refine Set.infinite_range_of_injective f.injective ((b.repr a).support.finite_toSet.subset ?_)
  rintro _ ⟨k, rfl⟩
  simp [hone]

end FurtherNotions.ConvenientBasis
