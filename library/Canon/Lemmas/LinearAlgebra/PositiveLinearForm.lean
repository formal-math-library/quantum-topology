import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Strictly positive linear forms

A finite family of vectors of a rational vector space on which no nonempty sum with natural
coefficients vanishes has a linear form that is positive on all of them (Gordan's alternative).
-/

namespace Module

/-- A linear form positive on a finite family without vanishing sums. -/
theorem exists_forall_pos_of_sum_ne_zero {ι : Type*} (s : Finset ι) {E : Type*} [AddCommGroup E]
    [Module ℚ E] (v : ι → E)
    (hv : ∀ c : ι → ℕ, ∑ i ∈ s, c i • v i = 0 → ∀ i ∈ s, c i = 0) :
    ∃ f : E →ₗ[ℚ] ℚ, ∀ i ∈ s, 0 < f (v i) := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    have hne : ∀ i ∈ s, i ≠ a := fun i hi h ↦ ha (h ▸ hi)
    have hva : v a ≠ 0 := fun h0 ↦ by
      have := hv (Pi.single a 1) (by
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
        simp [h0]) a (Finset.mem_insert_self a s)
      simp at this
    have hins : ∀ (c : ι → ℕ) (m : ℕ), m • v a + ∑ i ∈ s, c i • v i = 0 →
        m = 0 ∧ ∀ i ∈ s, c i = 0 := fun c m h0 ↦ by
      have h1 := hv (Function.update c a m) (by
        rw [Finset.sum_insert ha, Function.update_self, ← h0]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (hne i hi)])
      refine ⟨by simpa using h1 a (Finset.mem_insert_self a s), fun i hi ↦ ?_⟩
      have := h1 i (Finset.mem_insert_of_mem hi)
      rwa [Function.update_of_ne (hne i hi)] at this
    by_cases hA : ∃ (c : ι → ℕ) (m : ℕ), m ≠ 0 ∧ ∑ i ∈ s, c i • v i = m • v a
    · -- the new vector is in the cone of the others
      obtain ⟨c, m, hm, hc⟩ := hA
      obtain ⟨f, hf⟩ := ih v fun c hc ↦ (hins c 0 (by rw [hc, zero_smul, add_zero])).2
      refine ⟨f, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have h1 := congrArg f hc
        simp only [map_sum, map_nsmul] at h1
        have h2 : 0 < ∑ j ∈ s, c j • f (v j) := by
          obtain ⟨j, hj, hcj⟩ : ∃ j ∈ s, c j ≠ 0 := by
            by_contra! h0
            rw [Finset.sum_eq_zero fun j hj ↦ by rw [h0 j hj, zero_smul]] at hc
            rw [← Nat.cast_smul_eq_nsmul ℚ] at hc
            exact hva ((smul_eq_zero.1 hc.symm).resolve_left (Nat.cast_ne_zero.2 hm))
          exact Finset.sum_pos' (fun j hj ↦ nsmul_nonneg (hf j hj).le _)
            ⟨j, hj, nsmul_pos (hf j hj) hcj⟩
        rw [h1, nsmul_eq_mul] at h2
        exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
      · exact hf i hi
    · push Not at hA
      obtain ⟨g, hg⟩ := ih (E := E ⧸ (ℚ ∙ v a)) (fun i ↦ (ℚ ∙ v a).mkQ (v i)) fun c hc i hi ↦ by
        simp only [← map_nsmul, ← map_sum] at hc
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton] at hc
        obtain ⟨q, hq⟩ := hc
        have hqd : (q.den : ℚ) • (q • v a) = q.num • v a := by
          rw [smul_smul, ← Int.cast_smul_eq_zsmul ℚ, mul_comm, Rat.mul_den_eq_num]
        have hsum : ∑ j ∈ s, (q.den * c j) • v j = q.num • v a := by
          rw [← hqd, hq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul, Nat.cast_smul_eq_nsmul]
        rcases lt_or_ge 0 q.num with h0 | h0
        · refine absurd ?_ (hA (fun j ↦ q.den * c j) q.num.toNat (by omega))
          rw [hsum, ← natCast_zsmul, Int.toNat_of_nonneg h0.le]
        · have := (hins (fun j ↦ q.den * c j) (-q.num).toNat (by
            rw [hsum, ← natCast_zsmul, Int.toNat_of_nonneg (by omega), neg_smul,
              neg_add_cancel])).2 i hi
          exact (mul_eq_zero.1 this).resolve_left q.den_nz
      obtain ⟨f, hf⟩ : ∃ f : E →ₗ[ℚ] ℚ, f (v a) ≠ 0 := by
        by_contra! h0
        exact hva ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h0)
      set f' := (f (v a))⁻¹ • f
      obtain ⟨M, hM⟩ := (s.image fun i ↦ -f' (v i) / g ((ℚ ∙ v a).mkQ (v i))).exists_le
      refine ⟨(M + 1) • (g ∘ₗ (ℚ ∙ v a).mkQ) + f', fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have : (ℚ ∙ v i).mkQ (v i) = 0 := by simp
        simp [f', this, hf]
      · have h1 := hM _ (Finset.mem_image_of_mem _ hi)
        have h2 := hg i hi
        rw [div_le_iff₀ h2] at h1
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        linarith

end Module
