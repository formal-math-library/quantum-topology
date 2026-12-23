/-
Threaded loops, changed outside the unit interval, and sets in the page of the root.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Loops

/-!
# Two remarks on threaded loops

Threaded loops may be continued in another way beyond the unit interval.  They meet the page of the
root in the root only.

## Main results

* `FurtherProofs.ContactClass.IsThreadedLoops.congr`: another continuation.
* `FurtherProofs.ContactClass.IsThreadedLoops.disjoint`: sets in the page that the loops miss.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {B : Set M}
  {π : M → ℂ} {v : (x : M) → TangentSpace (𝓡 3) x} {w : M} {κ : Type*} {K K' : κ → ℝ → M}
  {a b : κ → ℝ} {φ : M → ℝ} {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ}

/-- Threaded loops can be continued in another way beyond the unit interval. -/
theorem IsThreadedLoops.congr (h : IsThreadedLoops B π v w K a b φ S c τ)
    (hK' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (K' k))
    (hK'0 : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' k) u ≠ 0)
    (hKK' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K' k u = K k u) :
    IsThreadedLoops B π v w K' a b φ S c τ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hl : ∀ k, Icc 0 (a k) ∪ Icc (b k) 1 ⊆ Icc 0 1 := fun k => by
    obtain ⟨h2, h3, h4⟩ := h.lt k
    exact union_subset (Icc_subset_Icc_right (h3.le.trans h4.le)) (Icc_subset_Icc_left
        (h2.le.trans h3.le))
  refine ⟨?_, h.phase_ne_zero, hK', hK'0, fun k => (hKK' k 0 h0).trans (h.apply_zero k),
    fun k => (hKK' k 1 h1).trans (h.apply_one k), fun k l u hu u' hu' he => ?_, h.lt, fun k => ?_,
    fun k => ?_, fun k u hu => ?_, fun k u hu hB => ?_⟩
  · rw [iUnion_congr fun k => image_congr (hKK' k),
      iUnion_congr fun k => image_congr fun u hu => hKK' k u (hl k hu)]
    exact h.isThreaded
  · rw [hKK' k u (Ioo_subset_Icc_self hu), hKK' l u' hu'] at he
    exact h.eq_of_eq k l u hu u' hu' he
  · rw [hKK' k _ (hl k (Or.inl ⟨(h.lt k).1.le, le_rfl⟩))]
    exact h.apply_left_mem k
  · rw [hKK' k _ (hl k (Or.inr ⟨le_rfl, (h.lt k).2.2.le⟩))]
    exact h.apply_right_mem k
  · rw [hKK' k u (hl k (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self hu))]
    exact h.apply_notMem k u hu
  · have hu0 : u ∈ Ioo (0 : ℝ) 1 := by
      rw [hKK' k u hu] at hB
      refine ⟨hu.1.lt_of_ne fun h2 => ?_, hu.2.lt_of_ne fun h2 => ?_⟩
      · exact h.apply_notMem k u (Or.inl ⟨hu.1, h2 ▸ (h.lt k).1⟩) hB
      · exact h.apply_notMem k u (Or.inr ⟨h2 ▸ (h.lt k).2.2, hu.2⟩) hB
    have he : K' k =ᶠ[𝓝 u] K k := by
      filter_upwards [Ioo_mem_nhds hu0.1 hu0.2] with v hv using hKK' k v (Ioo_subset_Icc_self hv)
    rw [he.mfderiv_eq, hKK' k u hu]
    exact h.transverse k u hu (hKK' k u hu ▸ hB)

/-- **Threaded loops miss a set in the page of the root** if their root and their points on the
binding do. -/
theorem IsThreadedLoops.disjoint (h : IsThreadedLoops B π v w K a b φ S c τ) {A : Set M}
    (hA : ∀ x ∈ A, x ∈ B ∨ π x = -1)
    (hroot : ∀ i, ∀ u ∈ Icc 0 (a i) ∪ Icc (b i) 1, K i u ∉ A)
    (hbind : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, K i u ∈ B → K i u ∉ A) (i : κ) :
    Disjoint (K i '' Icc 0 1) A := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ hm
  have hB : K i u ∉ B := fun hB => hbind i u hu hB hm
  have hπ := (hA _ hm).resolve_left hB
  have hφ := h.isThreaded.abs_phase_lt _ (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
  rcases h.isThreaded.cover _ (mem_iUnion.2 ⟨i, u, hu, rfl⟩) with hT | hP | ⟨k, hk, s, hs, he⟩
  · obtain ⟨l, u', hu', he⟩ := mem_iUnion.1 hT
    exact hroot l u' hu' (he ▸ hm)
  · have h1 := congrArg Complex.re (hP.2.2.symm.trans hπ)
    rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at h1
    have h2 := Real.cos_pos_of_mem_Ioo (x := φ (K i u)) ⟨by
      linarith [(abs_lt.1 hφ).1, Real.pi_gt_three], by linarith [(abs_lt.1 hφ).2, Real.pi_gt_three]⟩
    exact h2.not_ge (h1.trans_le (by norm_num))
  · have hc := h.isThreaded.isChord k hk
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.lt_of_ne fun h0 => hB (he ▸ h0 ▸ hc.apply_zero_mem),
      hs.2.lt_of_ne fun h1 => hB (he ▸ h1 ▸ hc.apply_one_mem)⟩
    have hτ : φ (K i u) = τ k := he ▸ hc.phase_eq.self_of_nhdsSet _ ⟨s, hs, rfl⟩
    have h1 := (hc.page s hs').2
    rw [he, hπ, neg_inj] at h1
    refine h.phase_ne_zero k hk (eq_of_exp_mul_I_eq ?_ ?_)
    · rw [← hτ, sub_zero]
      linarith [Real.pi_gt_three]
    · rw [← h1]
      simp

end FurtherProofs.ContactClass
