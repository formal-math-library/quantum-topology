/-
Threaded sets together with sets in the page of the root.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A larger root

A closed set in the page of the root that meets a threaded set in the root only may be joined to the
threaded set and to its root.  The phase has to be changed off the threaded set, so that it is zero
near the new part.

## Main results

* `FurtherProofs.ContactClass.IsThreaded.exists_union`: the larger threaded set.
* `FurtherProofs.ContactClass.IsForward.union`: fields that move it forward.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {B : Set M}
  {π : M → ℂ} {v : (x : M) → TangentSpace (𝓡 3) x} {Γ E : Set M} {φ φ' : M → ℝ}

/-- A chord of a set is a chord of the union with a closed set that misses it. -/
theorem IsChord.union {c : ℝ → M} {τ : ℝ} (h : IsChord B π φ Γ c τ)
    (hφ : ∀ x ∈ Γ, φ' =ᶠ[𝓝 x] φ) (hE : IsClosed E) (hcE : Disjoint (c '' Icc 0 1) E) :
    IsChord B π φ' (Γ ∪ E) c τ := by
  obtain ⟨η, hη, hc, hpos, hnear⟩ := h.exists_nhds
  refine ⟨h.mfderiv_ne_zero, h.injOn, h.apply_zero_mem, h.apply_one_mem, h.page, h.transverse, ?_,
    h.subset.trans subset_union_left, η, hη, hc, fun s hs => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.phase_eq, eventually_nhdsSet_iff_forall.2 fun x hx => hφ x (h.subset hx)]
      with x h1 h2 using h2.trans h1
  · obtain ⟨h1, h2, h3⟩ := hpos s hs
    exact ⟨Or.inl h1, h2, by rw [(hφ _ h1).self_of_nhds, h3]⟩
  · filter_upwards [hnear ε hε, hE.isOpen_compl.mem_nhdsSet.2 (disjoint_left.1 hcE)]
      with x h1 h2 h3 using h1 (h3.resolve_right h2)

/-- **A larger root.**  A closed set in the page of the root that meets the threaded set in the root
only may be joined to both. -/
theorem IsThreaded.exists_union [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {T : Set M}
    {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ} (h : IsThreaded B π v Γ T φ S c τ)
    (hτ : ∀ k ∈ S, τ k ≠ 0) (hE : IsClosed E) (hEp : ∀ x ∈ E, x ∉ B ∧ π x = -1)
    (hΓE : Γ ∩ E ⊆ T) :
    ∃ φ' : M → ℝ, (∀ x ∈ Γ, φ' =ᶠ[𝓝 x] φ) ∧ (∀ x ∈ E, φ' =ᶠ[𝓝 x] fun _ => 0) ∧
      IsThreaded B π v (Γ ∪ E) (T ∪ E) φ' S c τ := by
  -- the phase is changed off the threaded set
  obtain ⟨φ', hφΓ, hφE⟩ : ∃ φ' : M → ℝ, (∀ x ∈ Γ, φ' =ᶠ[𝓝 x] φ) ∧
      ∀ x ∈ E, φ' =ᶠ[𝓝 x] fun _ => 0 := by
    have hA : IsClosed (Γ \ interior {x | φ x = 0}) := h.isCompact.isClosed.sdiff isOpen_interior
    obtain ⟨β, hβ0, hβ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
      hE hA (disjoint_left.2 fun x hx hx' => hx'.2 (mem_interior_iff_mem_nhds.2
        (h.phase_root.filter_mono (nhds_le_nhdsSet (hΓE ⟨hx'.1, hx⟩)))))
    refine ⟨fun x => β x * φ x, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases h1 : x ∈ interior {x | φ x = 0}
      · filter_upwards [mem_interior_iff_mem_nhds.1 h1] with y (hy : φ y = 0)
        rw [hy, mul_zero]
      · have h2 : x ∈ Γ \ interior {x | φ x = 0} := ⟨hx, h1⟩
        filter_upwards [hβ1.filter_mono (nhds_le_nhdsSet h2)] with y hy
        rw [hy, one_mul]
    · filter_upwards [hβ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_mul]
  have hpos : positivePart B π φ' (Γ ∪ E) = positivePart B π φ Γ := by
    refine Subset.antisymm (fun x ⟨hx, h1, h2⟩ => ?_) fun x ⟨hx, h1, h2⟩ =>
      ⟨Or.inl hx, h1, by rw [(hφΓ x hx).self_of_nhds, h2]⟩
    rcases hx with hx | hx
    · exact ⟨hx, h1, by rw [h2, ← (hφΓ x hx).self_of_nhds]⟩
    · rw [(hEp x hx).2, (hφE x hx).self_of_nhds] at h2
      norm_num at h2
  have hcE : ∀ k ∈ S, Disjoint (c k '' Icc 0 1) E := fun k hk => by
    have hck := h.isChord k hk
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hx
    obtain ⟨h1, h2⟩ := hEp _ hx
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.lt_of_ne fun h0 => h1 (h0 ▸ hck.apply_zero_mem),
      hs.2.lt_of_ne fun h0 => h1 (h0 ▸ hck.apply_one_mem)⟩
    have h3 := h.abs_phase_lt _ (hck.subset ⟨s, hs, rfl⟩)
    rw [hck.phase_eq.self_of_nhdsSet _ ⟨s, hs, rfl⟩] at h3
    refine hτ k hk (eq_of_exp_mul_I_eq (b := 0) ?_ ?_)
    · rw [sub_zero]
      linarith [Real.pi_gt_three]
    · rw [neg_injective ((hck.page s hs').2.symm.trans h2)]
      simp
  refine ⟨_, hφΓ, hφE, h.isCompact.union hE.isCompact, eventually_nhdsSet_iff_forall.2 ?_, ?_, ?_,
    hpos ▸ h.isUnfolded, fun k hk => (h.isChord k hk).union hφΓ hE (hcE k hk), h.disjoint,
    h.isClosed_root.union hE, union_subset_union_left _ h.root_subset,
    eventually_nhdsSet_iff_forall.2 ?_, fun x hx => hx.elim (h.root_page x)
      fun hx => Or.inr (hEp x hx).2,
    fun k hk => disjoint_union_right.2 ⟨h.disjoint_root k hk, hcE k hk⟩, ?_⟩
  · rintro x (hx | hx)
    · filter_upwards [h.contMDiffAt_phase.filter_mono (nhds_le_nhdsSet hx),
        eventually_eventually_nhds.2 (hφΓ x hx)] with y h1 h2 using h1.congr_of_eventuallyEq h2
    · filter_upwards [eventually_eventually_nhds.2 (hφE x hx)] with y h1 using
        contMDiffAt_const.congr_of_eventuallyEq h1
  · rintro x (hx | hx)
    · rw [(hφΓ x hx).self_of_nhds]
      exact h.abs_phase_lt x hx
    · rw [(hφE x hx).self_of_nhds, abs_zero]
      norm_num
  · rintro x (hx | hx)
    · rw [(hφΓ x hx).mfderiv_eq]
      exact h.mfderiv_phase x hx
    · rw [(hφE x hx).mfderiv_eq, mfderiv_const]
      rfl
  · rintro x (hx | hx)
    · filter_upwards [h.phase_root.filter_mono (nhds_le_nhdsSet hx), hφΓ x (h.root_subset hx)]
        with y h1 h2 using h2.trans h1
    · exact hφE x hx
  · rintro x (hx | hx)
    · exact (h.cover x hx).imp Or.inl (Or.imp_left fun h1 => hpos.symm.subset h1)
    · exact Or.inl (Or.inr hx)

/-- Fields that move the threaded set forward and turn the pages forward on the new part of the root
move the larger set forward. -/
theorem IsForward.union [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {N : (x : M) → TangentSpace (𝓡 3) x} (h : IsForward o B π Γ φ N) (hφΓ : ∀ x ∈ Γ, φ' =ᶠ[𝓝 x] φ)
    (hφE : ∀ x ∈ E, φ' =ᶠ[𝓝 x] fun _ => 0) (hEB : ∀ x ∈ E, x ∉ B)
    (hN : ∀ x ∈ E, 0 < (starRingEnd ℂ (π x) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (N x))).im) : IsForward o B π (Γ ∪ E) φ' N := by
  refine ⟨h.contMDiff, ?_, fun x hx hB => h.isBindingVector x (hx.resolve_right fun hx =>
    hEB x hx hB) hB⟩
  rintro x (hx | hx) hB
  · rw [(hφΓ x hx).mfderiv_eq]
    exact h.phase_lt x hx hB
  · rw [(hφE x hx).mfderiv_eq, mfderiv_const]
    exact hN x hx

end FurtherProofs.ContactClass
