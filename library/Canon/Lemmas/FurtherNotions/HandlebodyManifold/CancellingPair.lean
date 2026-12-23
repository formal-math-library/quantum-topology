/-
A cancelling pair of handles does not change the 4-manifold.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.PairAttachment
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.KirbySlide.AddPair

/-!
# Cancelling pairs

A 1-handle and a 2-handle that runs once through it cancel each other: the total space of a relative
2-handlebody is also a total space of the handlebody with one cancelling pair more.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsCancellingPair.exists_isTotalSpace`: a cancelling pair
  does not change the 4-manifold.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Points of the 4-manifold in its front boundary lie in the face. -/
theorem Region.exists_toFront_eq {R : Region} {x : R.back} {y : R.Front}
    (h : R.toBody x = R.frontFace y) : ∃ p : R.outside, x.1 = behind p 0 ∧ R.toFront p = y := by
  have hout : ∀ p, behind p 0 = x.1 → p ∈ R.outside := by
    intro p hp
    have hx := x.2
    rw [← hp] at hx
    refine ⟨by simpa using hx.1, fun h => hx.2 ?_⟩
    simp only [mem_iUnion] at h ⊢
    obtain ⟨ψ, hψ, c, v, hv, h⟩ := h
    refine ⟨ψ, hψ, c, behind v 0, ?_, ?_⟩
    · rw [mem_ofPred_eq, norm_behind_zero]
      exact mem_closedBall_zero_iff.1 hv
    · rw [thicken_behind_zero, h]
  obtain ⟨q, rfl⟩ := R.surjective_toFront y
  rw [frontFace_toFront, toBody_eq_toBody_iff] at h
  obtain h | ⟨ψ, hψ, c, v, hv, h1, h2⟩ := h
  · exact ⟨q, h, rfl⟩
  · have hv0 : v = behind (face v) 0 := by
      refine ext_face (by simp) ?_
      have h3 : (halfInvert v).1 0 = 0 := by simpa using (congrArg (fun x => x.1 0) h2).symm
      rw [val_halfInvert] at h3
      have h4 := val_ne_zero_of_mem_halfShell hv
      simpa [h4] using h3
    rw [hv0] at hv h1 h2
    rw [halfShell, mem_ofPred_eq, norm_behind_zero] at hv
    rw [thicken_behind_zero] at h1
    rw [halfInvert_behind_zero, thicken_behind_zero] at h2
    exact ⟨⟨_, hout _ h1.symm⟩, h1, toFront_eq_toFront_iff.2
      (Or.inr ⟨ψ, hψ, c, face v, hv, rfl, by simpa using congrArg face h2⟩)⟩

variable {s t : ℕ} {W W' : Handlebody s t}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- **Cancelling pairs.**  The total space of a relative 2-handlebody is also a total space of the
handlebody with one cancelling pair more. -/
theorem Handlebody.IsCancellingPair.exists_isTotalSpace (h : W.IsCancellingPair W')
    (hX : W.IsTotalSpace o T f k) :
    ∃ (T' : Fin (1 + n) → Circle × EuclideanHalfSpace 3 → W'.region.Body)
      (f' : W'.region.Body → X) (k' : Fin (1 + n) → ℂ × Kirby.UnknotZeroTrace.Disc → X),
      W'.IsTotalSpace o T' f' k' := by
  obtain ⟨φ, hφ, hh, hV, hd, b, hb, ⟨γ, hγ, hrun⟩, hdb, htr⟩ := h
  obtain ⟨hf, hf'⟩ := Handlebody.notMem_feet hφ hh hV
  have hφ' : φ ∈ W'.region.feet := hf' ▸ mem_insert _ _
  have hc : W'.region.carrier = W.region.carrier := congrArg slab hh
  have hm : ∀ c, ∀ v ∈ closedBall (0 : Space) 2, φ c v ∈ W.region.carrier := fun c v hv =>
    hc ▸ W'.mem_slab φ (hV ▸ mem_insert _ _) c v hv
  obtain ⟨β, g, hg, hβ, hgb, hgo⟩ := Region.exists_isOneHandleAttachment hf hc hf' hm
  -- the half tube over the band
  obtain ⟨o₀, -⟩ := W'.region.exists_orientation (Module.finBasis ℝ Space).orientation
  obtain ⟨τ, h1, h2, h3⟩ := exists_tubes o₀ finrank_euclideanSpace_fin hb
  obtain ⟨S, hS, hSτ⟩ := W'.region.exists_halfTubes h1 h2
  have hSb : ∀ s t : ℝ, |t| ≤ 1 → S 0 (Circle.exp (2 * Real.pi * s), ⟨!₂[0, t, 0], le_rfl⟩) =
      W'.region.frontFace (b (s, t)) := fun s t ht => by rw [hSτ _ _ _ ht, h3 _ _ _ ht]
  have hSset : {x | ∃ u, ∃ t ∈ Icc (-1 : ℝ) 1, S 0 (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} =
      W'.region.frontFace '' bandSet fun _ : Fin 1 => b := by
    ext x
    constructor
    · rintro ⟨u, r, hr, rfl⟩
      refine ⟨_, ⟨0, (u : ℂ).arg / (2 * Real.pi), r, abs_le.2 hr, rfl⟩, ?_⟩
      rw [← hSb _ _ (abs_le.2 hr), mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    · rintro ⟨_, ⟨i, s, r, hr, rfl⟩, rfl⟩
      exact ⟨_, r, abs_le.1 hr, hSb s r hr⟩
  -- the feet of the new handle
  have hmem : ∀ c, ∀ v : EuclideanHalfSpace 4, ‖v.1‖ ≤ 2 → thicken (φ c) v ∈ W.region.back := by
    refine fun c v hv => ⟨?_, fun h => ?_⟩
    · rw [mem_ofPred_eq, face_thicken]
      exact hm c _ (face_mem_closedBall hv)
    · simp only [mem_iUnion] at h
      obtain ⟨ψ, hψ, d, w, hw, e⟩ := h
      exact hf ((W'.region.isFeet.thicken_injective (hf' ▸ mem_insert_of_mem _ hψ) hφ'
        (hw.trans (by norm_num)) hv e).1 ▸ hψ)
  have hmem' : ∀ c, ∀ v ∈ halfShell, thicken (φ c) v ∈ W'.region.back := by
    refine fun c v hv => ⟨hc ▸ (hmem c v hv.2.le).1, fun h => ?_⟩
    simp only [mem_iUnion] at h
    obtain ⟨ψ, hψ, d, w, hw, e⟩ := h
    obtain ⟨-, -, rfl⟩ := W'.region.isFeet.thicken_injective hψ hφ' (hw.trans (by norm_num))
      hv.2.le e
    exact absurd hv.1 (not_lt.2 hw)
  have hgβ : ∀ c v (hv : v ∈ halfShell), g (β c v) = W'.region.toBody ⟨_, hmem' c v hv⟩ :=
    fun c v hv => by rw [hβ c v (hmem c v hv.2.le), hgb]
  -- the framed link off the new handle
  have hlink : ∀ x ∈ W.link, ∃ p : W'.region.outside, (p : Space) ∈ W.trace ∧
      g (W.region.frontFace x) = W'.region.frontFace (W'.region.toFront p) := by
    intro x hx
    obtain ⟨p, rfl⟩ := W.region.surjective_toFront x
    have hp : (p : Space) ∈ W.trace := Region.coe_mem_trace_iff.2 hx
    have hp' : (p : Space) ∈ W'.region.outside := by
      refine ⟨hc ▸ p.2.1, fun h => ?_⟩
      simp only [mem_iUnion] at h
      obtain ⟨ψ, hψ, c, v, hv, e⟩ := h
      obtain rfl | hψ := hf' ▸ hψ
      · exact disjoint_left.1 hd hp ⟨_, rfl, c, v, closedBall_subset_closedBall (by norm_num) hv, e⟩
      · exact p.2.2 (mem_biUnion hψ (mem_iUnion.2 ⟨c, v, hv, e⟩))
    exact ⟨⟨p, hp'⟩, hp, hgb _ _ (W'.region.behind_mem_back hp')⟩
  have hT : ∀ i u, ∀ r ∈ Icc (-1 : ℝ) 1, ∃ x ∈ W.link,
      W.region.frontFace x = T i (u, ⟨!₂[0, r, 0], le_rfl⟩) := fun i u r hr =>
    hX.link_eq.ge ⟨i, u, r, hr, rfl⟩
  -- the band runs once through the new handle
  have hnorm : ∀ s r : ℝ, ‖(2 : ℝ) ^ (4 * s) • γ r‖ = 2 ^ (4 * s) := fun s r => by
    rw [norm_smul, hγ, mul_one, Real.norm_of_nonneg (by positivity)]
  have hrun' : ∀ s r : ℝ, |s| < 1 / 4 → |r| ≤ 1 →
      g (β false (behind ((2 : ℝ) ^ (4 * s) • γ r) 0)) =
        S 0 (Circle.exp (2 * Real.pi * s), ⟨!₂[0, r, 0], le_rfl⟩) := by
    intro s r hs hr
    have hv : (2 : ℝ) ^ (4 * s) • γ r ∈ shell := by
      rw [shell, mem_ofPred_eq, hnorm]
      obtain ⟨h1, h2⟩ := abs_lt.1 hs
      constructor
      · calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by norm_num [Real.rpow_neg_one]
          _ < _ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      · calc (2 : ℝ) ^ (4 * s) < 2 ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
          _ = 2 := Real.rpow_one 2
    obtain ⟨hp, e⟩ := (hrun s r (hs.le.trans (by norm_num)) hr _ hv).2 ⟨hs, rfl⟩
    rw [hSb s r hr, ← mem_singleton_iff.1 e, hgβ _ _ (by
      rwa [halfShell, mem_ofPred_eq, norm_behind_zero])]
    exact congrArg W'.region.toBody (Subtype.ext (thicken_behind_zero _ _))
  have honce : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, ‖v.1‖ = 1 →
      g (β false v) ≠ S 0 (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩) := by
    intro s hs v hv e
    have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace 3) = ⟨!₂[0, 0, 0], le_rfl⟩ :=
      Subtype.ext (by ext i; fin_cases i <;> rfl)
    rw [h0, hSb s 0 (by simp), hgβ _ _ ⟨by rw [hv]; norm_num, by rw [hv]; norm_num⟩] at e
    obtain ⟨p, hp, ep⟩ := Region.exists_toFront_eq e
    have hv0 : v = behind (face v) 0 :=
      ext_face (by simp) (by simpa using congrArg (fun x => x.1 0) hp)
    have hv1 : ‖face v‖ = 1 := by rw [← norm_behind_zero, ← hv0, hv]
    have hp' : φ false (face v) = p := by simpa using congrArg face hp
    obtain ⟨s', hs', hs0, e'⟩ : ∃ s', |s'| ≤ 1 / 2 ∧ s' ≠ 0 ∧ b (s', 0) = b (s, 0) := by
      obtain h | h := le_total s (1 / 2)
      · exact ⟨s, abs_le.2 ⟨by linarith [hs.1], h⟩, hs.1.ne', rfl⟩
      · refine ⟨s - 1, abs_le.2 ⟨by linarith, by linarith [hs.2]⟩, (sub_neg.2 hs.2).ne, ?_⟩
        simpa using (hb.2.1 0 (s - 1) 0).symm
    have h1 := ((hrun s' 0 hs' (by simp) (face v) ⟨by rw [hv1]; norm_num, by
      rw [hv1]; norm_num⟩).1 (hp' ▸ Region.coe_mem_trace_iff.2 (ep.trans e'.symm))).2
    have h2 : (2 : ℝ) ^ (4 * s') = 2 ^ (0 : ℝ) := by
      rw [← hnorm s' 0, ← h1, hv1, Real.rpow_zero]
    exact hs0 (by simpa using (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h2)
  have hβT : ∀ c v, ‖v.1‖ ≤ 1 → ∀ i u, ∀ r ∈ Icc (-1 : ℝ) 1,
      β c v ≠ T i (u, ⟨!₂[0, r, 0], le_rfl⟩) := by
    intro c v hv i u r hr e
    obtain ⟨x, hx, e'⟩ := hT i u r hr
    rw [← e', hβ c v (hmem c v (hv.trans (by norm_num)))] at e
    obtain ⟨p, hp, rfl⟩ := Region.exists_toFront_eq e
    refine disjoint_left.1 hd (Region.coe_mem_trace_iff.2 hx) ⟨φ, rfl, c, face v, ?_, ?_⟩
    · exact face_mem_closedBall (hv.trans (by norm_num))
    · simpa using congrArg face hp
  have hTS : ∀ i u, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ u', ∀ r' ∈ Icc (-1 : ℝ) 1,
      g (T i (u, ⟨!₂[0, r, 0], le_rfl⟩)) ≠ S 0 (u', ⟨!₂[0, r', 0], le_rfl⟩) := by
    intro i u r hr u' r' hr' e
    obtain ⟨x, hx, e'⟩ := hT i u r hr
    obtain ⟨p, hp, ep⟩ := hlink x hx
    obtain ⟨y, hy, ey⟩ := hSset.le ⟨u', r', hr', rfl⟩
    rw [← e', ep, ← ey] at e
    exact disjoint_left.1 hdb hp (Region.coe_mem_trace_iff.2 (W'.region.injective_frontFace e ▸ hy))
  obtain ⟨T', f', k', hT', hX', hl, ho⟩ := hg.exists_isTwoHandleAttachment
    ⟨fun _ => hS.isLocalDiffeomorph 0, fun i j p q h => ⟨Subsingleton.elim i j,
      (hS.injective 0 0 p q h).2⟩⟩ hγ hrun' honce hX.isHalfTubeFamily hX.isTwoHandleAttachment hβT
    hTS hgo hX.preservesAt
  refine ⟨T', f', k', hT', ?_, hX', ho⟩
  rw [hl, hSset, ← hX.link_eq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, rfl⟩ := W'.region.surjective_toFront x
    obtain hp | hp := htr.le (Region.coe_mem_trace_iff.2 hx)
    · obtain ⟨hp, hpx⟩ := hp
      exact Or.inr ⟨_, ⟨_, hpx, rfl⟩, hgb _ _ (W'.region.behind_mem_back p.2)⟩
    · exact Or.inl ⟨_, Region.coe_mem_trace_iff.1 hp, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · obtain ⟨p, rfl⟩ := W'.region.surjective_toFront x
      exact ⟨_, Region.coe_mem_trace_iff.1 (htr.ge (Or.inr (Region.coe_mem_trace_iff.2 hx))), rfl⟩
    · obtain ⟨p, hp, e⟩ := hlink x hx
      exact ⟨_, Region.coe_mem_trace_iff.1 (htr.ge (Or.inl hp)), e.symm⟩

end FurtherNotions.RelativeHandlebody

end
