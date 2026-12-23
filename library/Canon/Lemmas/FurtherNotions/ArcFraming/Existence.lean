/-
Framings of the systems of curves of a three-manifold with given framed ends.
-/
import Canon.Lemmas.FurtherNotions.ArcFraming.Collar
import Canon.Lemmas.FurtherNotions.ArcFraming.Rectangle
import Canon.Lemmas.FurtherNotions.TransverseEnds.Regions
import Canon.Lemmas.Skein.CoreFraming

/-!
# Framings of curves with given framed ends

Let disjoint closed curves and arcs of a three-manifold run in its interior, and let the arcs end in
the centres of framed points, each framed point being used once, and leave the boundary strictly
inwards. Then there is a relative framed link with these framed points which is a framing of the
curves and respects the directions of the framed points.

A rectangle about each arc with the right end lines (`FurtherNotions.ArcFraming.exists_rectangle`) and a
band about each closed curve are embedded near the curves and the ends, and they are narrowed to
this neighbourhood.

## Main results

* `FurtherNotions.ArcFraming.exists_isRelFramingOf`: the framing.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ArcFraming

open Skein Skein.KRel Manifold FurtherNotions.TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Existence of framings.** Let `c i` be disjoint closed curves and `g j` disjoint arcs of a
three-manifold, all in the interior with the exception of the ends of the arcs. Let the arc `g j`
leave the boundary strictly inwards at its two ends, the centres of the framed points `τ j false`
and `τ j true`, and let every framed point be one of these. Then the system of curves has a framing
which respects the directions of the framed points. -/
theorem exists_isRelFramingOf (hE : Module.finrank ℝ E = 3) (hξ : IsFramedPoints I univ ξ)
    {c : Fin n → ℝ → W} (hc : Fibred.IsCoreSystem I c) {g : Fin m → ℝ → W}
    (hg : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (g j) (Icc 0 1))
    (hreg : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I (g j) s ≠ 0)
    (hint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (g j s))
    (hinj : ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, g j s = g j' s' → j = j' ∧ s = s')
    (hcg : ∀ i j s, ∀ s' ∈ Icc (0 : ℝ) 1, c i s ≠ g j s') {τ : Fin m → Bool → Fin k}
    (hτ : ∀ j e, ξ (τ j e) 0 = g j (endFlip e (0, 0)).1) (hsurj : ∀ i, ∃ j e, τ j e = i)
    (hin : ∀ j e f, IsSupportFunction I univ (ξ (τ j e) 0) f →
      0 < derivWithin (fun s => f (g j (endFlip e (s, 0)).1)) (Icc 0 1) 0) :
    ∃ L, IsRelFramingOf I univ ξ L
      {x | (∃ i s, c i s = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ g j s = x} := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hrb : regionBoundary I (univ : Set W) = I.boundary W := by
    simp [regionBoundary]
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hξb : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ I.boundary W := fun i t ht =>
    hrb ▸ hξ.2.2.2 i t ht
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE
  choose a ha hag haξ haimm hleave η hη hai using fun j =>
    exists_rectangle hE (hg j) (hreg j) (hint j) (ζ := fun e => ξ (τ j e)) (fun e => hξ.1 _)
      (fun e => hξ.2.1 _) (fun e => hξb _) (hτ j) (hin j)
  -- the points of the centre lines and of the end lines
  have haξ' : ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, a j (endFlip e (0, t)) = ξ (τ j e) t :=
    fun j e t ht => by rw [← haξ j e t ht, endGerm_apply]
  have hbd : ∀ j, ∀ q ∈ rectNear 0 0, a j q ∈ I.boundary W ↔ q.1 = 0 ∨ q.1 = 1 := by
    intro j q hq
    rcases eq_or_exists_endFlip_of_mem_rectNear hq with ⟨h1, h2⟩ | ⟨e, t, ht, rfl⟩
    · rw [h2, hag j _ (Ioo_subset_Icc_self h1)]
      exact iff_of_false (fun h => (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 h
        (hint j _ h1)) (not_or.2 ⟨h1.1.ne', h1.2.ne⟩)
    · rw [haξ' j e t ht]
      exact iff_of_true (hξb _ t ht) ((endFlip_fst_eq_iff e _).2 (Or.inl rfl))
  have hainj : ∀ j j', ∀ q ∈ rectNear 0 0, ∀ q' ∈ rectNear 0 0, a j q = a j' q' →
      j = j' ∧ q = q' := by
    intro j j' q hq q' hq' h
    have h0 : (q.1 = 0 ∨ q.1 = 1) ↔ (q'.1 = 0 ∨ q'.1 = 1) := by
      rw [← hbd j q hq, ← hbd j' q' hq', h]
    rcases eq_or_exists_endFlip_of_mem_rectNear hq with ⟨h1, h2⟩ | ⟨e, t, ht, rfl⟩
    · have h1' : ¬ (q.1 = 0 ∨ q.1 = 1) := not_or.2 ⟨h1.1.ne', h1.2.ne⟩
      rcases eq_or_exists_endFlip_of_mem_rectNear hq' with ⟨h3, h4⟩ | ⟨e', t', ht', rfl⟩
      · rw [h2, h4, hag j _ (Ioo_subset_Icc_self h1), hag j' _ (Ioo_subset_Icc_self h3)] at h
        obtain ⟨h5, h6⟩ := hinj j j' _ (Ioo_subset_Icc_self h1) _ (Ioo_subset_Icc_self h3) h
        exact ⟨h5, by rw [h2, h4, h6]⟩
      · exact absurd (h0.2 ((endFlip_fst_eq_iff e' _).2 (Or.inl rfl))) h1'
    · rcases eq_or_exists_endFlip_of_mem_rectNear hq' with ⟨h3, h4⟩ | ⟨e', t', ht', rfl⟩
      · exact absurd (h0.1 ((endFlip_fst_eq_iff e _).2 (Or.inl rfl)))
          (not_or.2 ⟨h3.1.ne', h3.2.ne⟩)
      · rw [haξ' j e t ht, haξ' j' e' t' ht'] at h
        obtain ⟨h5, rfl⟩ := hξ.2.2.1 _ _ t ht t' ht' h
        have h6 := hinj j j' _ (endFlip_mem ⟨left_mem_Icc.2 zero_le_one, h00⟩).1 _
          (endFlip_mem ⟨left_mem_Icc.2 zero_le_one, h00⟩).1 ((hτ j e).symm.trans (h5 ▸ hτ j' e'))
        obtain rfl : e = e' := by
          cases e <;> cases e' <;> simp [endFlip] at h6 ⊢
        exact ⟨h6.1, rfl⟩
  have hgerm : IsRelLinkParamOn I univ ξ 0 0 b a := by
    refine ⟨hb.1, hb.2.1, fun i s t ht => hb.2.2.1 i s t (ht.trans zero_le_one),
      fun i i' s t s' t' ht ht' => hb.2.2.2.1 i i' s t s' t' (ht.trans zero_le_one)
        (ht'.trans zero_le_one), fun i s t ht => ⟨?_, hb.2.2.2.2 i s t (ht.trans zero_le_one)⟩,
      ha, haimm, hainj, fun i j s t ht q hq h => ?_,
      fun j q hq => ⟨mem_univ _, hrb ▸ hbd j q hq⟩,
      fun j => ⟨τ j false, τ j true, fun t ht => ⟨?_, ?_⟩⟩, fun i => ?_⟩
    · rw [interior_univ]
      exact mem_univ _
    · obtain rfl := abs_nonpos_iff.1 ht
      rw [hbc] at h
      rcases eq_or_exists_endFlip_of_mem_rectNear hq with ⟨h1, h2⟩ | ⟨e, t, ht, rfl⟩
      · rw [h2, hag j _ (Ioo_subset_Icc_self h1)] at h
        exact hcg i j s _ (Ioo_subset_Icc_self h1) h
      · rw [haξ' j e t ht] at h
        exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hξb _ t ht) (h ▸ hc.2.2.2.2 i s)
    · have h1 := haξ' j false (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
      rwa [show endFlip false (0, -t) = (0, t) from Prod.ext rfl (neg_neg t)] at h1
    · have h1 := haξ' j true t ht
      rwa [show endFlip true (0, t) = (1, t) from Prod.ext (sub_zero 1) rfl] at h1
    · obtain ⟨j, e, rfl⟩ := hsurj i
      refine ⟨j, ?_⟩
      have h1 := haξ' j e 0 h00
      cases e
      · exact Or.inl (by simpa [endFlip] using h1)
      · exact Or.inr (by simpa [endFlip] using h1)
  obtain ⟨ε, hε, hεη⟩ := NormalBand.exists_pos_forall_le η hη
  obtain ⟨δ, hδ, hcol⟩ := exists_pos_isRelLinkParamOn hgerm hε fun j q hq h h' =>
    ⟨mem_univ _, fun h'' => (I.isBoundaryPoint_iff_not_isInteriorPoint (a j q)).1
      (show a j q ∈ I.boundary W from hrb ▸ h'') (hai j q hq h (h'.imp
        (fun h => h.trans_le (hεη j)) fun h => by linarith [hεη j]))⟩
  -- thin the bands
  obtain ⟨w₀, hw₀, hon⟩ := exists_pos_forall_isRelLinkParamOn (b := fun _ => b) (a := fun _ => a)
    (fun i => (hb.1 i).comp contDiff_snd.contMDiff)
    (fun j => (ha j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) hδ fun _ _ => hcol
  have ht : IsTaper (min w₀ 1) (taperFun δ (min w₀ 1)) :=
    isTaper_taperFun (lt_min hw₀ one_pos) (min_le_right _ _)
  have hlink := (hon 0 (left_mem_Icc.2 zero_le_one)).isRelLinkParam_narrow ht (min_le_left _ _)
    fun σ _ h1 h2 => by
      rw [taperFun_eq hδ h1.le h2.le]
      exact min_le_left _ _
  have hw01 : ∀ s, taperFun δ (min w₀ 1) s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h1 := mul_le_one₀ (Real.smoothTransition.le_one (s / δ))
      (Real.smoothTransition.nonneg ((1 - s) / δ)) (Real.smoothTransition.le_one _)
    have h2 := mul_nonneg (Real.smoothTransition.nonneg (s / δ))
      (Real.smoothTransition.nonneg ((1 - s) / δ))
    have h3 : 0 ≤ 1 - min w₀ 1 := sub_nonneg.2 (min_le_right _ _)
    exact ⟨sub_nonneg.2 (mul_le_one₀ (sub_le_self _ ht.pos.le) h2 h1),
      sub_le_self _ (mul_nonneg h3 h2)⟩
  have htr : IsTransverseToBoundary I univ (narrowArc (fun _ => taperFun δ (min w₀ 1)) a) := by
    refine (isPushable_univ (K := ⋃ i, ξ i '' Icc (-1) 1) (isCompact_iUnion fun i =>
      isCompact_Icc.image_of_continuousOn (hξ.1 i).continuousOn)).isTransverseToBoundary
      (fun i t ht => mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩) hlink
      (leavesInwards_narrowArc (fun j => hleave j 0) ha ht.contDiff hw01 ht.width_zero ht.width_one)
  refine ⟨_, ⟨_, _, _, _, ⟨⟨fun _ => 1, fun _ => abs_one, ?_⟩, htr⟩, rfl⟩, _, _, _, _, hlink,
    rfl, ?_⟩
  · simpa using hlink
  ext z
  simp only [mem_ofPred_eq, thinBand_apply, narrowArc_apply, mul_zero, hbc]
  refine or_congr Iff.rfl (exists_congr fun j => exists_congr fun s => ?_)
  constructor
  · rintro ⟨h0, h1, rfl⟩
    exact ⟨h0, h1, hag j s ⟨h0, h1⟩⟩
  · rintro ⟨h0, h1, rfl⟩
    exact ⟨h0, h1, (hag j s ⟨h0, h1⟩).symm⟩

end FurtherNotions.ArcFraming
