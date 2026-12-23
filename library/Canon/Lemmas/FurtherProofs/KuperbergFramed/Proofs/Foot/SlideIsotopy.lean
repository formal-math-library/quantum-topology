/-
The isotopy of a slide: the foot of a handle walks over a line and back around a loop.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.CutFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Foot.Cap
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Foot.Walk

/-!
# The isotopy of a slide

A handlebody is cut along a disc, and the cut leaves two caps on the new surface. Another circle of
the surface passes the rim of the disc in a line. One of the caps walks over this line and back to
its place. This carries the line to its image under the slide.

## Main results

* `FurtherProofs.KuperbergFramed.exists_slideIsotopy`: the isotopy for all thin slabs.
-/

open Set Filter Metric Function Manifold Canon.Chartwise
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {κ : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M} {c : ℂ → M} {L N : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Thin cylinders over a compact set are in any neighbourhood of it. -/
theorem eventually_prod_Icc_subset {s : Set ℂ} (hs : IsCompact s) {W : Set (ℂ × ℝ)} (hW : IsOpen W)
    (hsW : s ×ˢ {0} ⊆ W) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ×ˢ Icc (-ε) ε ⊆ W := by
  obtain ⟨τ, hτ, h1⟩ := exists_prod_Icc_subset hs hW hsW
  filter_upwards [Ioc_mem_nhdsGT hτ] with ε hε using h1 ε hε.2

/-- A thin slab around the middle disc is off a closed set which does not meet the disc. -/
theorem eventually_disjoint_slab (he : IsMeridianChart κ e) (hL : IsClosed L)
    (hLe : Disjoint L (meridianDisc e)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint L (e '' (closedBall 0 1 ×ˢ Icc (-ε) ε)) := by
  have h1 : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e.source ∩ e ⁻¹' Lᶜ := fun q hq =>
    ⟨he.disc_subset hq, fun h2 => hLe.le_bot ⟨h2, mem_image_of_mem e hq⟩⟩
  filter_upwards [eventually_prod_Icc_subset (isCompact_closedBall 0 1)
    (e.isOpen_inter_preimage hL.isOpen_compl) h1] with ε hε
  rw [disjoint_right]
  rintro _ ⟨q, hq, rfl⟩
  exact (hε hq).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The rim of a thin slab in the coordinates of the surface. -/
theorem eventually_forall_rim (hrim : ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (sphere 0 1 ×ˢ {0}),
      ‖q.1‖ = 1 → e q = c ((1 + q.2) • q.1)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (w : ℂ) (s : ℝ), ‖w‖ = 1 → |s| ≤ ε → e (w, s) = c ((1 + s) • w) := by
  obtain ⟨W, hW, hsW, h1⟩ := eventually_nhdsSet_iff_exists.1 hrim
  filter_upwards [eventually_prod_Icc_subset (isCompact_sphere 0 1) hW hsW] with ε hε w s hw hs
  exact h1 (w, s) (hε ⟨mem_sphere_zero_iff_norm.2 hw, abs_le.1 hs⟩) hw

/-- The disc of radius `10` is the ring of a slide and the open unit disc. -/
theorem mem_slideRing_union_ball {z : ℂ} (hz : ‖z‖ < 10) : z ∈ slideRing ∪ ball 0 1 := by
  by_cases h1 : ‖z‖ < 1
  · exact .inr (mem_ball_zero_iff.2 h1)
  · exact .inl ⟨by linarith, hz⟩

/-- The line and its image after the push leave the ring together. -/
theorem slideProfile_mem_slideRing {y : ℝ} (hy : (⟨2, y⟩ : ℂ) ∈ slideRing) :
    (⟨slideProfile y, y⟩ : ℂ) ∈ slideRing := by
  refine ⟨by linarith [two_le_norm_slideProfile y], lt_of_le_of_lt ?_ hy.2⟩
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_mk, Complex.normSq_mk]
  have := slideProfile_mem y
  nlinarith [this.1, this.2]

theorem line_mem_slideRing {v : ℂ} (hv : v ∈ slideRing) (h : v.re = slideProfile v.im) :
    (⟨2, v.im⟩ : ℂ) ∈ slideRing := by
  rcases le_or_gt 3 |v.im| with h1 | h1
  · rwa [← slideProfile_of_ge h1, ← h]
  · have h2 := Complex.norm_le_abs_re_add_abs_im ⟨2, v.im⟩
    have h3 := Complex.abs_re_le_norm ⟨2, v.im⟩
    norm_num at h2 h3
    exact ⟨by linarith, by linarith⟩

/-- **The isotopy of a slide.** A handlebody `0 ≤ κ` is cut along a disc. One foot of the handle
walks over a line of the surface of the cut handlebody and back around a closed loop. -/
theorem exists_slideIsotopy [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ)
    (hreg : ∀ p, κ p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) κ p ≠ 0) (he : IsMeridianChart κ e)
    (hc : IsLevelPlane κ slideRing c) (hrim : ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (sphere 0 1 ×ˢ {0}),
      ‖q.1‖ = 1 → e q = c ((1 + q.2) • q.1)) (hL : IsClosed L) (hN : IsClosed N)
    (hLe : Disjoint L (meridianDisc e)) (hNe : Disjoint N (meridianDisc e))
    (hLc : ∀ z ∈ slideRing, ‖z‖ ≤ 5 → c z ∉ L)
    (hNc : ∀ z ∈ slideRing, c z ∈ N ↔ z.re = slideProfile z.im)
    (hjoin : JoinedIn ({p | κ p = 0} \ (L ∪ N ∪ c '' sphere 0 1)) (c (-3)) (c (3 / 2))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (k : M → ℝ) (Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) ∧
      (∀ p ∉ e '' (closedBall 0 1 ×ˢ Icc (-ε) ε), SignType.sign (k p) = SignType.sign (κ p)) ∧
      (∀ᶠ q : ℂ × ℝ in 𝓝ˢ (closedBall 0 1 ×ˢ Icc (-ε) ε),
        q ∈ e.source ∧ k (e q) = capHeight ε q.2 - ‖q.1‖ ^ 2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ (∀ t p, SignType.sign (k (Φ t p)) = SignType.sign (k p)) ∧
      (∀ᶠ p in 𝓝ˢ (L ∪ c '' sphere 0 1), ∀ t, Φ t p = p) ∧
      (∀ p ∈ e '' (closedBall 0 1 ×ˢ Icc (-ε) ε), k p = 0 → ∀ᶠ q in 𝓝 p, Φ 1 q = q) ∧
      (∀ p ∈ N, κ p = 0 → p ∉ c '' slideRing → Φ 1 p = p) ∧
      ∀ y : ℝ, (⟨2, y⟩ : ℂ) ∈ slideRing → Φ 1 (c ⟨2, y⟩) = c ⟨slideProfile y, y⟩ := by
  have hsph : sphere (0 : ℂ) 1 ⊆ slideRing := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩
  have hsphe : ∀ w : ℂ, ‖w‖ = 1 → e (w, 0) = c w := fun w hw => by
    have h1 := eventually_nhdsSet_iff_forall.1 hrim (w, 0) ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩
    simpa using h1.self_of_nhds hw
  -- the path
  set P : Set M := range hjoin.somePath with hP
  have hPc : IsCompact P := isCompact_range hjoin.somePath.continuous
  have hPmem : ∀ p ∈ P, κ p = 0 ∧ p ∉ L ∧ p ∉ N ∧ p ∉ c '' sphere 0 1 := by
    rintro _ ⟨t, rfl⟩
    have h1 := hjoin.somePath_mem t
    exact ⟨h1.1, fun h2 => h1.2 (.inl (.inl h2)), fun h2 => h1.2 (.inl (.inr h2)),
      fun h2 => h1.2 (.inr h2)⟩
  have hPe : Disjoint P (meridianDisc e) := disjoint_left.2 fun p hp hpe => by
    obtain ⟨⟨w, s⟩, hq, rfl⟩ := hpe
    obtain rfl : s = 0 := hq.2
    have h1 := (he.eq_zero_iff _ (he.disc_subset hq)).1 (hPmem _ hp).1
    exact (hPmem _ hp).2.2.2 ⟨w, mem_sphere_zero_iff_norm.2 h1, (hsphe w h1).symm⟩
  filter_upwards [exists_cutFunction hκ hreg he, exists_cappedPlane hc hsph he hrim,
    eventually_disjoint_slab he hL hLe, eventually_disjoint_slab he hN hNe,
    eventually_disjoint_slab he hPc.isClosed hPe, eventually_forall_rim hrim,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε h1 hcap hLS hNS hPS hrimε hε
  obtain ⟨k, hk, hkreg, hsign, hform⟩ := h1
  have hform' : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε,
      q ∈ e.source ∧ k (e q) = capHeight ε q.2 - ‖q.1‖ ^ 2 := fun q hq =>
    (eventually_nhdsSet_iff_forall.1 hform q hq).self_of_nhds
  obtain ⟨c', hc', hcc', himg⟩ := hcap k hsign fun w s hw hs =>
    (hform' (w, s) ⟨mem_closedBall_zero_iff.2 hw, abs_le.1 hs⟩).2
  set S : Set M := e '' (closedBall 0 1 ×ˢ Icc (-ε) ε) with hS
  set U : Set ℂ := slideRing ∪ ball 0 1 with hU
  have hupper : ∀ {p : M}, p ∈ e '' (closedBall 0 1 ×ˢ Icc 0 ε) → p ∈ S := fun hp =>
    image_mono (prod_mono_right (Icc_subset_Icc_left (by linarith [hε.1]))) hp
  -- a point of the plane is in the ring or on the upper cap
  have hcases : ∀ z ∈ U, (z ∈ slideRing ∧ 1 + ε ≤ ‖z‖ ∧ c' z = c z) ∨
      (‖z‖ < 1 + ε ∧ c' z ∈ e '' (closedBall 0 1 ×ˢ Icc 0 ε)) := fun z hz => by
    rcases le_or_gt (1 + ε) ‖z‖ with h1 | h1
    · have h2 : z ∈ slideRing := hz.resolve_right fun h2 => by
        linarith [mem_ball_zero_iff.1 h2, hε.1]
      exact .inl ⟨h2, h1, hcc' z h2 h1⟩
    · exact .inr ⟨h1, (himg.subset (mem_image_of_mem c' (mem_closedBall_zero_iff.2 h1.le))).2⟩
  -- the closed set at which the isotopy rests
  set D : Set M := {p | k p = 0} ∩ e '' (closedBall 0 1 ×ˢ Icc (-ε) 0) with hD
  have hlower : Icc (-ε) 0 ⊆ Icc (-ε) ε := Icc_subset_Icc_right hε.1.le
  have hDcl : IsClosed D := by
    refine (isClosed_eq hk.continuous continuous_const).inter (IsCompact.isClosed ?_)
    exact ((isCompact_closedBall 0 1).prod isCompact_Icc).image_of_continuousOn
      (e.continuousOn.mono fun q hq => (hform' q ⟨hq.1, hlower hq.2⟩).1)
  have hcsph : IsClosed (c '' sphere 0 1) := ((isCompact_sphere 0 1).image_of_continuousOn
    (hc.contMDiffOn.continuousOn.mono hsph)).isClosed
  have hksph : ∀ p ∈ c '' sphere 0 1, k p ≠ 0 := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hw
    rw [← hsphe w h1, (hform' (w, 0) ⟨mem_closedBall_zero_iff.2 h1.le, by
      constructor <;> linarith [hε.1]⟩).2, capHeight_of_le hε.1 (by
        rw [abs_zero]; linarith [hε.1]), h1]
    norm_num
  have hoff : ∀ z ∈ U, ‖z‖ ≤ 5 → c' z ∉ L ∪ c '' sphere 0 1 ∪ D := fun z hz hz5 => by
    have hkz : k (c' z) = 0 := hc'.apply_eq_zero z hz
    rintro ((h1 | h1) | ⟨-, h1⟩)
    · rcases hcases z hz with ⟨h2, -, h3⟩ | ⟨-, h3⟩
      · exact hLc z h2 hz5 (h3 ▸ h1)
      · exact hLS.le_bot ⟨h1, hupper h3⟩
    · exact hksph _ h1 hkz
    · obtain ⟨⟨w, s⟩, hq, h1⟩ := h1
      have hqs := hform' _ ⟨hq.1, hlower hq.2⟩
      rcases hcases z hz with ⟨h2, h3, h4⟩ | ⟨-, ⟨w', s'⟩, hq', h3⟩
      · rw [h4] at h1
        have h5 := (he.eq_zero_iff _ hqs.1).1 (h1 ▸ hc.apply_eq_zero z h2)
        rw [hrimε w s h5 (abs_le.2 (hlower hq.2))] at h1
        have h6 : ‖(1 + s) • w‖ = 1 + s := by
          rw [norm_smul, h5, mul_one, Real.norm_of_nonneg (by linarith [hq.2.1, hε.2])]
        have h7 := hc.injOn ⟨by rw [h6]; linarith [hq.2.1, hε.2], by rw [h6]; linarith [hq.2.2]⟩
          h2 h1
        rw [← h7, h6] at h3
        linarith [hq.2.2, hε.1]
      · have h4 := e.injOn hqs.1 (hform' _ ⟨hq'.1, by linarith [hq'.2.1, hε.1], hq'.2.2⟩).1
          (h1.trans h3.symm)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h4
        obtain rfl : s = 0 := le_antisymm hq.2.2 hq'.2.1
        rw [← h1, hqs.2, capHeight_of_le hε.1 (by rw [abs_zero]; linarith [hε.1])] at hkz
        nlinarith [norm_nonneg w]
  have hNc' : ∀ z ∈ U, c' z ∈ N ↔ z.re = slideProfile z.im := fun z hz => by
    rcases hcases z hz with ⟨h2, -, h3⟩ | ⟨h2, h3⟩
    · rw [h3, hNc z h2]
    · refine iff_of_false (fun h4 => hNS.le_bot ⟨h4, hupper h3⟩) fun h4 => ?_
      have h5 := two_le_norm_slideProfile z.im
      rw [← h4, Complex.eta] at h5
      linarith [hε.2]
  -- pieces of the real axis and the path join the two places of the foot
  have haxis : ∀ a b : ℝ, (∀ t ∈ Icc a b, |t| ≤ 5 ∧ t ≠ -2) →
      IsPreconnected ((fun t : ℝ => c' t) '' Icc a b) ∧
      (fun t : ℝ => c' t) '' Icc a b ⊆ {p | k p = 0} \ (L ∪ c '' sphere 0 1 ∪ D ∪ N) := by
    intro a b hab
    have h1 : ∀ t ∈ Icc a b, (t : ℂ) ∈ U := fun t ht => mem_slideRing_union_ball (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [(hab t ht).1])
    refine ⟨isPreconnected_Icc.image _ (hc'.contMDiffOn.continuousOn.comp
      Complex.continuous_ofReal.continuousOn h1), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hc'.apply_eq_zero _ (h1 t ht), not_or.2 ⟨hoff _ (h1 t ht) ?_, fun h2 => ?_⟩⟩
    · rw [Complex.norm_real]
      exact (hab t ht).1
    · have h3 := (hNc' _ (h1 t ht)).1 h2
      rw [Complex.ofReal_im, Complex.ofReal_re, slideProfile_of_le (by simp)] at h3
      exact (hab t ht).2 h3
  have hPY : P ⊆ {p | k p = 0} \ (L ∪ c '' sphere 0 1 ∪ D ∪ N) := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hPmem p hp
    have h5 : p ∉ S := fun h5 => hPS.le_bot ⟨hp, h5⟩
    refine ⟨sign_eq_zero_iff.1 ((hsign p h5).trans (by rw [h1, sign_zero])), ?_⟩
    rintro (((h6 | h6) | h6) | h6)
    exacts [h2 h6, h4 h6, h5 (image_mono (prod_mono_right hlower) h6.2), h3 h6]
  have hcomp : ∀ᶠ x : ℝ in 𝓝[<] (-2), c' x ∈
      connectedComponentIn ({p | k p = 0} \ (L ∪ c '' sphere 0 1 ∪ D ∪ N)) (c' 0) := by
    filter_upwards [Ioo_mem_nhdsLT (show (-3 : ℝ) < -2 by norm_num)] with x hx
    obtain ⟨h1, h1'⟩ := haxis (-3) x fun t ht => ⟨abs_le.2 ⟨by linarith [ht.1], by
      linarith [ht.2, hx.2]⟩, by linarith [ht.2, hx.2]⟩
    obtain ⟨h2, h2'⟩ := haxis 0 (3 / 2) fun t ht => ⟨abs_le.2 ⟨by linarith [ht.1], by
      linarith [ht.2]⟩, by linarith [ht.1]⟩
    have hP1 : c' ((-3 : ℝ) : ℂ) ∈ P := by
      rw [hcc' _ (by constructor <;> norm_num) (by norm_num; linarith [hε.2])]
      exact ⟨0, by simp⟩
    have hP2 : c' ((3 / 2 : ℝ) : ℂ) ∈ P := by
      rw [hcc' _ (by constructor <;> norm_num) (by norm_num; linarith [hε.2])]
      exact ⟨1, by simp⟩
    have hm1 : c' (-3 : ℝ) ∈ (fun t : ℝ => c' t) '' Icc (-3) x := ⟨-3, ⟨le_rfl, hx.1.le⟩, rfl⟩
    have hm2 : c' (3 / 2 : ℝ) ∈ (fun t : ℝ => c' t) '' Icc 0 (3 / 2) :=
      ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
    have h3 := (h1.union _ hm1 hP1 (isPreconnected_range hjoin.somePath.continuous)).union _
      (.inr hP2) hm2 h2
    exact h3.subset_connectedComponentIn (.inr ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩)
      (union_subset (union_subset h1' hPY) h2') (.inl (.inl ⟨x, ⟨hx.1.le, le_rfl⟩, rfl⟩))
  have hregion : ∀ z : ℂ, slideProfile z.im ≤ z.re → z.re ≤ 2 → |z.im| ≤ 3 →
      c' z ∉ L ∪ c '' sphere 0 1 ∪ D := fun z h1 h2 h3 => by
    have h4 := Complex.norm_le_abs_re_add_abs_im z
    have h5 : |z.re| ≤ 2 := abs_le.2 ⟨(slideProfile_mem z.im).1.trans h1, h2⟩
    exact hoff z (mem_slideRing_union_ball (by linarith)) (by linarith)
  obtain ⟨Φ, hΦ, h0, hside, hfixL, hfixR, hfixN, hline⟩ := exists_footWalk o hk hkreg hc'
    (fun z hz => mem_slideRing_union_ball (by linarith [mem_closedBall_zero_iff.1 hz]))
    (show 1 + ε < 2 by linarith [hε.2]) ((hL.union hcsph).union hDcl) hN hregion hNc' hcomp
  refine ⟨k, Φ, hk, hkreg, hsign, hform, hΦ, h0, hside,
    hfixL.filter_mono (nhdsSet_mono subset_union_left), ?_, fun p hp hκp hpc => ?_, fun y hy => ?_⟩
  · rintro _ ⟨⟨w, s⟩, hq, rfl⟩ hkp
    rcases le_total 0 s with h1 | h1
    · exact eventually_nhdsSet_iff_forall.1 hfixR _
        (himg.superset ⟨hkp, mem_image_of_mem e ⟨hq.1, h1, hq.2.2⟩⟩)
    · exact (eventually_nhdsSet_iff_forall.1 hfixL _
        (.inr ⟨hkp, mem_image_of_mem e ⟨hq.1, hq.2.1, h1⟩⟩)).mono fun q hq => hq 1
  · have hpS : p ∉ S := fun h1 => hNS.le_bot ⟨hp, h1⟩
    refine hfixN p hp (sign_eq_zero_iff.1 ((hsign p hpS).trans (by rw [hκp, sign_zero]))) ?_
    rintro ⟨z, hz, rfl⟩
    rcases hcases z hz with ⟨h2, -, h3⟩ | ⟨-, h3⟩
    exacts [hpc (h3 ▸ mem_image_of_mem c h2), hpS (hupper h3)]
  · have h2 : ∀ z ∈ slideRing, 2 ≤ ‖z‖ → c' z = c z := fun z hz h2 =>
      hcc' z hz (by linarith [hε.2])
    have h3 := hline y (.inl hy)
    rwa [h2 _ hy (by simpa using Complex.abs_re_le_norm ⟨2, y⟩),
      h2 _ (slideProfile_mem_slideRing hy) (two_le_norm_slideProfile y)] at h3

end FurtherProofs.KuperbergFramed
