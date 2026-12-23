/-
The foot of a handle walks around a loop.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DiscChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ImplantedIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Foot.LinePush
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Foot.Thickening
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SurfaceBalls

/-!
# The foot of a handle walks around a loop

A line of a plane in a surface is pushed over a disc of the plane.  The disc moves out of its place,
and it is brought back in the complement of the new line.

## Main results

* `FurtherProofs.KuperbergFramed.exists_surfacePush`: isotopies of a plane piece of a surface.
* `FurtherProofs.KuperbergFramed.exists_footWalk`: the walk.
-/

open Set Filter Metric Function Kuperberg Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A compact subset of a plane has a neighbourhood of the form of a cylinder in each open set. -/
private theorem exists_cylinder_subset {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsCompact S) {O : Set (X × ℝ)} (hO : IsOpen O) (h : ∀ z ∈ S, (z, 0) ∈ O) :
    ∃ δ > 0, cthickening δ S ×ˢ closedBall 0 δ ⊆ O := by
  obtain ⟨δ, hδ, hδO⟩ := (hS.prod isCompact_singleton).exists_cthickening_subset_open hO
    (fun q hq => by
      obtain ⟨z, s⟩ := q
      obtain rfl : s = 0 := hq.2
      exact h z hq.1)
  refine ⟨δ, hδ, fun q hq => hδO ?_⟩
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hS.cthickening_eq_biUnion_closedBall hδ.le ▸ hq.1)
  exact mem_cthickening_of_dist_le q (x, 0) δ _ ⟨hx, rfl⟩ (max_le hqx hq.2)

/-- An isotopy of the plane which keeps the horizontal lines keeps the order along them. -/
private theorem re_lt_re {A : ℝ × ℂ → ℂ} (hA : Continuous A) (hA0 : ∀ z, A (0, z) = z)
    (hAi : ∀ t, Injective fun z => A (t, z)) (hAr : ∀ t z, (A (t, z)).im = z.im) {z w : ℂ}
    (h : z.im = w.im) (hzw : z.re < w.re) : (A (1, z)).re < (A (1, w)).re := by
  let g : ℝ → ℝ := fun t => (A (t, w)).re - (A (t, z)).re
  have hg : Continuous g := by fun_prop
  by_contra! h1
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g 1) (g 0) from ⟨sub_nonpos.2 h1, by
      simp only [g, hA0]
      linarith⟩)
  have h2 : w = z := hAi t (Complex.ext (sub_eq_zero.1 ht) (by rw [hAr, hAr, h]))
  exact hzw.ne' (congrArg Complex.re h2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {k : M → ℝ} {c : ℂ → M}

/-- **An isotopy of a plane piece of a surface** extends to the manifold. -/
theorem exists_surfacePush {e : OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hs : ∀ q ∈ e.source, SignType.sign (k (e q)) = SignType.sign q.2) {A : ℝ × ℂ → ℂ}
    (hA : ContDiff ℝ ∞ A) {K : Set ℂ} (hK : IsCompact K) (hAK : ∀ t, ∀ z ∉ K, A (t, z) = z)
    (hA0 : ∀ z, A (0, z) = z) (hAA : ∀ s t z, A (s, A (t, z)) = A (s + t, z)) {L : Set M}
    (hL : IsClosed L) (hKL : ∀ z ∈ K, (z, 0) ∈ e.source ∧ e (z, 0) ∉ L) :
    ∃ Ψ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ t x, SignType.sign (k (Ψ t x)) = SignType.sign (k x)) ∧
      (∀ᶠ x in 𝓝ˢ L, ∀ t, Ψ t x = x) ∧
      (∀ t x, k x = 0 → (∀ z ∈ K, e (z, 0) ≠ x) → Ψ t x = x) ∧
      ∀ t z, (z, 0) ∈ e.source → Ψ t (e (z, 0)) = e (A (t, z), 0) := by
  obtain ⟨δ, hδ, hδO⟩ := exists_cylinder_subset hK (e.isOpen_inter_preimage hL.isOpen_compl) hKL
  have hKδ : K ×ˢ closedBall (0 : ℝ) δ ⊆ e.source ∩ e ⁻¹' Lᶜ :=
    (prod_mono (self_subset_cthickening K) Subset.rfl).trans hδO
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let σ : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => (A (q.1 * φ q.2.2, q.2.1), q.2.2)
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hσ : ContDiff ℝ ∞ σ :=
    (hA.comp ((contDiff_fst.mul (hφ.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hσK (t : ℝ) (q : ℂ × ℝ) (hq : q ∉ K ×ˢ closedBall (0 : ℝ) δ) : σ (t, q) = q := by
    refine Prod.ext ?_ rfl
    by_cases h : q.1 ∈ K
    · have h1 : φ q.2 = 0 := φ.zero_of_le_dist (not_le.1 fun h2 => hq ⟨h, h2⟩).le
      simp only [σ, h1, mul_zero, hA0]
    · exact hAK _ _ h
  have hσi (t : ℝ) (q : ℂ × ℝ) : σ (-t, σ (t, q)) = q := by
    refine Prod.ext ?_ rfl
    simp only [σ, hAA, neg_mul, neg_add_cancel, hA0]
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_implanted_isotopy he he' (hK.prod (isCompact_closedBall 0 δ))
    (fun q hq => (hKδ hq).1) hσ hσK (fun q => by simp [σ, hA0]) fun t => ⟨fun q => σ (-t, q),
      hσ.comp (contDiff_const.prodMk contDiff_id), hσi t, fun q => by simpa using hσi (-t) q⟩
  have hcl : IsClosed (e '' (K ×ˢ closedBall (0 : ℝ) δ)) :=
    ((hK.prod (isCompact_closedBall 0 δ)).image_of_continuousOn
      (e.continuousOn.mono fun q hq => (hKδ hq).1)).isClosed
  refine ⟨Ψ, h1, h2, fun t x => ?_, ?_, fun t x hx hKx => h3 t x ?_, fun t z hz => ?_⟩
  · by_cases hx : x ∈ e '' (K ×ˢ closedBall (0 : ℝ) δ)
    · obtain ⟨q, hq, rfl⟩ := hx
      have h5 : σ (t, q) ∈ e.source := by
        by_contra h5
        have h6 := hσK (-t) _ fun h => h5 (hKδ h).1
        rw [hσi] at h6
        exact h5 (h6 ▸ (hKδ hq).1)
      rw [h4 t q (hKδ hq).1, hs _ h5, hs _ (hKδ hq).1]
    · rw [h3 t x hx]
  · refine mem_of_superset (hcl.isOpen_compl.mem_nhdsSet.2 ?_) fun x hx t => h3 t x hx
    rintro x hx ⟨q, hq, rfl⟩
    exact (hKδ hq).2 hx
  · rintro ⟨⟨z, s⟩, hq, rfl⟩
    have h5 := hs _ (hKδ hq).1
    rw [hx, sign_zero] at h5
    obtain rfl : s = 0 := sign_eq_zero_iff.1 h5.symm
    exact hKx z hq.1 rfl
  · rw [h4 t _ hz]
    have h5 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le)
    simp only [σ, h5, mul_one]

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M]

/-- **The foot of a handle walks around a loop.** A line of a plane in a surface is pushed over a
disc of the plane, and then the disc is brought back to its place in the complement of the new line
and of a closed set. -/
theorem exists_footWalk (o : Manifold.Orientation (𝓡 3) M) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) {U : Set ℂ} (hc : IsLevelPlane k U c)
    (hU : closedBall 0 4 ⊆ U) {R : ℝ} (hR : R < 2) {L N : Set M} (hL : IsClosed L) (hN : IsClosed N)
    (hLc : ∀ z : ℂ, slideProfile z.im ≤ z.re → z.re ≤ 2 → |z.im| ≤ 3 → c z ∉ L)
    (hNc : ∀ z ∈ U, c z ∈ N ↔ z.re = slideProfile z.im)
    (hcomp : ∀ᶠ x : ℝ in 𝓝[<] (-2), c x ∈ connectedComponentIn ({p | k p = 0} \ (L ∪ N)) (c 0)) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ (∀ t p, SignType.sign (k (Φ t p)) = SignType.sign (k p)) ∧
      (∀ᶠ p in 𝓝ˢ L, ∀ t, Φ t p = p) ∧ (∀ᶠ p in 𝓝ˢ (c '' closedBall 0 R), Φ 1 p = p) ∧
      (∀ p ∈ N, k p = 0 → p ∉ c '' U → Φ 1 p = p) ∧
      ∀ y : ℝ, (⟨2, y⟩ : ℂ) ∈ U → Φ 1 (c ⟨2, y⟩) = c ⟨slideProfile y, y⟩ := by
  obtain ⟨e, he, he', heU, hes⟩ := exists_thickened_plane hk hreg hc
  -- the push in the plane
  let V : Set ℂ := U ∩ c ⁻¹' Lᶜ
  have hV : IsOpen V :=
    hc.contMDiffOn.continuousOn.isOpen_inter_preimage hc.isOpen hL.isOpen_compl
  have hVs (z : ℂ) (h1 : slideProfile z.im ≤ z.re) (h2 : z.re ≤ 2) (h3 : |z.im| ≤ 3) : z ∈ V := by
    refine ⟨hU (mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by norm_num)).2), hLc z h1 h2 h3⟩
    have h4 := (slideProfile_mem z.im).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [abs_le.1 h3]
  obtain ⟨A, K, hK, hKV, hA, hAK, hA0, hAA, hAf, hAr⟩ := exists_linePush hV hVs
  have hAi (t : ℝ) : Injective fun z => A (t, z) := fun z w h => by
    have h1 := congrArg (fun z => A (-t, z)) h
    simpa only [hAA, neg_add_cancel, hA0] using h1
  have hAV (t : ℝ) {z : ℂ} (hz : z ∈ V) : A (t, z) ∈ V := by
    by_cases h : A (t, z) ∈ K
    · exact hKV h
    · have h1 := hAK (-t) _ h
      rw [hAA, neg_add_cancel, hA0] at h1
      exact h1 ▸ hz
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨL, hΨK, hΨA⟩ := exists_surfacePush he he' (fun q hq => (hes q hq).2) hA
    hK hAK hA0 hAA hL fun z hz => ⟨(heU z (hKV hz).1).1, by
      rw [(heU z (hKV hz).1).2]
      exact (hKV hz).2⟩
  have hΨc {z : ℂ} (hz : z ∈ V) : Ψ 1 (c z) = c (A (1, z)) := by
    rw [← (heU z hz.1).2, hΨA 1 z (heU z hz.1).1, (heU _ (hAV 1 hz).1).2]
  have hLN : IsClosed (L ∪ N) := hL.union hN
  have hAN {z : ℂ} (hz : z ∈ V) (hz2 : z.re < 2) : c (A (1, z)) ∉ L ∪ N := by
    rintro (h | h)
    · exact (hAV 1 hz).2 h
    · have h1 := (hNc _ (hAV 1 hz).1).1 h
      have h2 := re_lt_re hA.continuous hA0 hAi hAr (z := z) (w := ⟨2, z.im⟩) rfl hz2
      rw [hAr] at h1
      rw [hAf] at h2
      exact h2.ne h1
  -- a chart around the disc
  let r : ℝ := max R 1
  have hr0 : 0 < r := lt_max_of_lt_right one_pos
  have hD {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
      z ∈ V ∧ slideProfile z.im < z.re ∧ z.re < 2 := by
    have h1 : ‖z‖ < 2 := (mem_closedBall_zero_iff.1 hz).trans_lt (max_lt hR one_lt_two)
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt h1)
    have h3 := (Complex.abs_im_le_norm z).trans h1.le
    have h4 := slideProfile_of_le h3
    exact ⟨hVs z (by linarith) h2.2.le (by linarith), by linarith, h2.2⟩
  have hO : IsClosed (L ∪ N ∪ Ψ 1 ⁻¹' (L ∪ N)) := hLN.union (hLN.preimage (Ψ 1).continuous)
  obtain ⟨δ, hδ, hδO⟩ := exists_cylinder_subset (isCompact_closedBall (0 : ℂ) r)
    (e.isOpen_inter_preimage hO.isOpen_compl) fun z hz => ⟨(heU z (hD hz).1.1).1, by
      rw [mem_preimage, (heU z (hD hz).1.1).2]
      rintro ((h | h) | h)
      · exact (hD hz).1.2 h
      · exact (hD hz).2.1.ne' ((hNc z (hD hz).1.1).1 h)
      · rw [mem_preimage, hΨc (hD hz).1] at h
        exact hAN (hD hz).1 (hD hz).2.2 h⟩
  rw [cthickening_closedBall hδ.le hr0.le, add_comm] at hδO
  obtain ⟨χ, hχ, hχ0, hχr, hχd⟩ := exists_isSurfaceChart_disc o he he' (fun q hq => (hes q hq).2)
    hr0.le hδ (hδO.trans inter_subset_left)
  have hχO (v) : χ v ∉ L ∪ N ∧ Ψ 1 (χ v) ∉ L ∪ N := by
    obtain ⟨q, hq, hqv⟩ := hχr (mem_range_self v)
    exact not_or.1 (hqv ▸ (hδO hq).2)
  have hχ' := isSurfaceChart_isotopy hχ hΨ hΨ0 (hΨs 1)
  -- the disc can be brought back
  have hc0 : χ 0 = c 0 := hχ0.trans (heU 0 (hD (mem_closedBall_self hr0.le)).1.1).2
  have hback : χ 0 ∈ connectedComponentIn ({p | k p = 0} \ (L ∪ N)) (Ψ 1 (χ 0)) := by
    have h0 : slideProfile 0 = -2 := slideProfile_of_le (by simp)
    have hxV {x : ℝ} (h : x ∈ Ico (0 : ℝ) 2) : (x : ℂ) ∈ V :=
      hVs x (by simp only [Complex.ofReal_im, Complex.ofReal_re, h0]; linarith [h.1]) h.2.le
        (by simp)
    have hT : IsPreconnected ((fun x : ℝ => c (A (1, x))) '' Ico 0 2) :=
      isPreconnected_Ico.image _ (hc.contMDiffOn.continuousOn.comp
        (hA.continuous.comp (by fun_prop)).continuousOn fun x h => (hAV 1 (hxV h)).1)
    have hTs : (fun x : ℝ => c (A (1, x))) '' Ico 0 2 ⊆ {p | k p = 0} \ (L ∪ N) := by
      rintro _ ⟨x, h, rfl⟩
      exact ⟨hc.apply_eq_zero _ (hAV 1 (hxV h)).1, hAN (hxV h) h.2⟩
    have h2 : (A (1, (2 : ℝ))).re = -2 := by
      rw [← h0]
      exact congrArg Complex.re (hAf 0)
    have hlim : Tendsto (fun x : ℝ => (A (1, x)).re) (𝓝[<] 2) (𝓝[<] (-2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun x : ℝ => (A (1, x)).re :=
          Complex.continuous_re.comp (hA.continuous.comp (by fun_prop))
        exact h2 ▸ (h3.tendsto 2).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact h2 ▸ re_lt_re hA.continuous hA0 hAi hAr (z := x) (w := (2 : ℝ)) (by simp) hx
    obtain ⟨x, hx1, hx2⟩ := ((hlim.eventually hcomp).and (Ico_mem_nhdsLT two_pos)).exists
    rw [show ((A (1, x)).re : ℂ) = A (1, x) from Complex.ext rfl (by rw [hAr]; simp)] at hx1
    have h3 := hT.subset_connectedComponentIn (mem_image_of_mem _ hx2) hTs
      (mem_image_of_mem _ (left_mem_Ico.2 two_pos))
    have h4 : Ψ 1 (χ 0) = c (A (1, (0 : ℝ))) := by
      rw [hc0, Complex.ofReal_zero, hΨc (hD (mem_closedBall_self hr0.le)).1]
    rw [h4, ← connectedComponentIn_eq h3, ← connectedComponentIn_eq hx1, hc0]
    exact mem_connectedComponentIn ⟨hc.apply_eq_zero _ (hD (mem_closedBall_self hr0.le)).1.1,
      hc0 ▸ (hχO 0).1⟩
  obtain ⟨B, hB, hB0, hBs, hBL, hBχ⟩ := exists_isotopy_surfaceBalls hk hreg hχ' hχ hLN
    (disjoint_left.2 (forall_mem_range.2 fun v => (hχO v).2))
    (disjoint_left.2 (forall_mem_range.2 fun v => (hχO v).1)) hback
  refine ⟨fun t => (Ψ t).trans (B t), hB.comp (contMDiff_fst.prodMk hΨ), fun x => ?_,
    fun t x => (hBs t _).trans (hΨs t x), ?_, ?_, fun x hx hkx hxU => ?_, fun y hy => ?_⟩
  · exact (congrArg (B 0) (hΨ0 x)).trans (hB0 x)
  · filter_upwards [hΨL, hBL.filter_mono (nhdsSet_mono subset_union_left)] with x h1 h2 t
    exact (congrArg (B t) (h1 t)).trans (h2 t)
  · have h1 : IsOpen (χ '' ball 0 1) :=
      (hχ.2.2.1.isLocalDiffeomorph hχ.1).isLocalHomeomorph.isOpenMap _ isOpen_ball
    refine mem_of_superset (h1.mem_nhdsSet.2 (image_subset_iff.2 fun z hz => ?_)) ?_
    · have h2 := closedBall_subset_closedBall (le_max_left R 1) hz
      rw [mem_preimage, ← (heU z (hD h2).1.1).2]
      exact hχd z h2
    · rintro _ ⟨v, hv, rfl⟩
      exact hBχ.self_of_nhdsSet v (ball_subset_closedBall hv)
  · have h1 : Ψ 1 x = x := hΨK 1 x hkx fun z hz h =>
      hxU ⟨z, (hKV hz).1, (heU z (hKV hz).1).2.symm.trans h⟩
    exact (congrArg (B 1) h1).trans (hBL.self_of_nhdsSet x (Or.inr hx) 1)
  · have h1 : (⟨slideProfile y, y⟩ : ℂ) ∈ U := by
      rcases le_total |y| 3 with h | h
      · exact (hVs _ le_rfl (slideProfile_mem y).2 h).1
      · rwa [slideProfile_of_ge h]
    have h2 : Ψ 1 (c ⟨2, y⟩) = c ⟨slideProfile y, y⟩ := by
      rw [← (heU _ hy).2, hΨA 1 _ (heU _ hy).1, hAf, (heU _ h1).2]
    exact (congrArg (B 1) h2).trans (hBL.self_of_nhdsSet _ (Or.inr ((hNc _ h1).2 rfl)) 1)

end FurtherProofs.KuperbergFramed
