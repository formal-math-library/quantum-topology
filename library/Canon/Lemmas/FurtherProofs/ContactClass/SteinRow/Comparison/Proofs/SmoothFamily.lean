/-
Smooth circles on the surface of a book that bound discs of the tunnels.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledFamily

/-!
# Smooth circles that bound discs of the tunnels

The circles that cross the lower ones over the tunnels are moved into general position.  They stay
where they are on the parallels to the upper halves of the belts and near the common points there.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDoubledFamily.exists_chart`: at the common points the
  circles and the lower ones are the axes of charts.
* `FurtherProofs.ContactClass.BookFrame.IsDoubledFamily.exists_smooth_fixing`: the smooth circles,
  by an isotopy that fixes a given closed set.
* `FurtherProofs.ContactClass.BookFrame.IsDoubledFamily.exists_smooth`: the smooth circles.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ}

/-- The parallel of the height `z` to the upper half of the belt of a tunnel. -/
def halfBelt (B : BookFrame S) (j : Fin B.number) (z : ℝ) : Set B.Surface :=
  B.inclusion ⁻¹' ((fun s => B.tunnel j (sidePoint z (Circle.exp s))) '' Icc (-(π / 2)) (π / 2))

/-- It is closed. -/
theorem isClosed_halfBelt (B : BookFrame S) (j : Fin B.number) (z : ℝ) :
    IsClosed (B.halfBelt j z) := by
  have := X.t2Space
  have h1 : Continuous (B.tunnel j) := (B.isPageTunnels.isTunnelCharts.1 j).1.contMDiff.continuous
  have h2 := continuous_sidePoint.comp ((continuous_const (y := z)).prodMk Circle.exp.continuous)
  have h3 : Continuous fun s : ℝ => B.tunnel j (sidePoint z (Circle.exp s)) := h1.comp h2
  exact (isCompact_Icc.image h3).isClosed.preimage B.isEmbedding_inclusion.continuous

/-- The common points are over the open half of the page. -/
theorem IsDoubledFamily.notMem_last {a : Fin B.number → Circle → B.Surface} (hF : B.IsFrame F)
    (H : IsDoubledFamily F a T h x) (j : Fin B.number) :
    T j (1 / 2, 0) ∉ range (F.lower (Fin.last B.number)) := fun hm => by
  have h1 := H.height_mem j
  rw [hF.mem_last_iff, H.strip_middle, add_zero, B.angle_sidePoint_eq_neg_one_iff j
    (abs_le.2 ⟨le_trans (by norm_num) h1.1.le, h1.2.le.trans (by norm_num)⟩), Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re] at hm
  exact (Real.cos_pos_of_mem_Ioo (H.angle_mem j)).ne' hm

/-- The common points are not on the cores. -/
theorem IsDoubledFamily.notMem_core {a : Fin B.number → Circle → B.Surface} (hF : B.IsFrame F)
    (H : IsDoubledFamily F a T h x) (j : Fin B.number) (i : Fin (B.number + 1)) :
    T j (1 / 2, 0) ∉ range (F.core i) := fun hm => by
  have h1 := H.height_mem j
  have h2 : |h j| < 1 := abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1.1, by linarith [h1.2]⟩
  have h3 := H.strip_middle j 0
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
    obtain ⟨u, hu⟩ := hm
    obtain ⟨s, -, e⟩ := F.exists_core_eq (Fin.last B.number) u
    rw [← hu, e, ← hT.index_eq, hT.level_band _ (by simp), B.backTube_eq_rimPoint] at h3
    exact B.tunnel_notMem_torus j h2 _ _ h3.symm
  | cast i =>
    obtain ⟨u, hu⟩ := (hF.range_core i).subset (mem_image_of_mem _ hm)
    obtain ⟨-, h4, -⟩ := B.eq_of_tunnel_eq (by simp) (hu.trans h3)
    exact h1.1.ne h4

/-- The last lower circle is the radius of angle zero in the band of the meridian. -/
theorem IsFrame.band_mem_last_iff (hF : B.IsFrame F) {s t : ℝ} (ht : |t| < 1) :
    F.band F.μ (s, t) ∈ range (F.lower (Fin.last B.number)) ↔ Circle.exp s = 1 := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  rw [(F.isRadial F.μ).mem_iff _ _ ht, ← (F.isRadial F.μ).mem_iff _ (s, 0) (by simp),
    hF.mem_last_iff, hT.level_band _ (by simp), hT.angle_zero, B.backTube_eq_rimPoint,
    B.angle_rimPoint, neg_inj, Circle.coe_eq_one, Circle.exp_neg, inv_eq_one]

/-- **The charts at the common points**: the circles are the first axis, and the lower circles and
the cores that pass there the second. -/
theorem IsDoubledFamily.exists_chart {a : Fin B.number → Circle → B.Surface} (hF : B.IsFrame F)
    (ha : ∀ j, IsEmbedding (a j)) (H : IsDoubledFamily F a T h x) (j : Fin B.number) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.Surface ℂ ∞, T j (1 / 2, 0) ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (T j (1 / 2, 0)), y ∈ (⋃ i, range (a i)) ↔ (φ y).im = 0) ∧
      ∀ k, T j (1 / 2, 0) ∈ range (Fin.append F.lower F.core k) →
        ∀ᶠ y in 𝓝 (T j (1 / 2, 0)), y ∈ range (Fin.append F.lower F.core k) →
          (φ y).re = (φ (T j (1 / 2, 0))).re := by
  have := X.t2Space
  obtain ⟨φ, hs, h0, hV, hL⟩ := exists_axesChart_of_strip (H.isLocalDiffeomorphAt j)
    (H.strip_iff j) (H.strip_lower_iff j)
  refine ⟨φ, hs, ?_, fun k hk => ?_⟩
  · have h1 : ∀ i, i ≠ j → ∀ᶠ y in 𝓝 (T j (1 / 2, 0)), y ∉ range (a i) := fun i hij =>
      (isCompact_range (ha i).continuous).isClosed.isOpen_compl.mem_nhds
        (disjoint_right.1 (H.pairwise_disjoint hij) ((H.strip_iff j).self_of_nhds.2 rfl))
    filter_upwards [hV, eventually_all.2 fun i => eventually_imp_distrib_left.2 (h1 i)]
      with y hy hy'
    rw [← hy, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => by_contra fun hj => hy' i (fun e => hj (e ▸ hi)) hi, fun h => ⟨j, h⟩⟩
  · induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at hk ⊢
      induction i using Fin.lastCases with
      | last => exact absurd hk (H.notMem_last hF j)
      | cast i =>
        obtain ⟨rfl, -⟩ := (H.mem_lower_iff i j _ _ (Ioo_subset_Icc_self (H.angle_mem j))
          (by rw [H.strip_middle, add_zero])).1 hk
        filter_upwards [hL] with y hy hy'
        rw [h0, hy.1 hy', Complex.zero_re]
    | right i =>
      rw [Fin.append_right] at hk
      exact absurd hk (H.notMem_core hF j i)

/-- **Smooth circles** with the same properties in general position, by an isotopy that fixes a
closed set `E`, the longitude and the band of the meridian but for the gap.  The circles meet `E` in
finitely many points, near which they are the first axis of a chart and the lower circles and the
cores that pass there the second. -/
theorem IsDoubledFamily.exists_smooth_fixing {a : Fin B.number → Circle → B.Surface}
    (hF : B.IsFrame F) (ha : ∀ j, IsEmbedding (a j)) (H : IsDoubledFamily F a T h x)
    {E P : Set B.Surface} (hE : IsClosed E) (hP : P.Finite) (hEP : E ∩ (⋃ i, range (a i)) ⊆ P)
    (hφ : ∀ p ∈ P, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.Surface ℂ ∞, p ∈ φ.source ∧
      (∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (a i)) ↔ (φ y).im = 0) ∧
      ∀ k, p ∈ range (Fin.append F.lower F.core k) →
        ∀ᶠ y in 𝓝 p, y ∈ range (Fin.append F.lower F.core k) → (φ y).re = (φ p).re) :
    ∃ (e : unitInterval → B.Surface ≃ₜ B.Surface) (V : Fin B.number → Circle → B.Surface),
      Continuous (fun p : unitInterval × B.Surface => e p.1 p.2) ∧ (∀ q, e 0 q = q) ∧
      (∀ t, ∀ q ∈ E ∪ range F.long, e t q = q) ∧
      (∀ r s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), e r (F.band F.μ (s, t)) = F.band F.μ (s, t)) ∧
      (∀ j, ∀ᶠ q in 𝓝 (T j (1 / 2, 0)), ∀ t, e t q = q) ∧ (∀ j, range (V j) = e 1 '' range (a j)) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V j)) ∧ IsDoubledFamily F V T h x ∧
      (∀ i j s t, V i s = F.lower j t → (conj (velocity (V i) s) * velocity (F.lower j) t).im ≠ 0) ∧
      ∀ i j s t, V i s = F.core j t → (conj (velocity (V i) s) * velocity (F.core j) t).im ≠ 0 := by
  have := X.t2Space
  have : CompactSpace B.Surface := B.toLevel.symm.toHomeomorph.compactSpace
  -- the fixed set
  obtain ⟨R, hR⟩ : ∃ R, R = F.band F.μ '' (Ioo (-1) 1 ×ˢ Ioo (-(1 / 2)) (-(1 / 32))) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = F.band F.μ '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 32)) (7 / 8)) := ⟨_, rfl⟩
  have hBc := (F.isBand F.μ).contMDiff.continuous
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = range F.long ∪ A ∪ (range (F.lower (Fin.last B.number)) \ R) ∪
      ⋃ j, B.halfBelt j (h j) := ⟨_, rfl⟩
  have hQc : IsClosed Q := by
    rw [hQ]
    refine ((((isCompact_range F.isRadius.isSmoothEmbedding.contMDiff.continuous).isClosed.union
      ?_).union ?_).union (isClosed_iUnion_of_finite fun j => B.isClosed_halfBelt j _))
    · rw [hA]
      exact ((isCompact_Icc.prod isCompact_Icc).image hBc).isClosed
    · refine (isCompact_range (F.lower_isSmoothEmbedding _).contMDiff.continuous).isClosed.sdiff ?_
      rw [hR]
      exact (F.isBand F.μ).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq =>
        abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hq.2.1, hq.2.2.trans_le (by norm_num)⟩
  have hQP : Q ∩ (⋃ i, range (a i)) ⊆ range fun j => T j (1 / 2, 0) := by
    rintro p ⟨hpK, hpa⟩
    rw [hQ] at hpK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpa
    rcases hpK with ((hp | hp) | hp) | hp
    · exact absurd hp (disjoint_left.1 (H.disjoint_long i) hi)
    · rw [hA] at hp
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hp
      exact absurd hi (H.band_notMem i s t ht)
    · obtain ⟨t, ht, rfl⟩ := H.inter_last_subset i ⟨hi, hp.1⟩
      exact absurd (hR ▸ mem_image_of_mem _ ⟨by simp, ht⟩) hp.2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨s, hs, e⟩ := hj
      obtain ⟨rfl, rfl⟩ := (H.mem_iff i j p s hs e.symm).1 hi
      exact ⟨i, B.injective_inclusion (e ▸ by rw [H.strip_middle, add_zero])⟩
  have hac : ∀ i, IsClosed (range (a i)) := fun i => (isCompact_range (ha i).continuous).isClosed
  obtain ⟨e, V, hec, he0, heQE, heP, hV, hVe, hcr⟩ := exists_transverse_circles_near ha
    H.pairwise_disjoint (b := Fin.append F.lower F.core) (fun k => by
      induction k using Fin.addCases with
      | left i => exact Fin.append_left F.lower F.core i ▸ F.lower_isSmoothEmbedding i
      | right i => exact Fin.append_right F.lower F.core i ▸ F.isSmoothEmbedding_core i)
        (hQc.union hE) ((finite_range _).union hP)
        (union_inter_distrib_right Q E _ ▸ union_subset_union hQP hEP)
        fun p hp => hp.elim (fun ⟨j, hj⟩ => hj ▸ H.exists_chart hF ha j) (hφ p)
  have heQ : ∀ t, ∀ q ∈ Q, e t q = q := fun t q hq => heQE t q (Or.inl hq)
  have hVa : ∀ {q}, (∀ t, e t q = q) → ∀ i, q ∈ range (V i) ↔ q ∈ range (a i) := fun {q} hq i => by
    rw [hVe, ← (e 1).injective.mem_set_image (s := range (a i)) (a := q), hq]
  have heA : ∀ r s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8),
      e r (F.band F.μ (s, t)) = F.band F.μ (s, t) := fun r s t ht => by
    obtain ⟨s', hs', hss'⟩ := Periodic.exists_mem_Ico₀ (f := fun s => F.band F.μ (s, t))
      (fun s => (F.isBand F.μ).periodic s t) Real.two_pi_pos s
    rw [hss']
    exact heQ r _ (hQ ▸ Or.inl (Or.inl (Or.inr (hA ▸
      mem_image_of_mem _ ⟨Ico_subset_Icc_self hs', ht⟩))))
  refine ⟨e, V, hec, he0, fun t q hq => hq.elim (fun hq => heQE t q (Or.inr hq)) fun hq => heQ t q
    (hQ ▸ Or.inl (Or.inl (Or.inl hq))), heA, fun j => heP _ (Or.inl ⟨j, rfl⟩), hVe, hV,
    ⟨fun i j hij => ?_, fun j => ?_, fun j => ?_, fun j s t ht hm => ?_, fun j => ?_,
    H.height_mem, H.angle_mem, fun i j p s hs hp => ?_, H.mem_lower_iff, H.isLocalDiffeomorphAt,
    H.signedArea_pos, H.strip_middle, fun j => ?_, H.strip_lower_iff⟩, fun i j s t hst => ?_,
    fun i j s t hst => ?_⟩
  · simp only [hVe]
    exact (disjoint_image_iff (e 1).injective).2 (H.pairwise_disjoint hij)
  · have h0 : Continuous fun p : ℝ × B.Surface => (projIcc 0 1 zero_le_one p.1, p.2) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have h1 := Bridge.BoundsSingularDisc.of_homotopy B.isEmbedding_inclusion
      (fun q => (B.isCollar.mem_body_iff _ 0).2 le_rfl)
      (Φ := fun r q => e (projIcc 0 1 zero_le_one r) q) (hec.comp h0)
      (fun q => by rw [projIcc_left]; exact he0 q) (e _).isEmbedding (ha j) rfl (H.disc j)
    rwa [projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : unitInterval) = 1 from rfl, ← hVe]
      at h1
  · refine disjoint_left.2 fun q hq hl => disjoint_left.1 (H.disjoint_long j)
      ((hVa (fun t => heQ t q (hQ ▸ Or.inl (Or.inl (Or.inl hl)))) j).1 hq) hl
  · exact H.band_notMem j s t ht ((hVa (fun r => heA r s t ht) j).1 hm)
  · rintro q ⟨hq, hl⟩
    by_cases hqR : q ∈ R
    · rw [hR] at hqR
      obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hqR
      rw [hF.band_mem_last_iff (abs_lt.2
          ⟨lt_of_le_of_lt (by norm_num) ht.1, ht.2.trans_le (by norm_num)⟩)] at hl
      obtain rfl : s = 0 := by
        rw [← Circle.arg_exp (x := s)
            ((neg_le_neg (le_trans (by norm_num) Real.pi_gt_three.le)).trans_lt hs.1)
          (hs.2.le.trans (le_trans (by norm_num) Real.pi_gt_three.le)), hl, Circle.coe_one,
              Complex.arg_one]
      exact ⟨t, ht, rfl⟩
    · exact H.inter_last_subset j
        ⟨(hVa (fun r => heQ r q (hQ ▸ Or.inl (Or.inr ⟨hl, hqR⟩))) j).1 hq, hl⟩
  · rw [hVa (fun r => heQ r p (hQ ▸ Or.inr (mem_iUnion.2 ⟨j, s, hs, hp.symm⟩)))]
    exact H.mem_iff i j p s hs hp
  · have h1 : ContinuousAt (T j) (1 / 2, 0) := (H.isLocalDiffeomorphAt j).contMDiffAt.continuousAt
    filter_upwards [h1.eventually (heP _ (Or.inl ⟨j, rfl⟩)), H.strip_iff j] with p hp hp'
    rw [hVa hp, hp']
  · have h1 := hcr i (Fin.castAdd _ j) s t
    rw [Fin.append_left] at h1
    exact h1 hst
  · have h1 := hcr i (Fin.natAdd _ j) s t
    rw [Fin.append_right] at h1
    exact h1 hst

/-- **Smooth circles** with the same properties in general position. -/
theorem IsDoubledFamily.exists_smooth {a : Fin B.number → Circle → B.Surface} (hF : B.IsFrame F)
    (ha : ∀ j, IsEmbedding (a j)) (H : IsDoubledFamily F a T h x) :
    ∃ V : Fin B.number → Circle → B.Surface,
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V j)) ∧ IsDoubledFamily F V T h x ∧
      (∀ i j s t, V i s = F.lower j t → (conj (velocity (V i) s) * velocity (F.lower j) t).im ≠ 0) ∧
      ∀ i j s t, V i s = F.core j t → (conj (velocity (V i) s) * velocity (F.core j) t).im ≠ 0 := by
  obtain ⟨-, V, -, -, -, -, -, -, hV⟩ := H.exists_smooth_fixing hF ha isClosed_empty finite_empty
    (by simp) fun p hp => absurd hp (notMem_empty p)
  exact ⟨V, hV⟩

end FurtherProofs.ContactClass.BookFrame

end
