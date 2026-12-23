/-
Admissibility of the coarse picture of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Punctured
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFingers
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleThin
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleTransverse

/-!
# The coarse picture is admissible

The cores, the meridian and the longitude do not separate the surface.  So when the lower circles
have fingers from the basepoint inside a neighbourhood that misses this coarse picture, a periodic
domain of the lower circles and the coarse picture without negative multiplicity vanishes: away
from the crossing of meridian and longitude the coarse picture is a family of disjoint cuts.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.isPreconnected_coarse`: the coarse picture does not
  separate.
* `FloerAnalysis.Surgery.TriangleFrame.coarse_eq_zero`: admissibility.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (CutFamily exists_cutFamily_of_circles)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- A point of the cross off the coarse picture is off it on every segment to another such point
along which no coordinate becomes an integer. -/
theorem torus_notMem_coarse {x : ℝ × ℝ} (hx : x ∈ cross F.radius) (h₁ : ∀ m : ℤ, x.1 ≠ m)
    (h₂ : ∀ m : ℤ, x.2 ≠ m) : F.torus x ∉ circleSet F.coarseSystem := by
  rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude]
  rintro ((h | ⟨v, hv⟩) | h | ⟨u, hu⟩)
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact F.band_ne_torus i (s, 0) (by simp) x hx hs
  · obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ hx _ (F.meridian_mem_cross v) hv.symm
    exact h₁ m (by simpa using hm)
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact F.band_ne_torus i (s, 0) (by simp) x hx hs
  · obtain ⟨-, n, hn⟩ := F.torus_injective _ hx _ (F.longitude_mem_cross u) hu.symm
    exact h₂ n (by simpa using hn)

/-- A coordinate pushed out of the intervals of radius `δ` about the integers. -/
theorem exists_push {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) :
    ∃ b : ℝ, (∀ m : ℤ, δ ≤ |b - m|) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (∀ m : ℤ, a + τ * (b - a) ≠ m) ∧
        ∀ m : ℤ, |a - m| < δ → |a + τ * (b - a) - m| ≤ δ := by
  by_cases h : ∃ m : ℤ, |a - m| < δ
  · obtain ⟨m, hm⟩ := h
    have huniq : ∀ k : ℤ, |a - k| < δ → k = m := fun k hk => by
      have h1 : |((k - m : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [abs_lt] at hk hm ⊢
        constructor <;> linarith [hk.1, hk.2, hm.1, hm.2]
      have h2 : |k - m| < 1 := by exact_mod_cast h1
      rw [abs_lt] at h2
      omega
    obtain ⟨ε, hε, hεpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * (a - m) := by
      rcases lt_or_gt_of_ne (ha m) with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have habs : ε * (a - m) = |a - m| := by
      rw [← abs_of_pos hεpos, abs_mul]
      rcases hε with rfl | rfl <;> simp
    refine ⟨m + ε * δ, fun k => ?_, fun τ hτ => ?_⟩
    · rcases eq_or_ne k m with rfl | hk
      · rcases hε with rfl | rfl <;> simp [abs_of_pos hδ]
      · have h1 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk.symm)
        push_cast at h1
        have h2 := abs_sub_abs_le_abs_sub ((m : ℝ) - k) (-(ε * δ))
        have h3 : |-(ε * δ)| = δ := by rcases hε with rfl | rfl <;> simp [abs_of_pos hδ]
        rw [h3, sub_neg_eq_add, show (m : ℝ) - k + ε * δ = m + ε * δ - k by ring] at h2
        linarith
    set y := a + τ * (m + ε * δ - a) with hy
    have hy' : ε * (y - m) = (1 - τ) * |a - m| + τ * δ := by
      rw [← habs, hy]
      linear_combination (τ * δ) * hε2
    have hlo : 0 < ε * (y - m) := by
      rw [hy']
      rcases hτ.2.lt_or_eq with h | h
      · have := mul_pos (sub_pos.2 h) (habs ▸ hεpos)
        have := mul_nonneg hτ.1 hδ.le
        linarith
      · rw [h]
        linarith
    have hhi : ε * (y - m) ≤ δ := by
      rw [hy']
      nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) (sub_nonneg.2 hm.le)]
    have hym : |y - m| ≤ δ := by
      rw [← abs_of_pos hlo, abs_mul] at hhi
      rcases hε with rfl | rfl <;> simpa using hhi
    refine ⟨fun k hk => ?_, fun k hk => huniq k hk ▸ hym⟩
    rcases eq_or_ne k m with rfl | hkm
    · rw [hk, sub_self, mul_zero] at hlo
      exact lt_irrefl _ hlo
    · have h1 : (1 : ℝ) ≤ |((k - m : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkm)
      push_cast at h1
      rw [← hk] at h1
      linarith
  · push Not at h
    exact ⟨a, h, fun τ _ => ⟨fun m => by simpa using ha m,
      fun m hm => absurd hm (not_lt.2 (h m))⟩⟩

/-- **The coarse picture does not separate.** -/
theorem isPreconnected_coarse : IsPreconnected (circleSet F.coarseSystem)ᶜ := by
  set O : Set S := ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ
    with hO
  have hr := F.radius_pos
  have hr' := F.radius_lt
  have hsub : cross (F.radius / 2) ⊆ cross F.radius := fun x hx =>
    mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, h⟩ => ⟨m, by linarith⟩)
      fun ⟨m, h⟩ => ⟨m, by linarith⟩)
  have hOsub : O ⊆ (circleSet F.coarseSystem)ᶜ := by
    intro z hz hC
    rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude] at hC
    rcases hC with (h | ⟨v, hv⟩) | h | ⟨u, hu⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact hz (Or.inl (mem_iUnion.2 ⟨i, (s, 0), by simp, hs⟩))
    · exact hz (Or.inr ⟨_, mem_cross.2 (Or.inl ⟨0, by simp [hr]⟩), hv⟩)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact hz (Or.inl (mem_iUnion.2 ⟨i, (s, 0), by simp, hs⟩))
    · exact hz (Or.inr ⟨_, mem_cross.2 (Or.inr ⟨0, by simp [hr]⟩), hu⟩)
  refine isPreconnected_of_forall F.base fun z hz => ?_
  have hbase : F.base ∈ O := F.base_outside
  suffices ∃ P : Set S, IsPreconnected P ∧ z ∈ P ∧ P ⊆ (circleSet F.coarseSystem)ᶜ ∧
      (z ∈ O ∨ (P ∩ O).Nonempty) by
    obtain ⟨P, hP, hzP, hPsub, hmeet⟩ := this
    refine ⟨P ∪ O, union_subset hPsub hOsub, Or.inr hbase, Or.inl hzP, ?_⟩
    rcases hmeet with h | h
    · exact hP.union z hzP h F.outside_isPreconnected
    · exact hP.union' h F.outside_isPreconnected
  by_cases hzO : z ∈ O
  · exact ⟨{z}, isPreconnected_singleton, rfl, singleton_subset_iff.2 hz, Or.inl hzO⟩
  rcases not_not.1 hzO with h | ⟨x, hx, rfl⟩
  · -- radially out of the band
    obtain ⟨i, ⟨s, a⟩, ha, rfl⟩ := mem_iUnion.1 h
    simp only [mem_ofPred_eq] at ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      refine hz ?_
      rw [circleSet_coarseSystem, circleSet_meridianSystem]
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩))
    obtain ⟨b, hb, hIcc⟩ : ∃ b, |b| = 1 / 2 ∧ ∀ c ∈ uIcc a b, c ≠ 0 ∧ |c| ≤ 1 / 2 := by
      rcases lt_or_gt_of_ne ha0 with h | h
      · rw [abs_of_neg h] at ha
        refine ⟨-(1 / 2), by norm_num, fun c hc => ?_⟩
        rw [uIcc_of_ge (by linarith)] at hc
        exact ⟨by linarith [hc.2], abs_le.2 ⟨hc.1, by linarith [hc.2]⟩⟩
      · rw [abs_of_pos h] at ha
        refine ⟨1 / 2, by norm_num, fun c hc => ?_⟩
        rw [uIcc_of_le ha.le] at hc
        exact ⟨by linarith [hc.1], abs_le.2 ⟨by linarith [hc.1], hc.2⟩⟩
    refine ⟨(fun c => F.band i (s, c)) '' uIcc a b, isPreconnected_uIcc.image _
        ((F.isBand i).contMDiff.continuous.comp (by fun_prop)).continuousOn,
      ⟨a, left_mem_uIcc, rfl⟩, ?_, Or.inr ⟨F.band i (s, b), ⟨b, right_mem_uIcc, rfl⟩, ?_⟩⟩
    · rintro _ ⟨c, hc, rfl⟩ hC
      obtain ⟨hc0, hc1⟩ := hIcc c hc
      have hc1' : |c| < 1 := by linarith
      rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude] at hC
      rcases hC with (h | ⟨v, hv⟩) | h | ⟨u, hu⟩
      · obtain ⟨j, s', hs'⟩ := mem_iUnion.1 h
        obtain rfl := F.band_disjoint j i _ _ (by simp) hc1' hs'
        exact hc0 ((F.isBand j).injective _ _ (by simp) hc1' hs').1.symm
      · exact F.band_ne_torus i (s, c) hc1' _ (F.meridian_mem_cross v) hv.symm
      · obtain ⟨j, s', hs'⟩ := mem_iUnion.1 h
        obtain rfl := F.band_disjoint j i _ _ (by simp) hc1' hs'
        exact hc0 ((F.isBand j).injective _ _ (by simp) hc1' hs').1.symm
      · exact F.band_ne_torus i (s, c) hc1' _ (F.longitude_mem_cross u) hu.symm
    · have hb1 : |b| < 1 := by linarith
      rintro (h | ⟨y, hy, hy'⟩)
      · obtain ⟨j, q, hq, hq'⟩ := mem_iUnion.1 h
        have hq1 : |q.2| < 1 := by simp only [mem_ofPred_eq] at hq; linarith
        obtain rfl := F.band_disjoint j i q (s, b) hq1 hb1 hq'
        have h2 := ((F.isBand j).injective q (s, b) hq1 hb1 hq').1
        simp only [mem_ofPred_eq] at hq h2
        rw [h2] at hq
        linarith
      · exact F.band_ne_torus i (s, b) hb1 y (hsub hy) hy'.symm
  · -- out of the inner cross
    have hx1 : ∀ m : ℤ, x.1 ≠ m := fun m hm => hz (by
      rw [circleSet_coarseSystem, circleSet_meridianSystem]
      exact Or.inl (Or.inr ⟨x.2, F.torus_eq_of_sub ⟨-m, by simp [hm]⟩ ⟨0, by simp⟩⟩))
    have hx2 : ∀ m : ℤ, x.2 ≠ m := fun m hm => hz (by
      rw [circleSet_coarseSystem, circleSet_coreLongitude]
      exact Or.inr (Or.inr ⟨x.1, F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-m, by simp [hm]⟩⟩))
    obtain ⟨b₁, hb₁, hp₁⟩ := exists_push (half_pos hr) (by linarith) hx1
    obtain ⟨b₂, hb₂, hp₂⟩ := exists_push (half_pos hr) (by linarith) hx2
    set p : ℝ → ℝ × ℝ := fun τ => (x.1 + τ * (b₁ - x.1), x.2 + τ * (b₂ - x.2)) with hp
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, p τ ∈ cross F.radius := fun τ hτ =>
      mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, h⟩ => ⟨m, by linarith [(hp₁ τ hτ).2 m h]⟩)
        fun ⟨m, h⟩ => ⟨m, by linarith [(hp₂ τ hτ).2 m h]⟩)
    have hcont : ContinuousOn (fun τ => F.torus (p τ)) (Icc 0 1) := fun τ hτ =>
      ((F.torus_isLocalDiffeomorphAt _ (hmem τ hτ)).contMDiffAt.continuousAt.comp
        (by fun_prop : ContinuousAt p τ)).continuousWithinAt
    have hp1 : p 1 = (b₁, b₂) := by simp [hp]
    refine ⟨(fun τ => F.torus (p τ)) '' Icc 0 1, isPreconnected_Icc.image _ hcont,
      ⟨0, by simp, by simp [hp]⟩, ?_, Or.inr ⟨F.torus (p 1), ⟨1, by simp, rfl⟩, ?_⟩⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      exact F.torus_notMem_coarse (hmem τ hτ) (hp₁ τ hτ).1 (hp₂ τ hτ).1
    · have h1 : ((b₁, b₂) : ℝ × ℝ) ∈ cross F.radius := hp1 ▸ hmem 1 (by simp)
      rw [hp1]
      rintro (h | ⟨y, hy, hy'⟩)
      · obtain ⟨j, q, hq, hq'⟩ := mem_iUnion.1 h
        simp only [mem_ofPred_eq] at hq
        exact F.band_ne_torus j q (by linarith) _ h1 hq'
      · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective y (hsub hy) _ h1 hy'
        simp only at hm hn
        rcases mem_cross.1 hy with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine (hb₁ (k - m)).not_gt ?_
          push_cast
          rwa [show b₁ - (k - m) = y.1 - k by linarith]
        · refine (hb₂ (k - n)).not_gt ?_
          push_cast
          rwa [show b₂ - (k - n) = y.2 - k by linarith]

variable [RiemannSurface S] [CompactSpace S]

omit [RiemannSurface S] [CompactSpace S] in
/-- The basepoint is off the coarse picture. -/
theorem base_notMem_coarse : F.base ∉ circleSet F.coarseSystem := by
  intro h
  rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude] at h
  rcases h with (h | ⟨v, hv⟩) | h | ⟨u, hu⟩
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact F.base_outside (Or.inl (mem_iUnion.2 ⟨i, (s, 0), by simp, hs⟩))
  · exact F.base_outside (Or.inr ⟨_, mem_cross.2 (Or.inl ⟨0, by simp [F.radius_pos]⟩), hv⟩)
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact F.base_outside (Or.inl (mem_iUnion.2 ⟨i, (s, 0), by simp, hs⟩))
  · exact F.base_outside (Or.inr ⟨_, mem_cross.2 (Or.inr ⟨0, by simp [F.radius_pos]⟩), hu⟩)

/-- **The coarse picture is admissible** when the lower circles have fingers in a neighbourhood of
the basepoint that misses it. -/
theorem coarse_eq_zero [ConnectedSpace S] {U T : Set S} (hfing : HasFingers F.lower F.base U T)
    (hU : Disjoint U (circleSet F.coarseSystem)) {φ : S → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ)
    (hpos : ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) :
    ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0 := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨G, hG, hpath⟩ := hfing
  have hGu : G.union = circleSet F.lower := iUnion_congr hG
  obtain ⟨M, hM⟩ := exists_cutFamily_of_circles F.isSmoothEmbedding_meridianSystem
    F.disjoint_meridianSystem
  obtain ⟨L, hL⟩ := exists_cutFamily_of_circles (d := 1)
    (c := fun _ => graphCircle F.longitudeChart 0) (fun _ => F.isSmoothEmbedding_longitude)
    fun i j h => absurd (Subsingleton.elim i j) h
  let K : Fin (t + 1) ⊕ Fin 1 → Set S := Sum.elim M.curve L.curve
  let k : Fin (t + 1) ⊕ Fin 1 → S → ℝ := Sum.elim M.cut L.cut
  have hKu : ⋃ j, K j = circleSet F.coarseSystem := by
    simp only [K, iUnion_sum, Sum.elim_inl, Sum.elim_inr, hM, hL, iUnion_const, coarseSystem,
      circleSet_snoc]
  set o : S := F.torus (0, 0) with ho
  have ho_coarse : o ∈ circleSet F.coarseSystem := by
    rw [circleSet_coarseSystem, circleSet_meridianSystem]
    exact Or.inl (Or.inr ⟨0, rfl⟩)
  have hconn := F.isPreconnected_coarse
  have hbaseC := F.base_notMem_coarse
  have hKd : Pairwise fun i j => K i ∩ K j ⊆ {o} := by
    have hml : ∀ i, range (F.meridianSystem i) ∩ range (graphCircle F.longitudeChart 0) ⊆ {o} := by
      intro i z hz
      have hz1 : z ∈ circleSet F.meridianSystem := mem_iUnion.2 ⟨i, hz.1⟩
      rw [circleSet_meridianSystem] at hz1
      rw [range_longitude] at hz
      obtain ⟨u, hu⟩ := hz.2
      rcases hz1 with h | ⟨v, hv⟩
      · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
        exact absurd (hs.trans hu.symm)
          (F.band_ne_torus j _ (by simp) _ (F.longitude_mem_cross u))
      · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (F.meridian_mem_cross v) _
          (F.longitude_mem_cross u) (hv.trans hu.symm)
        simp only at hm hn
        refine mem_singleton_iff.2 (hu.symm.trans (F.torus_eq_of_sub ⟨-m, ?_⟩ ⟨0, by simp⟩))
        simp only [Int.cast_neg]
        linarith
    rintro (i | i) (j | j) hij
    · exact ((M.disjoint fun h => hij (by rw [h])).inter_eq).subset.trans (empty_subset _)
    · simpa [K, hM, hL] using hml i
    · simpa [K, hM, hL, inter_comm] using hml j
    · exact absurd (congrArg Sum.inr (Subsingleton.elim i j)) hij
  have hKc : ∀ j, IsConnected (K j \ {o}) := by
    have key : ∀ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
        IsConnected (range c \ {o}) := fun c hc => by
      have hcinj := hc.isEmbedding.injective
      by_cases ho' : o ∈ range c
      · obtain ⟨u, hu⟩ := ho'
        have he : range c \ {o} = c '' {u}ᶜ := by
          rw [← hu, ← image_singleton, compl_eq_univ_sdiff, image_sdiff hcinj, image_univ]
        rw [he]
        exact ⟨Set.Nonempty.image c (⟨u * Circle.exp Real.pi, fun h => by
          rw [mem_singleton_iff, mul_eq_left] at h
          obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
          have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by
            push_cast
            exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
          have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
          omega⟩ : ({u}ᶜ : Set Circle).Nonempty),
          (TorusCircles.isPreconnected_circle_compl u).image _
            hc.isEmbedding.continuous.continuousOn⟩
      · rw [sdiff_singleton_eq_self ho']
        exact isConnected_range hc.isEmbedding.continuous
    rintro (i | i)
    · simpa [K, hM] using key _ (F.isSmoothEmbedding_meridianSystem i)
    · simpa [K, hL] using key _ F.isSmoothEmbedding_longitude
  have hX : IsPreconnected ({o}ᶜ : Set S) := by
    refine hconn.subset_closure (compl_subset_compl.2 (singleton_subset_iff.2 ho_coarse)) ?_
    have h2 : Dense (circleSet F.coarseSystem)ᶜ := by
      rw [show (circleSet F.coarseSystem)ᶜ = M.unionᶜ ∩ L.unionᶜ by
        rw [← compl_union, ← hKu]
        simp [K, iUnion_sum, CutFamily.union]]
      exact M.dense_compl_union.inter_of_isOpen_left L.dense_compl_union
        M.isClosed_union.isOpen_compl
    rw [h2.closure_eq]
    exact subset_univ _
  obtain ⟨Q, Kc, circ, lo, hi, ch, q, -, hfar⟩ := F.exists_coarseFarData
    (finite_singleton F.base) (singleton_subset_iff.2
      ⟨mem_univ _, fun h => h.elim F.base_notMem hbaseC⟩)
  rw [← hGu, ← hKu] at hφ hpos ⊢
  refine eq_zero_of_crossing_punctured G (q := o) ?_ (K := K) (k := k) ?_ (hKu ▸ ho_coarse) hKd
    hKc hX (fun p hp => ⟨ch p, ?_⟩) ?_ (singleton_nonempty _) (fun i e he => ?_) (fun x hx => ?_)
    hφ hpos
  · rw [hGu]
    exact F.lower_avoids (0, 0) (by simp [F.radius_pos.le]) (by simp [F.radius_pos.le])
  · rintro (i | i)
    exacts [M.isCut i, L.isCut i]
  · rw [hGu, hKu] at hp ⊢
    exact hfar.chart p hp
  · rw [hGu, hKu, singleton_subset_iff]
    exact fun h => h.elim F.base_notMem hbaseC
  · obtain ⟨y, -, -, hy, γ, hγ, h1, h2⟩ := hpath i e he
    exact ⟨F.base, rfl, y, hy, γ, fun τ h => disjoint_left.1 hU (hγ τ) (hKu ▸ h), h1, h2⟩
  · rw [hKu] at hx ⊢
    exact ⟨F.base, rfl, ((hKu ▸ (isClosed_iUnion_of_finite fun j => by
      rcases j with i | i
      exacts [(M.isCut i).isClosed, (L.isCut i).isClosed]).isOpen_compl :
        IsOpen (circleSet F.coarseSystem)ᶜ).isConnected_iff_isPathConnected.1
          ⟨⟨_, hbaseC⟩, hconn⟩).joinedIn _ hbaseC x hx⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.TriangleFrame
