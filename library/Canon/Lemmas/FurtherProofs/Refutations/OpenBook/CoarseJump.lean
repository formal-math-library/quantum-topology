/-
The coarse picture of a surgery triangle is admissible with the diagram of its first pair.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Coarse
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.SplitLift

/-!
# Coarse domains when the first pair has a relation through the meridian

Let the lower circles and the meridian system of a triangle frame have a relation in homology in
which the meridian takes part.  A periodic domain of the lower circles and the coarse picture has
one jump on each lower circle; the combination of these jumps meets the cores in total zero, as
translates of them miss the coarse picture, and the meridian as often as the domain jumps across
the longitude.  By the relation this jump is zero: the domain is one of the lower circles and the
meridian system.  So the coarse picture is admissible when the first pair is.

## Main results

* `FurtherProofs.OpenBook.longitudeJump_eq_zero`: no jump across the longitude.
* `FurtherProofs.OpenBook.coarse_eq_zero`: admissibility of the coarse picture.
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
  FloerAnalysis.Surgery FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type*} [TopologicalSpace S]

/-- **Parallel loops.**  Next to a loop that is the axis of continuous coordinates there is one at
any height, and the two have the same degrees. -/
theorem exists_parallel_loop {G : ℝ × ℝ → S} {y : ℝ}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, ContinuousAt G (θ, s * y))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun θ => G (θ, s * y)) (2 * π)) {γ : C(Circle, S)}
    (hγ : ∀ θ, γ (Circle.exp θ) = G (θ, 0)) :
    ∃ c : C(Circle, S), (∀ θ, c (Circle.exp θ) = G (θ, y)) ∧
      ∀ u : C(S, Circle), Circle.degree (u.comp γ) = Circle.degree (u.comp c) := by
  set H : I × Circle → S := fun p => Manifold.circleDescent (fun θ => G (θ, p.1 * y)) p.2 with hH
  have hexp : ∀ (s : I) θ, H (s, Circle.exp θ) = G (θ, s * y) := fun s θ =>
    Manifold.circleDescent_exp (hper s s.2) θ
  have hc : Continuous H := by
    refine ((IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩).isQuotientMap.continuous_iff).2 ?_
    refine (continuous_iff_continuousAt.2 fun p => ?_ :
      Continuous fun p : I × ℝ => G (p.2, p.1 * y)).congr fun p => (hexp p.1 p.2).symm
    exact ContinuousAt.comp (g := G) (f := fun p : I × ℝ => (p.2, (p.1 : ℝ) * y))
      (hG p.1 p.1.2 p.2) (by fun_prop)
  refine ⟨⟨fun z => H (1, z), by fun_prop⟩, fun θ => by simp [hexp], fun u =>
    Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => u (H p)
      map_zero_left := fun z => ?_
      map_one_left := fun z => rfl }⟩⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  simp [hexp, hγ]

/-- A curve of a family of cuts that crosses a closed set in charts is dense off the set. -/
theorem subset_closure_sdiff {ι : Type*} [Finite ι] {F : CutFamily S ι} {K : Set S}
    (hX : ∀ p ∈ F.union ∩ K, ∃ c, IsCrossingChart univ F.union K p c) (i : ι) :
    F.curve i ⊆ closure (F.curve i \ K) := by
  have := Fintype.ofFinite ι
  intro p hp
  by_cases hpK : p ∈ K
  swap
  · exact subset_closure ⟨hp, hpK⟩
  obtain ⟨c, hc⟩ := hX p ⟨F.mem_union.2 ⟨i, hp⟩, hpK⟩
  obtain ⟨e, het, he0, heAB, -⟩ := exists_chart_of_isCrossingChart_univ hc
  have hlim : Tendsto (fun r : ℝ => e.symm r) (𝓝[>] 0) (𝓝 p) := by
    have := e.continuousAt_symm (x := 0) (by simp [het])
    rw [ContinuousAt, he0] at this
    exact (this.comp (Complex.continuous_ofReal.tendsto' 0 0 (by simp))).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hlim.eventually_mem (F.others_compl_mem_nhds hp),
    Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr hr1
  obtain ⟨hA, hB⟩ := heAB r (by simpa [abs_of_pos hr1.1] using hr1.2)
  refine ⟨?_, fun h => hr1.1.ne' (by simpa using hB.1 h)⟩
  obtain ⟨j, hj⟩ := F.mem_union.1 (hA.2 (by simp))
  rcases eq_or_ne j i with rfl | hne
  · exact hj
  · exact absurd (mem_iUnion₂.2 ⟨j, hne, hj⟩) hr

variable [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {t : ℕ} {F : TriangleFrame S t}
  {φ : S → ℤ}

omit [RiemannSurface S] [CompactSpace S] in
/-- A translate of the core of a tunnel misses the coarse picture. -/
theorem band_notMem_coarse {i : Fin t} {p : ℝ × ℝ} (hp : |p.2| < 1) (h0 : p.2 ≠ 0) :
    F.band i p ∉ circleSet F.coarseSystem := by
  rw [F.circleSet_coarseSystem, F.circleSet_meridianSystem, F.circleSet_coreLongitude]
  have hband : F.band i p ∉ ⋃ j, range fun s => F.band j (s, 0) := fun h => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    obtain rfl := F.band_disjoint j i (s, 0) p (by simp) hp hs
    exact h0 ((F.isBand j).injective (s, 0) p (by simp) hp hs).1.symm
  rintro ((h | ⟨v, hv⟩) | h | ⟨u, hu⟩)
  exacts [hband h, F.band_ne_torus i p hp _ (F.meridian_mem_cross v) hv.symm, hband h,
    F.band_ne_torus i p hp _ (F.longitude_mem_cross u) hu.symm]

variable {x y : Fin (t + 1) → ℤ} {hl : ∀ k, Continuous (F.lower k)}
  {hm : ∀ k, Continuous (F.meridianSystem k)}

/-- **No jump across the longitude** for a domain of the lower circles and the coarse picture, when
a relation of the lower circles and the meridian system has the meridian in it. -/
theorem longitudeJump_eq_zero
    (hxy : ∀ u : C(S, Circle), ∑ k, x k * Circle.degree (u.comp ⟨F.lower k, hl k⟩) +
      ∑ k, y k * Circle.degree (u.comp ⟨F.meridianSystem k, hm k⟩) = 0)
    (hy : y (Fin.last t) ≠ 0) (hc : IsClosed (circleSet F.coarseSystem))
    (hX : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      ∃ c, IsCrossingChart univ (circleSet F.lower) (circleSet F.coarseSystem) p c)
    (hs : IsSplit (circleSet F.lower) (circleSet F.coarseSystem) φ) {N : ℤ}
    (hN : ∀ u ∈ Ioo (0 : ℝ) 1, F.torus (u, 0) ∉ circleSet F.lower →
      ∃ m, HasSides F φ u (m + N) m) : N = 0 := by
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles F.lower_isSmoothEmbedding F.lower_disjoint
  have hGu : G.union = circleSet F.lower := iUnion_congr hG
  rw [← hGu] at hX hs hN
  obtain ⟨n, E, hE, hφE⟩ := exists_lift_off hc hs (subset_closure_sdiff hX)
  obtain ⟨u, hu⟩ := exists_circleMap G n
  have hr := F.radius_pos
  have hr' := F.radius_lt
  -- the cores
  have hcore : ∀ i : Fin t,
      Circle.degree (u.comp ⟨F.meridianSystem i.castSucc, hm i.castSucc⟩) = 0 := fun i => by
    have hb := F.isBand i
    have h0 : F.band i (0, 0) ∉ G.union := hGu ▸ F.lower_avoids_phases i 0 (Or.inl Real.sin_zero)
    have hcont : Continuous fun y : ℝ => F.band i (0, y) :=
      hb.contMDiff.continuous.comp (by fun_prop)
    obtain ⟨y₀, hy₀, h1, h2⟩ := ((hcont.continuousAt.eventually_mem
      (G.isClosed_union.isOpen_compl.mem_nhds h0)).filter_mono nhdsWithin_le_nhds |>.and
        (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    have habs : |y₀| < 1 := by rwa [abs_of_pos h1]
    obtain ⟨c, hcG, hcu⟩ := exists_parallel_loop (G := F.band i) (y := y₀)
      (γ := ⟨F.meridianSystem i.castSucc, hm i.castSucc⟩)
      (fun s _ θ => hb.contMDiff.continuous.continuousAt)
      (fun s _ => hb.periodic_graph (h := fun _ => s * y₀) fun _ => rfl) fun θ => by
        simp only [TriangleFrame.meridianSystem, Fin.snoc_castSucc, ContinuousMap.coe_mk]
        exact Manifold.circleDescent_exp (hb.periodic_graph (h := 0) fun _ => rfl) θ
    have hK : ∀ θ, c (Circle.exp θ) ∉ circleSet F.coarseSystem := fun θ =>
      hcG θ ▸ band_notMem_coarse habs h1.ne'
    have hc1 : c 1 ∉ G.union := by rw [← Circle.exp_zero, hcG]; exact hy₀
    have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), φ (c (Circle.exp θ)) = φ (c 1) := by
      have h : ∀ᶠ z in 𝓝 (c (Circle.exp 0)), φ z = φ (c 1) := by
        rw [Circle.exp_zero]
        exact (hs.continuousOn.continuousAt ((G.isClosed_union.union hc).isOpen_compl.mem_nhds
          fun h => h.elim hc1 (by simpa using hK 0))).preimage_mem_nhds
            ((isOpen_discrete {φ (c 1)}).mem_nhds rfl)
      exact (c.continuous.comp Circle.exp.continuous).continuousAt.eventually h
    rw [hcu, degree_eq_sub hc hE hφE hu (fun θ _ => hK θ) hc1
      (hev.filter_mono nhdsWithin_le_nhds) (hev.filter_mono nhdsWithin_le_nhds), sub_self]
  -- the meridian
  have hmer : Circle.degree (u.comp ⟨F.meridianSystem (Fin.last t), hm (Fin.last t)⟩) = -N := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, (s * (F.radius / 2), v) ∈ cross F.radius :=
      fun s hs v => mem_cross.2 (Or.inl ⟨0, by
        simp only [Int.cast_zero, sub_zero]
        rw [abs_of_nonneg (by have := hs.1; positivity)]
        nlinarith [hs.2]⟩)
    obtain ⟨c, hcG, hcu⟩ := exists_parallel_loop (G := F.meridianChart) (y := F.radius / 2)
      (γ := ⟨F.meridianSystem (Fin.last t), hm (Fin.last t)⟩)
      (fun s hs θ => ContinuousAt.comp (g := F.torus)
        (f := fun p : ℝ × ℝ => (p.2, p.1 / (2 * π)))
        (F.torus_isLocalDiffeomorphAt _ (hmem s hs _)).contMDiffAt.continuousAt (by fun_prop))
      (fun s _ θ => F.torus_eq_of_sub ⟨0, by simp⟩ ⟨1, by simp [add_div, Real.two_pi_pos.ne']⟩)
      fun θ => by
        simp only [TriangleFrame.meridianSystem, Fin.snoc_last, ContinuousMap.coe_mk]
        exact Manifold.circleDescent_exp F.periodic_meridianChart θ
    have hhalf : F.radius / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hnotint : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, v ≠ m := by
      rintro v ⟨h1, h2⟩ m rfl
      have h1' : 0 < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    have hoff : F.torus (F.radius / 2, 0) ∉ G.union := hGu ▸ F.lower_avoids _
      (by rw [abs_of_pos hhalf.1]; linarith) (by simp [hr.le])
    obtain ⟨m, hside⟩ := hN _ hhalf hoff
    have hline : Tendsto (fun θ : ℝ => (F.radius / 2, θ / (2 * π))) (𝓝 0) (𝓝 (F.radius / 2, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hev := hline.eventually hside
    have hpi := Real.two_pi_pos
    have hK : ∀ θ ∈ Ioo 0 (2 * π), c (Circle.exp θ) ∉ circleSet F.coarseSystem := fun θ hθ => by
      rw [hcG]
      exact F.torus_notMem_coarse (by simpa using hmem 1 (by simp) (θ / (2 * π)))
        (hnotint _ hhalf) (hnotint _ ⟨div_pos hθ.1 hpi, (div_lt_one hpi).2 hθ.2⟩)
    have hc1 : c 1 ∉ G.union := by
      rw [← Circle.exp_zero, hcG]
      simpa [TriangleFrame.meridianChart] using hoff
    rw [hcu, degree_eq_sub (p := m + N) (m := m) hc hE hφE hu hK hc1]
    · ring
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ h hθ
      rw [hcG]
      exact h.1 (div_pos hθ hpi)
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ h hθ
      rw [hcG]
      exact h.2 (div_neg_of_neg_of_pos hθ hpi)
  have key := hxy u
  rw [Finset.sum_eq_zero fun k _ => by
    rw [degree_eq_zero_of_range_subset hu (i := k) (hG k).ge, mul_zero], zero_add,
    Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => by rw [hcore, mul_zero], zero_add, hmer]
    at key
  simpa [hy] using key

/-- **The coarse picture is admissible** when the first pair is and has a relation with the meridian
in it. -/
theorem coarse_eq_zero
    (hxy : ∀ u : C(S, Circle), ∑ k, x k * Circle.degree (u.comp ⟨F.lower k, hl k⟩) +
      ∑ k, y k * Circle.degree (u.comp ⟨F.meridianSystem k, hm k⟩) = 0)
    (hy : y (Fin.last t) ≠ 0)
    (hadm : IsAdmissibleDiagram univ F.lower F.meridianSystem {F.base})
    (hφ : IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ)
    (hpos : ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) :
    ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hac : IsClosed (circleSet F.lower) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hl k)).isClosed
  have hmc : IsClosed (circleSet F.meridianSystem) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hm k)).isClosed
  have hlc : IsClosed (range fun u : ℝ => F.torus (u, 0)) := by
    rw [← F.range_longitude]
    exact (isCompact_range F.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  have hcoarse : circleSet F.coarseSystem =
      circleSet F.meridianSystem ∪ range fun u : ℝ => F.torus (u, 0) := by
    rw [TriangleFrame.coarseSystem, circleSet_snoc, F.range_longitude]
    rfl
  have hbc : IsClosed (circleSet F.coarseSystem) := hcoarse ▸ hmc.union hlc
  obtain ⟨Q, K, circ, lo, hi, ch, q, -, hfar⟩ :=
    F.exists_coarseFarData finite_empty (empty_subset _)
  have hchart : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      ∃ c, IsCrossingChart univ (circleSet F.lower) (circleSet F.coarseSystem) p c :=
    fun p hp => ⟨_, hfar.chart p hp⟩
  have hs := isSplit_of_isPeriodicDomain hac hbc hchart hφ
  obtain ⟨N, hN⟩ := exists_longitudeJump hac hchart hs
  obtain rfl := longitudeJump_eq_zero hxy hy hbc hchart hs hN
  obtain ⟨φ', hsplit, heq⟩ := exists_meridianDomain hac hmc hlc hs
    fun u hu hA => by simpa using hN u hu hA
  have hφ' := hadm φ' (isPeriodicDomain_of_isSplit hsplit fun y hy => by
    rw [mem_singleton_iff.1 hy, heq _ F.base_notMem_coarse]
    exact hφ.2.1 _ rfl) fun v hv => ?_
  · intro v hv
    rw [← heq v fun h => hv.2 (Or.inr h)]
    exact hφ' v ⟨mem_univ _, fun h => hv.2 (h.imp id fun h => hcoarse ▸ Or.inl h)⟩
  · -- next to every point there are points off the longitude
    obtain ⟨L, hL⟩ := exists_cutFamily_of_circles (d := 1)
      (c := fun _ => graphCircle F.longitudeChart 0) (fun _ => F.isSmoothEmbedding_longitude)
      fun i j h => absurd (Subsingleton.elim i j) h
    have hLu : L.union = range fun u : ℝ => F.torus (u, 0) := by
      rw [CutFamily.union, iUnion_congr hL, iUnion_const, F.range_longitude]
    obtain ⟨w, hw, hwoff⟩ := mem_closure_iff_nhds.1
      (compl_subset_closure (F := L) (hac.union hmc) hv.2) _
      ((hsplit.continuousOn.continuousAt ((hac.union hmc).isOpen_compl.mem_nhds
        hv.2)).preimage_mem_nhds ((isOpen_discrete {φ' v}).mem_nhds rfl))
    rw [hLu] at hwoff
    have hwc : w ∉ circleSet F.coarseSystem := by
      rw [hcoarse]
      exact fun h => hwoff (h.elim (fun h => Or.inr (Or.inr h)) Or.inl)
    rw [← mem_singleton_iff.1 hw, heq w hwc]
    exact hpos w ⟨mem_univ _, fun h => h.elim (fun h => hwoff (Or.inr (Or.inl h))) hwc⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
