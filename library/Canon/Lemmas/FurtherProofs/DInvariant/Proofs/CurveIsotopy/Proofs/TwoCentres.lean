import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.OneCentre

/-!
# Discs with both new points

When the disc bounded in the capped surface by a curve contains both new points, the curve
separates the surface and the core of the band does not.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.Capping.isPreconnected_compl_core`
* `FurtherProofs.DInvariant.CurveIsotopy.Capping.not_isPreconnected_compl_range`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

/-- A closed set does not separate a connected space if near it its complement lies in a connected
part of the complement. -/
theorem isPreconnected_compl_of_nhd {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {C N D : Set X} (hC : IsClosed C) (hne : C.Nonempty) (hN : IsOpen N) (hCN : C ⊆ N)
    (hND : N \ C ⊆ D) (hD : IsPreconnected D) (hDC : D ⊆ Cᶜ) : IsPreconnected Cᶜ := by
  rw [isPreconnected_iff_subset_of_disjoint] at hD ⊢
  -- the part which contains the connected set is everything
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → Cᶜ ⊆ u ∪ v → Cᶜ ∩ (u ∩ v) = ∅ → D ⊆ u →
      Cᶜ ⊆ u := by
    intro u v hu hv hcov hd hDu x hx
    have huniv := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_univ (α := X))
      ((u ∩ Cᶜ) ∪ N) (v ∩ Cᶜ) ((hu.inter hC.isOpen_compl).union hN) (hv.inter hC.isOpen_compl)
      (fun y _ => by
        by_cases hy : y ∈ C
        · exact .inl (.inr (hCN hy))
        · exact (hcov hy).imp (fun h => .inl ⟨h, hy⟩) fun h => ⟨h, hy⟩)
      (by
        refine eq_empty_of_forall_notMem ?_
        rintro y ⟨-, hy1, hy2, hy3⟩
        refine (eq_empty_iff_forall_notMem.1 hd) y ⟨hy3, ?_, hy2⟩
        exact hy1.elim And.left fun h => hDu (hND ⟨h, hy3⟩))
    rcases huniv with h | h
    · exact (h (mem_univ x)).elim And.left fun h => hDu (hND ⟨h, hx⟩)
    · obtain ⟨c, hc⟩ := hne
      exact absurd hc (h (mem_univ c)).2
  intro u v hu hv hcov hd
  rcases hD u v hu hv (hDC.trans hcov) (subset_eq_empty (inter_subset_inter_left _ hDC) hd)
    with h | h
  · exact .inl (key u v hu hv hcov hd h)
  · exact .inr (key v u hv hu (union_comm u v ▸ hcov) (inter_comm u v ▸ hd) h)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

/-- Near the core of the band the surface lies near the new points. -/
theorem Capping.exists_nhd_core (K : Capping e) (he : IsAnnularBand (𝓡 2) e) {V : Set K.surface}
    (hV : IsOpen V) (h : ∀ i, K.disc i 0 ∈ V) :
    ∃ N, IsOpen N ∧ core e ⊆ N ∧ ∀ x ∈ N, x ∉ core e → K.toFun x ∈ V := by
  have hε : ∀ i, ∃ ε > 0, ∀ v, ‖v‖ < ε → K.disc i v ∈ V := fun i => by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((K.isLocalDiffeomorph_disc i).contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hV.mem_nhds (h i)))
    exact ⟨ε, hε, fun v hv => hball (mem_ball_zero_iff.2 hv)⟩
  choose ε hε hball using hε
  refine ⟨e '' {q | |q.2| < min (ε true) (ε false)}, he.isLocalDiffeomorph.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), by simp [hε], rfl⟩
  · rintro _ ⟨⟨t, s⟩, hs, rfl⟩ hc
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (show |s| < min (ε true) (ε false) from hs)
    rcases lt_trichotomy s 0 with h0 | rfl | h0
    · have := K.toFun_neg t (-s) (neg_pos.2 h0)
      rw [neg_neg] at this
      rw [this]
      exact hball false _ (by rwa [norm_turnPolar, abs_neg])
    · exact absurd ⟨t, rfl⟩ hc
    · rw [K.toFun_pos t s h0]
      exact hball true _ (by rwa [norm_turnPolar])

variable [T2Space F] [ConnectedSpace F]

/-- The core of the band does not separate when both new points lie in one disc. -/
theorem Capping.isPreconnected_compl_core (K : Capping e) (he : IsAnnularBand (𝓡 2) e)
    {G : ℂ → K.surface} (hG : IsDiscMap G) (hi : ∀ i, K.disc i 0 ∈ G '' closedBall 0 1) :
    IsPreconnected (core e)ᶜ := by
  obtain ⟨g, hg, hgK⟩ := K.exists_inverse (isClosed_core he)
  obtain ⟨Ψ, hΨ, -, -, hGΨ, -⟩ := hG.exists_smooth_plane isOpen_univ (subset_univ _)
  choose z hz using fun i => hGΨ (hi i)
  have hne : ∀ w ∈ (range z)ᶜ, ∀ i, Ψ w ≠ K.disc i 0 := fun w hw i h =>
    hw ⟨i, hΨ.injective ((hz i).trans h.symm)⟩
  obtain ⟨N, hN, hcN, hNΨ⟩ := K.exists_nhd_core he hΨ.isOpen_range fun i => ⟨z i, hz i⟩
  refine isPreconnected_compl_of_nhd (isClosed_core he) ⟨_, 0, rfl⟩ hN hcN
    (D := (fun w => g (Ψ w)) '' (range z)ᶜ) ?_ ?_ ?_
  · rintro x ⟨hxN, hxc⟩
    obtain ⟨w, hw⟩ := hNΨ x hxN hxc
    refine ⟨w, ?_, by simp only [hw, hgK x hxc]⟩
    rintro ⟨i, rfl⟩
    exact K.toFun_ne hxc i (hw.symm.trans (hz i))
  · refine ((finite_range z).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected.image _ fun w hw => ?_
    exact ((hg _ (hne w hw)).1.contMDiffAt.continuousAt.comp
      hΨ.continuous.continuousAt).continuousWithinAt
  · rintro _ ⟨w, hw, rfl⟩
    exact (hg _ (hne w hw)).2.1

omit [ConnectedSpace F] in
/-- A curve separates when it bounds in the capped surface a disc with both new points. -/
theorem Capping.not_isPreconnected_compl_range (K : Capping e) (he : IsAnnularBand (𝓡 2) e)
    {a : SimpleClosedCurve (𝓡 2) F} (hae : Disjoint a.range (core e)) {G : ℂ → K.surface}
    (hG : IsDiscMap G) (hGs : G '' sphere 0 1 = K.toFun '' a.range)
    (hi : ∀ i, K.disc i 0 ∈ G '' ball 0 1) : ¬ IsPreconnected a.rangeᶜ := by
  have hX : HasPlaneCharts K.surface := hasPlaneCharts_of_chartedSpace_euclidean
  have hcont : ContinuousOn K.toFun (core e)ᶜ := fun x hx =>
    (K.isLocalDiffeomorphAt_toFun x hx).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨N, hN, hcN, hNG⟩ := K.exists_nhd_core he (hG.isOpen_image_ball hX) hi
  obtain ⟨y, hy⟩ : ∃ y, y ∉ G '' closedBall 0 1 := by
    by_contra! h
    refine hG.notMem_interior hX (z := 1) (by simp) ?_
    rw [eq_univ_of_forall h, interior_univ]
    trivial
  have hball : G '' ball 0 1 ⊆ G '' closedBall 0 1 := image_mono ball_subset_closedBall
  obtain ⟨x, hx, rfl⟩ := K.image_toFun.superset
    (show y ∈ ({K.disc true 0, K.disc false 0} : Set K.surface)ᶜ by
      rintro (rfl | rfl)
      exacts [hy (hball (hi true)), hy (hball (hi false))])
  have haD : ∀ u ∈ a.range, K.toFun u ∈ G '' closedBall 0 1 := fun u hu =>
    image_mono sphere_subset_closedBall (hGs ▸ mem_image_of_mem _ hu)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro h
  have hcov : a.rangeᶜ ⊆ (N ∪ (core e)ᶜ ∩ K.toFun ⁻¹' (G '' ball 0 1)) ∪
      (core e)ᶜ ∩ K.toFun ⁻¹' (G '' closedBall 0 1)ᶜ := by
    intro u hu
    by_cases huc : u ∈ core e
    · exact .inl (.inl (hcN huc))
    by_cases huG : K.toFun u ∈ G '' closedBall 0 1
    · obtain ⟨z, hz, hzu⟩ := huG
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
      · exact .inl (.inr ⟨huc, z, mem_ball_zero_iff.2 h1, hzu⟩)
      · obtain ⟨v, hv, hvu⟩ := hGs.subset ⟨z, mem_sphere_zero_iff_norm.2 h1, hzu⟩
        exact absurd (K.injOn_toFun (disjoint_left.1 hae hv) huc hvu ▸ hv) hu
    · exact .inr ⟨huc, huG⟩
  rcases h _ _ (hN.union (hcont.isOpen_inter_preimage (isClosed_core he).isOpen_compl
    (hG.isOpen_image_ball hX))) (hcont.isOpen_inter_preimage (isClosed_core he).isOpen_compl
      hG.isCompact_image.isClosed.isOpen_compl) hcov (eq_empty_of_forall_notMem (by
        rintro u ⟨-, huN | huG, huc, hu⟩
        exacts [hu (hball (hNG u huN huc)), hu (hball huG.2)])) with h | h
  · rcases h (a := x) fun hxa => hy (haD x hxa) with hxN | hxG
    exacts [hy (hball (hNG x hxN hx)), hy (hball hxG.2)]
  · exact (h (a := e (0, 0)) (disjoint_right.1 hae ⟨0, rfl⟩)).1 ⟨0, rfl⟩

end FurtherProofs.DInvariant.CurveIsotopy
