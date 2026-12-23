/-
The distance of a hyperbolic manifold gives its topology.
-/
import Canon.Lemmas.Hyperbolic.PathDistance
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper

/-!
# The distance of a hyperbolic manifold and its topology

In a hyperbolic manifold the distance `Hyperbolic.ManifoldStructure.pathEDist` of two points
that are close is at least their hyperbolic distance in a chart: the manifold is Hausdorff, so a
path that leaves the part of the manifold over a closed ball in the chart is at least as long as
the radius of the ball. With the short paths in the charts, this shows that the distance gives
the topology of the manifold.

## Main results

* `Hyperbolic.ManifoldStructure.edist_chart_le_pathEDist`: the lower bound in a chart.
* `Hyperbolic.ManifoldStructure.exists_mem_nhds_pathEDist_lt`: the distance is small near each
  point.
* `Hyperbolic.ManifoldStructure.nhds_metrized_eq`: the neighbourhoods of a point for the
  distance are its neighbourhoods in the manifold.
-/

open Set Filter Topology unitInterval
open scoped ENNReal

noncomputable section

namespace Hyperbolic

/-- Hyperbolic space is a proper metric space: its closed balls are compact. -/
theorem Space.properSpace (d : ℕ) : ProperSpace (Space d) := by
  cases d with
  | zero => exact inferInstanceAs (ProperSpace Unit)
  | succ n => exact inferInstanceAs (ProperSpace (HalfSpaceModel n))

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- In a hyperbolic manifold, let `φ` be a chart at `x` whose image contains the closed ball of
radius `r` about `φ x`. A point `q` at distance less than `r` from `x` lies in the domain of
`φ`, and its distance from `x` is at least the hyperbolic distance of `φ x` and `φ q`. -/
theorem ManifoldStructure.edist_chart_le_pathEDist (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x : M} (hx : x ∈ φ.source)
    {r : ℝ} (hr : Metric.closedBall (φ x) r ⊆ φ.target) {q : M}
    (hq : S.pathEDist x q < ENNReal.ofReal r) :
    q ∈ φ.source ∧ edist (φ x) (φ q) ≤ S.pathEDist x q := by
  classical
  have := Space.properSpace d
  have := S.t2Space
  have hr0 : 0 < r := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hq
    exact not_lt_bot hq
  -- the part of the manifold over the closed ball is compact, so it is closed
  have hCc : IsCompact (φ.symm '' Metric.closedBall (φ x) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hr)
  have hCsub : φ.symm '' Metric.closedBall (φ x) r ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hr hz)
  -- the distance from `φ x` in the chart, cut off at `r` and extended by `r`
  let F : M → ℝ := fun p => if p ∈ φ.source then min (dist (φ x) (φ p)) r else r
  have hFout : ∀ p ∉ φ.symm '' Metric.closedBall (φ x) r, F p = r := by
    intro p hp
    by_cases hps : p ∈ φ.source
    · have hlt : r ≤ dist (φ x) (φ p) := by
        by_contra hle
        exact hp ⟨φ p, Metric.mem_closedBall'.2 (not_le.1 hle).le, φ.left_inv hps⟩
      simp only [F, if_pos hps]
      exact min_eq_right hlt
    · simp only [F, if_neg hps]
  -- it does not increase the length of a path in a chart
  have hloc : ∀ ψ ∈ S.atlas, ∀ (p q : M) (γ : Path p q), range γ ⊆ ψ.source →
      edist (F p) (F q) ≤ eVariationOn (fun t => ψ (γ t)) univ := by
    intro ψ hψ p q γ hγ
    have h1 := eVariationOn.edist_le (fun t => F (γ t)) (mem_univ (0 : I)) (mem_univ (1 : I))
    simp only [γ.source, γ.target] at h1
    refine h1.trans (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
    by_cases ht : γ t ∈ φ.symm '' Metric.closedBall (φ x) r
    · have htφ : γ t ∈ φ.source := hCsub ht
      obtain ⟨g, hg⟩ := S.compatible φ hφ ψ hψ (γ t) ⟨htφ, hγ ⟨t, rfl⟩⟩
      refine ⟨γ ⁻¹' ({y | ψ y = g • φ y} ∩ φ.source),
        γ.continuous.continuousAt.preimage_mem_nhds
          (inter_mem hg (φ.open_source.mem_nhds htφ)), fun s hs s' hs' => ?_⟩
      have e1 : ψ (γ s) = g (φ (γ s)) := hs.1
      have e2 : ψ (γ s') = g (φ (γ s')) := hs'.1
      have hs2 : γ s ∈ φ.source := hs.2
      have hs2' : γ s' ∈ φ.source := hs'.2
      rw [e1, e2, g.isometry.edist_eq, edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [F, if_pos hs2, if_pos hs2']
      rw [Real.dist_eq]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), dist_comm (φ x), dist_comm (φ x)]
      exact abs_dist_sub_le _ _ _
    · refine ⟨γ ⁻¹' (φ.symm '' Metric.closedBall (φ x) r)ᶜ,
        γ.continuous.continuousAt.preimage_mem_nhds (hCc.isClosed.isOpen_compl.mem_nhds ht),
        fun s hs s' hs' => ?_⟩
      rw [hFout _ hs, hFout _ hs', edist_self]
      exact zero_le
  -- so it does not increase the distance of the manifold
  have hle : edist (F x) (F q) ≤ S.pathEDist x q :=
    ENNReal.le_iInf_sum_zipWith_of_triangle (e := fun p q => edist (F p) (F q))
      (fun _ _ _ => edist_triangle _ _ _)
      (fun p q => le_iInf fun ψ => le_iInf fun hψ => le_iInf fun γ => le_iInf fun hγ =>
        hloc ψ hψ p q γ hγ) x q
  have hFx : F x = 0 := by
    simp only [F, if_pos hx, dist_self]
    exact min_eq_left hr0.le
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    by_cases hp : p ∈ φ.source
    · simp only [F, if_pos hp]
      exact le_min dist_nonneg hr0.le
    · simp only [F, if_neg hp]
      exact hr0.le
  rw [hFx, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hF0 q)] at hle
  have hFq : F q < r := (ENNReal.ofReal_lt_ofReal_iff hr0).1 (lt_of_le_of_lt hle hq)
  have hqs : q ∈ φ.source := by
    by_contra h
    simp only [F, if_neg h] at hFq
    exact lt_irrefl _ hFq
  refine ⟨hqs, ?_⟩
  simp only [F, if_pos hqs] at hFq hle
  have hmin : min (dist (φ x) (φ q)) r = dist (φ x) (φ q) :=
    min_eq_left (le_of_not_ge fun h => by
      rw [min_eq_right h] at hFq
      exact lt_irrefl _ hFq)
  rw [hmin] at hle
  rwa [edist_dist]

/-- The distance of a hyperbolic manifold is small near each point: every point `x` has, for
each `ε > 0`, a neighbourhood all of whose points are at distance less than `ε` from `x`. -/
theorem ManifoldStructure.exists_mem_nhds_pathEDist_lt (S : ManifoldStructure d M) (x : M)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ W ∈ 𝓝 x, ∀ q ∈ W, S.pathEDist x q < ε := by
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_atlas x
  obtain ⟨V, hVo, hxV, hVsub, hV⟩ :=
    Space.exists_isOpen_forall_exists_path_lt φ.open_target (φ.map_source hx) hε'0
  refine ⟨φ.source ∩ φ ⁻¹' V, inter_mem (φ.open_source.mem_nhds hx)
    ((φ.continuousAt hx).preimage_mem_nhds (hVo.mem_nhds hxV)), fun q hq => ?_⟩
  obtain ⟨c, hcV, hc⟩ := hV (φ q) hq.2
  have hmem : ∀ t, c t ∈ φ.target := fun t => hVsub (hcV ⟨t, rfl⟩)
  let γ : Path x q :=
    { toFun := fun t => φ.symm (c t)
      continuous_toFun := φ.continuousOn_symm.comp_continuous c.continuous hmem
      source' := by rw [c.source, φ.left_inv hx]
      target' := by rw [c.target, φ.left_inv hq.1] }
  have hγ : range γ ⊆ φ.source := by
    rintro _ ⟨t, rfl⟩
    exact φ.map_target (hmem t)
  have hφγ : (fun t => φ (γ t)) = c := funext fun t => φ.right_inv (hmem t)
  refine lt_of_le_of_lt (S.pathEDist_le_eVariationOn hφ γ hγ) ?_
  rw [hφγ]
  exact hc.trans_le hε'

/-- The distance of a hyperbolic manifold gives its topology: the neighbourhoods of a point for
the distance are its neighbourhoods in the manifold. -/
theorem ManifoldStructure.nhds_metrized_eq (S : ManifoldStructure d M) (x : M) :
    @nhds S.Metrized (S.instPseudoEMetricSpace).toUniformSpace.toTopologicalSpace x =
      @nhds M _ x := by
  refine le_antisymm (fun U hU => ?_) (fun U hU => ?_)
  · -- a neighbourhood in the manifold contains a ball of the distance
    let U' : Set M := U
    have hU' : U' ∈ @nhds M _ x := hU
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_atlas x
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' interior U') :=
      φ.isOpen_inter_preimage_symm isOpen_interior
    have hxO : φ x ∈ φ.target ∩ φ.symm ⁻¹' interior U' := by
      refine ⟨φ.map_source hx, ?_⟩
      change φ.symm (φ x) ∈ interior U'
      rw [φ.left_inv hx]
      exact mem_interior_iff_mem_nhds.2 hU'
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hO (φ x) hxO
    have hr : Metric.closedBall (φ x) (ε₀ / 2) ⊆ φ.target := fun z hz =>
      (hball (Metric.closedBall_subset_ball (half_lt_self hε₀) hz)).1
    refine (@EMetric.mem_nhds_iff S.Metrized S.instPseudoEMetricSpace x U).2
      ⟨ENNReal.ofReal (ε₀ / 2), ENNReal.ofReal_pos.2 (half_pos hε₀), fun q hq => ?_⟩
    have hq' : S.pathEDist x q < ENNReal.ofReal (ε₀ / 2) :=
      (S.pathEDist_comm x q).trans_lt hq
    obtain ⟨hqs, hle⟩ := S.edist_chart_le_pathEDist hφ hx hr hq'
    have hd : dist (φ x) (φ q) < ε₀ / 2 := by
      have h1 := lt_of_le_of_lt hle hq'
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hε₀)] at h1
    have hq2 : φ.symm (φ q) ∈ interior U' :=
      (hball (Metric.mem_ball'.2 (hd.trans (half_lt_self hε₀)))).2
    rw [φ.left_inv hqs] at hq2
    exact (@interior_subset M _ U') hq2
  · -- a ball of the distance is a neighbourhood in the manifold
    obtain ⟨ε, hε, hsub⟩ := (@EMetric.mem_nhds_iff S.Metrized S.instPseudoEMetricSpace x U).1 hU
    obtain ⟨W, hW, hWq⟩ := S.exists_mem_nhds_pathEDist_lt x hε
    exact mem_of_superset hW fun q hq => hsub ((S.pathEDist_comm q x).trans_lt (hWq q hq))

end Hyperbolic
