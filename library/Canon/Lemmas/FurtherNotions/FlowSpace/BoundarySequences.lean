/-
The boundary of a hyperbolic group by sequences.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Boundary

/-!
# The boundary by sequences

The common limit points of the two copies of a hyperbolic group in a compact metric space are the
limits of the families of elements whose Gromov products tend to infinity.  Two such families have
the same limit exactly if their mutual products tend to infinity, and limits are close exactly if
the products are large.

## Main results

* `FurtherNotions.FlowSpace.IsTwinCompactification.exists_tendsto`
* `FurtherNotions.FlowSpace.IsTwinCompactification.exists_seq`
* `FurtherNotions.FlowSpace.IsTwinCompactification.eq_of_tendsto_product`
* `FurtherNotions.FlowSpace.IsTwinCompactification.exists_dist_le`
-/

open Set Filter Topology
open Metric.FourPoint

namespace FurtherNotions.FlowSpace

variable {Z α β : Type*} [MetricSpace Z] {l : Filter α} {l' : Filter β} {z w : Z}

/-- A family that comes arbitrarily close to a convergent one converges. -/
theorem tendsto_of_tendsto_dist [l'.NeBot] {f : α → Z} {g : β → Z}
    (h : Tendsto (fun p : α × β => dist (f p.1) (g p.2)) (l ×ˢ l') (𝓝 0))
    (hg : Tendsto g l' (𝓝 z)) : Tendsto f l (𝓝 z) := by
  have h1 : Tendsto (fun p : α × β => dist (f p.1) z) (l ×ˢ l') (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => dist_triangle _ (g p.2) _) ?_
    simpa using h.add ((tendsto_iff_dist_tendsto_zero.1 hg).comp tendsto_snd)
  rw [tendsto_iff_dist_tendsto_zero]
  rwa [← map_fst_prod l l', tendsto_map'_iff]

namespace IsTwinCompactification

variable {G : Type*} [Group G] [PseudoMetricSpace G] [MulAction G Z] {ι κ : G → Z} {x : α → G}
  {y : β → G}

theorem tendsto_dist (hZ : IsTwinCompactification ι κ)
    (h : Tendsto (fun p : α × β => product 1 (x p.1) (y p.2)) (l ×ˢ l') atTop) :
    Tendsto (fun p : α × β => dist (ι (x p.1)) (κ (y p.2))) (l ×ˢ l') (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le dist_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨r, hr⟩ := hZ.dist_lt ε hε
  exact (h.eventually_ge_atTop r).mono fun p hp => hr _ _ hp

theorem tendsto_product (hZ : IsTwinCompactification ι κ) (hx : Tendsto (ι ∘ x) l (𝓝 z))
    (hy : Tendsto (κ ∘ y) l' (𝓝 z)) :
    Tendsto (fun p : α × β => product 1 (x p.1) (y p.2)) (l ×ˢ l') atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨ε, hε, h⟩ := hZ.le_product r
  have h1 := (hx.comp tendsto_fst).dist (hy.comp (tendsto_snd (f := l)))
  rw [dist_self] at h1
  exact (h1.eventually (gt_mem_nhds hε)).mono fun p hp => h _ _ hp

/-- A family of elements whose Gromov products tend to infinity converges to a boundary point. -/
theorem exists_tendsto [CompactSpace Z] [l.NeBot] (hZ : IsTwinCompactification ι κ)
    (h : Tendsto (fun p : α × α => product 1 (x p.1) (x p.2)) (l ×ˢ l) atTop) :
    ∃ z ∈ boundary ι κ, Tendsto (ι ∘ x) l (𝓝 z) ∧ Tendsto (κ ∘ x) l (𝓝 z) := by
  have h0 := hZ.tendsto_dist h
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of l).map (ι ∘ x))
    (by simp)
  have h1 : Tendsto (κ ∘ x) l (𝓝 z) := by
    refine tendsto_of_tendsto_dist (l' := (Ultrafilter.of l : Filter α)) (g := ι ∘ x) ?_ hz
    have h2 : l ×ˢ (Ultrafilter.of l : Filter α) ≤ l ×ˢ l :=
      prod_mono le_rfl (Ultrafilter.of_le l)
    refine ((h0.comp tendsto_prod_swap).mono_left h2).congr fun p => ?_
    exact dist_comm _ _
  have h2 : Tendsto (ι ∘ x) l (𝓝 z) := tendsto_of_tendsto_dist h0 h1
  exact ⟨z, ⟨mem_closure_of_tendsto h2 (Eventually.of_forall fun a => mem_range_self _),
    mem_closure_of_tendsto h1 (Eventually.of_forall fun a => mem_range_self _)⟩, h2, h1⟩

/-- Every boundary point is the limit of a sequence whose Gromov products tend to infinity. -/
theorem exists_seq {δ : ℝ} [CompactSpace Z] (hZ : IsTwinCompactification ι κ)
    (hG : IsHyperbolicMetric G δ) (hz : z ∈ boundary ι κ) : ∃ x : ℕ → G,
      Tendsto (fun p : ℕ × ℕ => product 1 (x p.1) (x p.2)) (atTop ×ˢ atTop) atTop ∧
        Tendsto (ι ∘ x) atTop (𝓝 z) ∧ Tendsto (κ ∘ x) atTop (𝓝 z) := by
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.1 hz.1
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff_seq_limit.1 hz.2
  choose x hx using hu
  choose y hy using hv
  obtain rfl : ι ∘ x = u := funext hx
  obtain rfl : κ ∘ y = v := funext hy
  have h1 := hZ.tendsto_product hu' hv'
  have h2 : Tendsto (fun p : ℕ × ℕ => product 1 (x p.1) (x p.2)) (atTop ×ˢ atTop) atTop := by
    refine tendsto_atTop.2 fun r => ?_
    have h3 := (h1.eventually_ge_atTop (r + δ / 2)).curry
    filter_upwards [prod_mem_prod h3 h3] with p hp
    obtain ⟨n, h4, h5⟩ := ((show ∀ᶠ n in atTop, _ from hp.1).and hp.2).exists
    have h6 := min_product_le hG.fourPoint 1 (x p.1) (y n) (x p.2)
    rw [product_comm 1 (y n)] at h6
    linarith [le_min h4 h5]
  obtain ⟨w, -, h3, h4⟩ := hZ.exists_tendsto h2
  exact ⟨x, h2, hu', tendsto_nhds_unique hu' h3 ▸ h4⟩

/-- Two families whose mutual products tend to infinity have the same limit. -/
theorem eq_of_tendsto_product [l.NeBot] [l'.NeBot] (hZ : IsTwinCompactification ι κ)
    (h : Tendsto (fun p : α × β => product 1 (x p.1) (y p.2)) (l ×ˢ l') atTop)
    (hx : Tendsto (ι ∘ x) l (𝓝 z)) (hy : Tendsto (κ ∘ y) l' (𝓝 w)) : z = w :=
  tendsto_nhds_unique hx (tendsto_of_tendsto_dist (hZ.tendsto_dist h) hy)

/-- Boundary points with large products are close. -/
theorem exists_dist_le (hZ : IsTwinCompactification ι κ) {ε : ℝ} (hε : 0 < ε) : ∃ r, ∀ z w : Z,
    ∀ (l : Filter α) (l' : Filter β) (x : α → G) (y : β → G),
      Tendsto (ι ∘ x) l (𝓝 z) → Tendsto (κ ∘ y) l' (𝓝 w) →
        (∃ᶠ p in l ×ˢ l', r ≤ product 1 (x p.1) (y p.2)) → dist z w ≤ ε := by
  obtain ⟨r, h⟩ := hZ.dist_lt ε hε
  refine ⟨r, fun z w l l' x y hx hy hp => ?_⟩
  have h1 := (hx.comp (tendsto_fst (g := l'))).dist (hy.comp (tendsto_snd (f := l)))
  by_contra! h2
  obtain ⟨p, h3, h4⟩ := (hp.and_eventually (h1.eventually (lt_mem_nhds h2))).exists
  exact lt_asymm (h _ _ h3) h4

end IsTwinCompactification

end FurtherNotions.FlowSpace
