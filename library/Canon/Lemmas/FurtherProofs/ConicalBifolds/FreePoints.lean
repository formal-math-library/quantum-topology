/-
Isomorphisms of bifolds keep the singular points.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# Free points

The free points of a group of sign changes are those near which different points lie in different
orbits.  So local isomorphisms of bifolds carry singular points to singular points, and free points
to free points if they are injective.

## Main results

* `FoamBifolds.isFree_iff_eventually`
* `InstantonWeb.BifoldAtlas.IsIsoAt.mem`, `InstantonWeb.BifoldAtlas.IsIsoAt.mem_iff`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

/-- The free points are those near which different points lie in different orbits. -/
theorem FoamBifolds.isFree_iff_eventually {n : ℕ} {T : Finset (Fin n)} {x : Coord n} :
    IsFree T x ↔ ∀ᶠ p : Coord n × Coord n in 𝓝 (x, x),
      (∃ s ∈ signGroup T, p.2 = signAct s p.1) → p.1 = p.2 := by
  refine ⟨fun h => ?_, fun h s hs hx => ?_⟩
  · have h1 : ∀ᶠ p in 𝓝 (x, x), ∀ s : Fin n → ℤˣ, s ∈ signGroup T → p.2 = signAct s p.1 →
        s = 1 := by
      refine eventually_all.2 fun s => ?_
      by_cases hs : s ∈ signGroup T ∧ s ≠ 1
      · filter_upwards [(isOpen_ne_fun continuous_snd ((GaugeAnalysis.continuous_signAct s).comp
          continuous_fst)).mem_nhds (x := (x, x)) fun e => hs.2 (h s hs.1 e.symm)] with p hp _ e
        exact absurd e hp
      · exact .of_forall fun p h1 _ => not_not.1 fun h2 => hs ⟨h1, h2⟩
    filter_upwards [h1] with p hp ⟨s, hs, e⟩
    rw [e, hp s hs e]
    ext
    simp [signAct]
  · have h1 := (continuous_id.prodMk (GaugeAnalysis.continuous_signAct s)).tendsto x
    rw [id, hx] at h1
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (h1.eventually h)
    obtain ⟨y, hy, hy'⟩ :=
      closure_nonempty_iff.1 ⟨_, GaugeAnalysis.mem_closure_isFree (T := T) hUo hxU⟩
    exact hy' s hs (hU hy ⟨s, hs, rfl⟩).symm

namespace InstantonWeb.BifoldAtlas

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {S : Set M} {S' : Set M'}
  {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I' M' S'}

/-- **Isomorphisms carry singular points to singular points.** -/
theorem IsIsoAt.mem {h : M → M'} {p : M} (hp : A.IsIsoAt A' h p) (h0 : p ∈ S) : h p ∈ S' := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  rw [← hc.self_of_nhds, A'.chart_mem_iff j _ hψx]
  refine mt (fun h1 => ?_) ((A.chart_mem_iff i x hx).1 h0)
  rw [FoamBifolds.isFree_iff_eventually, nhds_prod_eq, ← hψ.map_nhds_eq', prod_map_map_eq,
    eventually_map] at h1
  obtain ⟨Φ, hxΦ, hΦ⟩ := id hψ
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ A.domain i ∧ ψ y ∈ A'.domain j ∧ y ∈ Φ.source ∧
      A'.chart j (ψ y) = h (A.chart i y) := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx, hψ.contMDiffAt.continuousAt
      ((A'.isOpen_domain j).mem_nhds hψx), Φ.open_source.mem_nhds hxΦ, hc] with y h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  rw [FoamBifolds.isFree_iff_eventually, nhds_prod_eq]
  filter_upwards [h1, prod_mem_prod h2 h2] with p h3 ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ h4
  refine (Φ.injOn.congr hΦ.symm) c c' (h3 ((A'.chart_eq_iff j _ b _ b').1 ?_))
  rw [d, d', (A.chart_eq_iff i _ a _ a').2 h4]

/-- **Isomorphisms keep the singular points**, if they are injective. -/
theorem IsIsoAt.mem_iff {h : M → M'} {p : M} (hp : A.IsIsoAt A' h p) {U : Set M} (hU : U ∈ 𝓝 p)
    (hi : InjOn h U) : h p ∈ S' ↔ p ∈ S := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  rw [← hc.self_of_nhds, A'.chart_mem_iff j _ hψx, A.chart_mem_iff i x hx, not_iff_not,
    FoamBifolds.isFree_iff_eventually, FoamBifolds.isFree_iff_eventually, nhds_prod_eq,
    nhds_prod_eq, ← hψ.map_nhds_eq', prod_map_map_eq, eventually_map]
  obtain ⟨Φ, hxΦ, hΦ⟩ := id hψ
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ A.domain i ∧ A.chart i y ∈ U ∧ ψ y ∈ A'.domain j ∧ y ∈ Φ.source ∧
      A'.chart j (ψ y) = h (A.chart i y) := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx, continuousAt_chart hx hU,
      hψ.contMDiffAt.continuousAt ((A'.isOpen_domain j).mem_nhds hψx), Φ.open_source.mem_nhds hxΦ,
      hc] with y h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  refine eventually_congr ?_
  filter_upwards [prod_mem_prod h1 h1] with p ⟨⟨a, b, c, d, e⟩, ⟨a', b', c', d', e'⟩⟩
  rw [← A'.chart_eq_iff j _ c _ c', e, e', hi.eq_iff b b', A.chart_eq_iff i _ a _ a',
    (Φ.injOn.congr hΦ.symm).eq_iff d d']

end InstantonWeb.BifoldAtlas
