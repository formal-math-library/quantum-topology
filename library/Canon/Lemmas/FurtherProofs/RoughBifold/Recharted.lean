/-
Manifolds with other charts along a closed set.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Other charts along a closed set

A manifold is given other charts along a closed set, which are related to the old ones off the set.

## Main definitions

* `FurtherProofs.RoughBifold.Recharted c`: the space with other charts.
* `FurtherProofs.RoughBifold.IsOffChart K e x`: charts at the point `x` which are smooth off `K`.
* `FurtherProofs.RoughBifold.AreRelated e e' x`: maps which differ by a diffeomorphism near `x`.

## Main result

* `FurtherProofs.RoughBifold.exists_recharted`: charts along a closed set are exchanged.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.RoughBifold

variable {N : Type*} [TopologicalSpace N]

section

variable {H : Type*} [TopologicalSpace H]

variable {φ : N → OpenPartialHomeomorph N H} (c : ∀ x, x ∈ (φ x).source)

/-- The space `N` with the charts `φ x` at the points `x`. -/
def Recharted (_ : ∀ x, x ∈ (φ x).source) : Type _ := N

instance : TopologicalSpace (Recharted c) := inferInstanceAs (TopologicalSpace N)

instance : ChartedSpace H (Recharted c) := ⟨range φ, φ, c, mem_range_self⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near the point `x` the maps `e` and `e'` differ by a diffeomorphism. -/
def AreRelated (e e' : N → E) (x : N) : Prop :=
  ∃ G : E → E, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G (e' x) ∧ ∀ᶠ y in 𝓝 x, e y = G (e' y)

/-- Near the point `x` the map `e` is a homeomorphism, which is smooth off `K`. -/
def IsOffChart [ChartedSpace E N] (K : Set N) (e : N → E) (x : N) : Prop :=
  ∃ Φ : OpenPartialHomeomorph N E, x ∈ Φ.source ∧ EqOn e Φ Φ.source ∧
    ∀ y ∈ Φ.source \ K, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ y

namespace AreRelated

variable {e e' e'' : N → E} {x : N}

theorem refl (e : N → E) (x : N) : AreRelated e e x :=
  ⟨id, (Diffeomorph.refl 𝓘(ℝ, E) E ∞).isLocalDiffeomorph _, .of_forall fun _ => rfl⟩

theorem symm (h : AreRelated e e' x) (he : ContinuousAt e' x) : AreRelated e' e x := by
  obtain ⟨G, hG, h⟩ := h
  refine ⟨hG.localInverse, h.self_of_nhds ▸ hG.localInverse_isLocalDiffeomorphAt, ?_⟩
  filter_upwards [h, he.eventually hG.localInverse_eventuallyEq_left] with y hy hy'
  exact ((congrArg _ hy).trans hy').symm

theorem trans (h : AreRelated e e' x) (h' : AreRelated e' e'' x) : AreRelated e e'' x := by
  obtain ⟨G, hG, h⟩ := h
  obtain ⟨G', hG', h'⟩ := h'
  exact ⟨G ∘ G', hG'.comp (hg := h'.self_of_nhds ▸ hG), (h.and h').mono fun y hy =>
    hy.1.trans (congrArg G hy.2)⟩

theorem eventually (h : AreRelated e e' x) (he : ContinuousAt e' x) :
    ∀ᶠ y in 𝓝 x, AreRelated e e' y := by
  obtain ⟨G, ⟨Φ, hx, hG⟩, h⟩ := h
  filter_upwards [h.eventually_nhds, he.eventually (Φ.open_source.mem_nhds hx)] with y hy hy'
    using ⟨G, ⟨Φ, hy', hG⟩, hy⟩

end AreRelated

theorem IsOffChart.continuousAt [ChartedSpace E N] {K : Set N} {e : N → E} {x : N}
    (h : IsOffChart K e x) : ContinuousAt e x := by
  obtain ⟨Φ, hx, he, -⟩ := h
  exact (Φ.continuousAt hx).congr (eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy =>
    (he hy).symm)

variable [ChartedSpace E N]

/-- Local diffeomorphisms of one manifold are related. -/
private theorem areRelated_of_isLocalDiffeomorphAt {e e' : N → E} {x : N}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x)
    (he' : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e' x) : AreRelated e e' x := by
  have h1 : he'.localInverse (e' x) = x := he'.localInverse_left_inv he'.localInverse_mem_target
  refine ⟨e ∘ he'.localInverse, he'.localInverse_isLocalDiffeomorphAt.comp (hg := h1.symm ▸ he), ?_⟩
  filter_upwards [he'.localInverse_eventuallyEq_left] with y hy using congrArg e hy.symm

/-- **Charts along a closed set are exchanged**, if the new charts are related. -/
theorem exists_recharted [IsManifold 𝓘(ℝ, E) ∞ N] {K : Set N} (hK : IsClosed K) {u : N → N → E}
    (hu : ∀ x ∈ K, IsOffChart K (u x) x)
    (hu' : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, AreRelated (u x) (u y) y) :
    ∃ (φ : N → OpenPartialHomeomorph N E) (c : ∀ x, x ∈ (φ x).source),
      IsManifold 𝓘(ℝ, E) ∞ (Recharted c) ∧
      (∀ x ∉ K, IsLocalDiffeomorphAt (M := N) (N := Recharted c) 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ id x) ∧
        ∀ x ∈ K, IsLocalDiffeomorphAt (M := Recharted c) 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (u x) x := by
  have h1 (x : N) : ∃ φ : OpenPartialHomeomorph N E, x ∈ φ.source ∧
      (∀ y ∈ φ.source \ K, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ y) ∧
        (x ∈ K → EqOn (u x) φ φ.source) ∧ ∀ y ∈ φ.source ∩ K, AreRelated φ (u y) y := by
    by_cases hx : x ∈ K
    · obtain ⟨Φ, hΦ, h1, h2⟩ := hu x hx
      obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hu' x hx))
      refine ⟨Φ.restrOpen W hWo, ⟨hΦ, hxW⟩, fun y hy => h2 y ⟨hy.1.1, hy.2⟩,
        fun _ => h1.mono inter_subset_left, fun y hy => ?_⟩
      obtain ⟨G, hG, h3⟩ := hW y hy.1.2 hy.2
      refine ⟨G, hG, ?_⟩
      filter_upwards [h3, Φ.open_source.mem_nhds hy.1.1] with z hz hz' using (h1 hz').symm.trans hz
    · refine ⟨(chartAt E x).restrOpen Kᶜ hK.isOpen_compl, ⟨mem_chart_source E x, hx⟩,
        fun y hy => Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn _ contMDiffOn_chart
          contMDiffOn_chart_symm hy.1.1, fun h => (hx h).elim, fun y hy => (hy.1.2 hy.2).elim⟩
  choose φ c hd hφ h using h1
  have h2 {x x' z : N} (hz : z ∈ (φ x).source) (hz' : z ∈ (φ x').source) :
      AreRelated (φ x') (φ x) z := by
    by_cases hzK : z ∈ K
    · exact (h x' z ⟨hz', hzK⟩).trans ((h x z ⟨hz, hzK⟩).symm (hu z hzK).continuousAt)
    · exact areRelated_of_isLocalDiffeomorphAt (hd x' z ⟨hz', hzK⟩) (hd x z ⟨hz, hzK⟩)
  have h3 : IsManifold 𝓘(ℝ, E) ∞ (Recharted c) := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩ v ⟨⟨hv, hv'⟩, -⟩
    obtain ⟨G, hG, h3⟩ := h2 ((φ x).map_target hv) hv'
    have h4 : φ x ((φ x).symm v) = v := (φ x).right_inv hv
    have h4 : ContDiffAt ℝ ∞ G v := h4 ▸ hG.contMDiffAt.contDiffAt
    refine (h4.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [((φ x).symm.continuousAt hv).eventually h3, (φ x).open_target.mem_nhds hv]
      with w hw hw'
    exact hw.trans (congrArg G ((φ x).right_inv hw'))
  have h4 (x : N) : IsLocalDiffeomorphAt (M := Recharted c) 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ x) x :=
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (M := Recharted c) _ contMDiffOn_chart
      contMDiffOn_chart_symm (c x)
  refine ⟨φ, c, h3, fun x hxK => ?_, fun x hxK => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hd x x ⟨c x, hxK⟩).comp
      (hg := (h4 x).localInverse_isLocalDiffeomorphAt)) (h4 x).localInverse_eventuallyEq_left
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h4 x)
      (eventually_of_mem ((φ x).open_source.mem_nhds (c x)) fun y hy => (hφ x hxK hy).symm)

end FurtherProofs.RoughBifold
