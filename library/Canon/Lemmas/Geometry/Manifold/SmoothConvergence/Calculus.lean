/-
Compositions and pairs of smoothly convergent maps.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothConvergence.Jets

/-!
# Calculus of smooth convergence

On a locally closed subset of a finite-dimensional space with unique derivatives, such as an open
set or a closed disc less finitely many points, smooth convergence can be tested on derivatives at
points, it is uniform convergence of all derivatives on compact parts in every chart, and it passes
to compositions with smooth maps on both sides and to pairs.

## Main results

* `Manifold.tendstoSmoothlyOn_of_tendsto`: the test at points.
* `Manifold.tendstoSmoothlyOn_iff_isCompact`: convergence on compact parts in every chart.
* `Manifold.TendstoSmoothlyOn.comp_left`, `Manifold.TendstoSmoothlyOn.comp_right`,
  `Manifold.TendstoSmoothlyOn.prodMk`.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → V → M}
  {g : V → M} {p : Filter ι} {S : Set V}

omit [NormedSpace ℝ V] in
/-- What holds near every point of a compact part of a set holds on that part. -/
private theorem eventually_forall_mem_of_isCompact {K : Set V} (hK : IsCompact K) (hKS : K ⊆ S)
    {P : ι → V → Prop} (h : ∀ x ∈ K, ∀ᶠ q in p ×ˢ 𝓝[S] x, P q.1 q.2) :
    ∀ᶠ i in p, ∀ x ∈ K, P i x := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in p, ∀ x ∈ s, x ∈ S → P i x)
    (.of_forall fun _ _ h => h.elim) (fun s t hst ht => ht.mono fun i hi x hx => hi x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun i hi x hx => hx.elim (hi.1 x) (hi.2 x))
    (fun x hx => ?_) |>.mono fun i hi x hx => hi x hx (hKS hx)
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 (h x hx)
  exact ⟨{y | pb y}, nhdsWithin_mono x hKS hb, ha.mono fun i hi y hy _ => h hi hy⟩

/-- Smooth convergence on the traces of open sets that cover is smooth convergence. -/
theorem TendstoSmoothlyOn.of_locally
    (h : ∀ z ∈ S, ∃ O : Set V, IsOpen O ∧ z ∈ O ∧ TendstoSmoothlyOn I f g p (S ∩ O)) :
    TendstoSmoothlyOn I f g p S := by
  refine ⟨contMDiffOn_of_locally_contMDiffOn fun z hz => ?_, fun z₀ hz₀ => ?_⟩
  · obtain ⟨O, hO, hzO, hc⟩ := h z hz
    exact ⟨O, hO, hzO, hc.1⟩
  obtain ⟨O, hO, hzO, hc⟩ := h z₀ hz₀
  obtain ⟨K, hK, hKS, hgs, hev, hu⟩ := hc.2 z₀ ⟨hz₀, hzO⟩
  refine ⟨K, ?_, hKS.trans inter_subset_left, hgs, ?_, fun k => ?_⟩
  · rw [nhdsWithin_inter', inf_eq_left.2 (le_principal_iff.2
      (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)))] at hK
    exact hK
  · filter_upwards [hev] with i hi z hz
    exact ⟨(hi z hz).1, (contMDiffWithinAt_inter (hO.mem_nhds (hKS hz).2)).1 (hi z hz).2⟩
  · exact ((hu k).congr (Eventually.of_forall fun i z hz =>
      iteratedFDerivWithin_inter_open hO (hKS hz).2)).congr_right fun z hz =>
      iteratedFDerivWithin_inter_open hO (hKS hz).2

/-- Only the values on the set matter. -/
theorem TendstoSmoothlyOn.congr {f' : ι → V → M} {g' : V → M} (h : TendstoSmoothlyOn I f g p S)
    (hf : ∀ i, EqOn (f' i) (f i) S) (hg : EqOn g' g S) : TendstoSmoothlyOn I f' g' p S := by
  refine ⟨h.1.congr hg, fun z₀ hz₀ => ?_⟩
  obtain ⟨K, hK, hKS, hgK, hev, hu⟩ := h.2 z₀ hz₀
  rw [← hg hz₀] at hgK hev hu
  refine ⟨K, hK, hKS, fun z hz => hg (hKS hz) ▸ hgK z hz, hev.mono fun i hi z hz =>
    ⟨hf i (hKS hz) ▸ (hi z hz).1, (hi z hz).2.congr (hf i) (hf i (hKS hz))⟩, fun k =>
    ((hu k).congr (.of_forall fun i z hz => ?_)).congr_right fun z hz => ?_⟩
  · exact iteratedFDerivWithin_congr (fun y hy => congrArg _ (hf i hy).symm) (hKS hz) k
  · exact iteratedFDerivWithin_congr (fun y hy => congrArg _ (hg hy).symm) (hKS hz) k

/-- A smooth map is the limit of the constant family. -/
theorem TendstoSmoothlyOn.const (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g S) :
    TendstoSmoothlyOn I (fun _ => g) g p S :=
  ⟨hg, fun z₀ hz₀ => ⟨S ∩ g ⁻¹' (extChartAt I (g z₀)).source,
    inter_mem self_mem_nhdsWithin ((hg.continuousOn z₀ hz₀).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds _)), inter_subset_left, fun _ hz => hz.2,
    .of_forall fun _ z hz => ⟨hz.2, hg z hz.1⟩,
    fun _ _ hu => .of_forall fun _ _ _ => refl_mem_uniformity hu⟩⟩

omit [NormedSpace ℝ V] in
/-- A neighbourhood within a locally closed set contains a compact one. -/
theorem exists_isCompact_mem_nhdsWithin [ProperSpace V] (hc : IsLocallyClosed S) {x : V}
    (hx : x ∈ S) {N : Set V} (hN : N ∈ 𝓝[S] x) :
    ∃ K ∈ 𝓝[S] x, IsCompact K ∧ K ⊆ S ∧ K ⊆ N := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hc
  obtain ⟨O, hO, hON⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds hx.1) hO)
  have hK : Metric.closedBall x r ∩ Z ⊆ U ∩ Z := fun y hy => ⟨(hrO hy.1).1, hy.2⟩
  exact ⟨Metric.closedBall x r ∩ Z, inter_mem (mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds x hr)) (mem_of_superset self_mem_nhdsWithin inter_subset_right),
    (isCompact_closedBall x r).inter_right hZ, hK, fun y hy => hON ⟨(hrO hy.1).2, hK hy⟩⟩

/-- Maps converge smoothly when, in every chart, the derivatives of every order converge at every
point. -/
theorem tendstoSmoothlyOn_of_tendsto [IsManifold I ∞ M] [ProperSpace V] (hS : UniqueDiffOn ℝ S)
    (hc : IsLocallyClosed S) (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g S)
    (h : ∀ c, ∀ x ∈ S, g x ∈ (extChartAt I c).source →
      (∀ᶠ q in p ×ˢ 𝓝[S] x, f q.1 q.2 ∈ (extChartAt I c).source ∧
        ContMDiffWithinAt 𝓘(ℝ, V) I ∞ (f q.1) S q.2) ∧
      ∀ k, Tendsto (fun q : ι × V => iteratedFDerivWithin ℝ k (extChartAt I c ∘ f q.1) S q.2)
        (p ×ˢ 𝓝[S] x) (𝓝 (iteratedFDerivWithin ℝ k (extChartAt I c ∘ g) S x))) :
    TendstoSmoothlyOn I f g p S := by
  refine ⟨hg, fun z₀ hz₀ => ?_⟩
  obtain ⟨K, hK, hKc, hKS, hgK⟩ := exists_isCompact_mem_nhdsWithin hc hz₀
    ((hg.continuousOn z₀ hz₀).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := I) (g z₀)))
  refine ⟨K, hK, hKS, hgK, eventually_forall_mem_of_isCompact hKc hKS
    fun x hx => (h (g z₀) x (hKS hx) (hgK hx)).1, fun k => ?_⟩
  refine FloerAnalysis.tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hKc subset_rfl
    (fun x hx => ?_) fun x hx => ?_
  · refine (continuousWithinAt_iteratedFDerivWithin hS (hKS hx) ?_ k).mono hKS
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt' (by simpa using hgK hx)).comp_contMDiffWithinAt _ (hg x (hKS hx))
  · exact ((h (g z₀) x (hKS hx) (hgK hx)).2 k).mono_left
      (Filter.prod_mono le_rfl (nhdsWithin_mono x hKS))

variable [IsManifold I ∞ M] [ProperSpace V]

/-- Compositions with a smooth map of the manifolds converge. -/
theorem TendstoSmoothlyOn.comp_left {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (h : TendstoSmoothlyOn I f g p S) (hS : UniqueDiffOn ℝ S) (hc : IsLocallyClosed S)
    {U : Set M} (hU : IsOpen U) {Φ : M → N} (hΦ : ContMDiffOn I I' ∞ Φ U) (hgU : MapsTo g S U) :
    TendstoSmoothlyOn I' (fun i => Φ ∘ f i) (Φ ∘ g) p S := by
  refine tendstoSmoothlyOn_of_tendsto hS hc (hΦ.comp h.1 hgU) fun c x hx hxc => ?_
  have hU' : IsOpen (U ∩ Φ ⁻¹' (extChartAt I' c).source) :=
    hΦ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source c)
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [h.eventually_mem hx hU' ⟨hgU hx, hxc⟩] with q hq
    exact ⟨hq.1.2, (hΦ.contMDiffAt (hU.mem_nhds hq.1.1)).comp_contMDiffWithinAt _ hq.2⟩
  · refine h.tendsto_iteratedFDerivWithin_comp (Φ := extChartAt I' c ∘ Φ) hS hx hU' ?_
      ⟨hgU hx, hxc⟩ k
    exact (contMDiffOn_extChartAt (x := c)).comp (hΦ.mono inter_subset_left) fun y hy => by
      simpa using hy.2

omit [ProperSpace V] in
/-- Compositions with a smooth map of the variables converge. -/
theorem TendstoSmoothlyOn.comp_right {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ProperSpace W] {T : Set W} (h : TendstoSmoothlyOn I f g p S) (hS : UniqueDiffOn ℝ S)
    (hT : UniqueDiffOn ℝ T) (hc : IsLocallyClosed T) {θ : W → V} (hθ : ContDiffOn ℝ ∞ θ T)
    (hm : MapsTo θ T S) : TendstoSmoothlyOn I (fun i => f i ∘ θ) (g ∘ θ) p T := by
  refine tendstoSmoothlyOn_of_tendsto hT hc (h.1.comp hθ.contMDiffOn hm) fun c x hx hxc => ?_
  have hev := h.eventually_mem (hm hx) (isOpen_extChartAt_source (I := I) c) hxc
  have hθx : Tendsto (fun q : ι × W => (q.1, θ q.2)) (p ×ˢ 𝓝[T] x) (p ×ˢ 𝓝[S] θ x) :=
    tendsto_fst.prodMk (((hθ.continuousOn x hx).tendsto_nhdsWithin hm).comp tendsto_snd)
  have hT' : ∀ᶠ q in p ×ˢ 𝓝[T] x, q.2 ∈ T := tendsto_snd.eventually eventually_mem_nhdsWithin
  have hφ : ∀ {u : V → M} {z : V}, ContMDiffWithinAt 𝓘(ℝ, V) I ∞ u S z →
      u z ∈ (extChartAt I c).source → ContDiffWithinAt ℝ ∞ (extChartAt I c ∘ u) S z :=
    fun hu hz => by
      rw [← contMDiffWithinAt_iff_contDiffWithinAt]
      exact (contMDiffAt_extChartAt' (by simpa using hz)).comp_contMDiffWithinAt _ hu
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [hθx.eventually hev, hT'] with q hq hqT
    exact ⟨hq.1, hq.2.comp _ (hθ.contMDiffOn _ hqT) hm⟩
  · exact Manifold.tendsto_iteratedFDerivWithin_comp (f := fun _ => θ) (f₀ := θ)
      (g := fun i => extChartAt I c ∘ f i) (g₀ := extChartAt I c ∘ g) hT hS hx
      (hT'.mono fun q hq => ⟨hθ _ hq, hm hq⟩) (hθ x hx)
      (eventually_mem_nhdsWithin.mono fun y hy => hm hy)
      (hev.mono fun q hq => hφ hq.2 hq.1) (hφ (h.1 _ (hm hx)) hxc)
      (fun j => (continuousWithinAt_iteratedFDerivWithin hT hx (hθ x hx) j).tendsto.comp
        tendsto_snd)
      (h.tendsto_iteratedFDerivWithin_comp hS (hm hx) (isOpen_extChartAt_source c)
        (contMDiffOn_extChartAt.mono (by simp)) hxc) k

/-- **Convergence on compact parts.**  Maps converge smoothly exactly when, for every chart and
every compact part that the limit sends into it, they end up in the chart and their coordinate
expressions converge uniformly there with all derivatives. -/
theorem tendstoSmoothlyOn_iff_isCompact (hS : UniqueDiffOn ℝ S) (hc : IsLocallyClosed S) :
    TendstoSmoothlyOn I f g p S ↔ ContMDiffOn 𝓘(ℝ, V) I ∞ g S ∧
      ∀ e ∈ IsManifold.maximalAtlas I ∞ M, ∀ K ⊆ S, IsCompact K → MapsTo g K e.source →
        (∀ᶠ i in p, ∀ z ∈ K, f i z ∈ e.source ∧ ContMDiffWithinAt 𝓘(ℝ, V) I ∞ (f i) S z) ∧
        ∀ k, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (e.extend I ∘ f i) S)
          (iteratedFDerivWithin ℝ k (e.extend I ∘ g) S) p K := by
  refine ⟨fun h => ⟨h.1, fun e he K hKS hK hgK => ⟨eventually_forall_mem_of_isCompact hK hKS
    fun x hx => h.eventually_mem (hKS hx) e.open_source (hgK hx), fun k => ?_⟩⟩,
    fun h => ⟨h.1, fun z₀ hz₀ => ?_⟩⟩
  · have he' := OpenPartialHomeomorph.contMDiffOn_extend (I := I) he
    refine FloerAnalysis.tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK subset_rfl
      (fun x hx => ?_) fun x hx => ?_
    · refine (continuousWithinAt_iteratedFDerivWithin hS (hKS hx) ?_ k).mono hKS
      rw [← contMDiffWithinAt_iff_contDiffWithinAt]
      exact (he'.contMDiffAt (e.open_source.mem_nhds (hgK hx))).comp_contMDiffWithinAt _
        (h.1 x (hKS hx))
    · exact (h.tendsto_iteratedFDerivWithin_comp hS (hKS hx) e.open_source he' (hgK hx) k).mono_left
        (Filter.prod_mono le_rfl (nhdsWithin_mono x hKS))
  · obtain ⟨K, hK, hKc, hKS, hgK⟩ := exists_isCompact_mem_nhdsWithin hc hz₀
      ((h.1.continuousOn z₀ hz₀).preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I := I) (g z₀)))
    have := h.2 (chartAt H (g z₀)) (IsManifold.chart_mem_maximalAtlas _) K hKS hKc
      fun x hx => by simpa using hgK hx
    refine ⟨K, hK, hKS, hgK, ?_, this.2⟩
    simpa only [extChartAt_source] using this.1

section Vector

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {u : ι → V → W} {v : V → W} {u' : ι → V → W'} {v' : V → W'}

/-- Maps into a normed space converge smoothly when the derivatives of every order converge at
every point. -/
theorem tendstoSmoothlyOn_model_iff_tendsto (hS : UniqueDiffOn ℝ S) (hc : IsLocallyClosed S) :
    TendstoSmoothlyOn 𝓘(ℝ, W) u v p S ↔ ContDiffOn ℝ ∞ v S ∧ ∀ x ∈ S,
      (∀ᶠ q in p ×ˢ 𝓝[S] x, ContDiffWithinAt ℝ ∞ (u q.1) S q.2) ∧
      ∀ k, Tendsto (fun q : ι × V => iteratedFDerivWithin ℝ k (u q.1) S q.2) (p ×ˢ 𝓝[S] x)
        (𝓝 (iteratedFDerivWithin ℝ k v S x)) := by
  refine ⟨fun h => ⟨contMDiffOn_iff_contDiffOn.1 h.1, fun x hx => ⟨?_, fun k => ?_⟩⟩, fun h => ?_⟩
  · exact (h.eventually_mem hx isOpen_univ (mem_univ _)).mono fun q hq =>
      contMDiffWithinAt_iff_contDiffWithinAt.1 hq.2
  · exact h.tendsto_iteratedFDerivWithin_comp (Φ := id) hS hx isOpen_univ contMDiffOn_id
      (mem_univ _) k
  · refine tendstoSmoothlyOn_of_tendsto hS hc (contMDiffOn_iff_contDiffOn.2 h.1) fun c x hx _ => ?_
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ, true_and,
      PartialEquiv.refl_coe, Function.id_comp, contMDiffWithinAt_iff_contDiffWithinAt]
      using h.2 x hx

omit [ProperSpace V] in
/-- Convergent constants converge smoothly. -/
theorem tendstoSmoothlyOn_of_tendsto_const {a : ι → W} {b : W} (h : Tendsto a p (𝓝 b)) :
    TendstoSmoothlyOn 𝓘(ℝ, W) (fun i (_ : V) => a i) (fun _ => b) p S := by
  refine ⟨contMDiffOn_const, fun z₀ _ => ⟨S, self_mem_nhdsWithin, subset_rfl,
    fun z _ => mem_extChartAt_source _, .of_forall fun i z _ => ⟨?_, contMDiffWithinAt_const⟩,
    fun k => ?_⟩⟩ <;> simp only [extChartAt_model_space_eq_id]
  · exact mem_univ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi z _
  rcases k with _ | k
  · simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map]
    rwa [dist_comm]
  · simpa [Function.comp_def, iteratedFDerivWithin_succ_const] using hε

/-- Pairs of smoothly convergent maps into normed spaces converge. -/
theorem TendstoSmoothlyOn.prodMk (h : TendstoSmoothlyOn 𝓘(ℝ, W) u v p S)
    (h' : TendstoSmoothlyOn 𝓘(ℝ, W') u' v' p S) (hS : UniqueDiffOn ℝ S)
    (hc : IsLocallyClosed S) :
    TendstoSmoothlyOn 𝓘(ℝ, W × W') (fun i z => (u i z, u' i z)) (fun z => (v z, v' z)) p S := by
  rw [tendstoSmoothlyOn_model_iff_tendsto hS hc] at h h' ⊢
  refine ⟨h.1.prodMk h'.1, fun x hx => ⟨?_, fun k => ?_⟩⟩
  · filter_upwards [(h.2 x hx).1, (h'.2 x hx).1] with q hq hq' using hq.prodMk hq'
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [iteratedFDerivWithin_prodMk (h.1 x hx) (h'.1 x hx) hS hx hk]
  refine (((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => V) W W').continuous.tendsto
    _).comp (((h.2 x hx).2 k).prodMk_nhds ((h'.2 x hx).2 k))).congr' ?_
  filter_upwards [(h.2 x hx).1, (h'.2 x hx).1,
    tendsto_snd.eventually eventually_mem_nhdsWithin] with q hq hq' hqS
  exact (iteratedFDerivWithin_prodMk hq hq' hS hqS hk).symm

end Vector

end Manifold
