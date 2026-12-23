/-
The derivatives of smoothly convergent maps at a point.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth convergence at a point

Maps `f i` that converge smoothly on a set with unique derivatives do so at every point `x` of it:
for a smooth map `Φ` to a normed space that is defined near the image of `x`, the derivatives of
`Φ ∘ f i` at points near `x` converge together with the points.

## Main results

* `Manifold.tendsto_iteratedFDerivWithin_comp`: the derivatives of compositions converge at a
  point when those of the maps do, where the maps are smooth and composable near the point only.
* `Manifold.TendstoSmoothlyOn.eventually_mem`, `Manifold.TendstoSmoothlyOn.tendsto_apply`: smoothly
  convergent maps are smooth near each point and converge there.
* `Manifold.TendstoSmoothlyOn.tendsto_iteratedFDerivWithin_comp`: the derivatives at a point.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold

section Vector

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {l : Filter ι} {s : Set E}
  {t : Set F} {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G} {x : E}

omit [NormedSpace ℝ E] in
/-- What holds near a point holds near all points near it. -/
theorem eventually_eventually_prod_nhdsWithin {P : ι → E → Prop}
    (h : ∀ᶠ q in l ×ˢ 𝓝[s] x, P q.1 q.2) : ∀ᶠ q in l ×ˢ 𝓝[s] x, ∀ᶠ y in 𝓝[s] q.2, P q.1 y := by
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 h
  filter_upwards [ha.prod_mk (eventually_eventually_nhdsWithin.2 hb)] with q hq
  exact Filter.Eventually.mono hq.2 fun y hy => h (x := q.1) (y := y) hq.1 hy

/-- The derivatives of a map that is smooth at a point are continuous there. -/
theorem continuousWithinAt_iteratedFDerivWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ContDiffWithinAt ℝ ∞ f₀ s x) (k : ℕ) :
    ContinuousWithinAt (iteratedFDerivWithin ℝ k f₀ s) s x :=
  (h.differentiableWithinAt_iteratedFDerivWithin (by exact_mod_cast ENat.natCast_lt_top k)
    (by rwa [insert_eq_of_mem hx])).continuousWithinAt

/-- When the derivatives of `f i` converge at `x` and those of `g i` at `f₀ x`, those of the
compositions converge at `x`. -/
theorem tendsto_iteratedFDerivWithin_comp (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : x ∈ s)
    (hf : ∀ᶠ q in l ×ˢ 𝓝[s] x, ContDiffWithinAt ℝ ∞ (f q.1) s q.2 ∧ f q.1 q.2 ∈ t)
    (hf₀ : ContDiffWithinAt ℝ ∞ f₀ s x) (hf₀t : ∀ᶠ y in 𝓝[s] x, f₀ y ∈ t)
    (hg : ∀ᶠ q in l ×ˢ 𝓝[t] f₀ x, ContDiffWithinAt ℝ ∞ (g q.1) t q.2)
    (hg₀ : ContDiffWithinAt ℝ ∞ g₀ t (f₀ x))
    (hfl : ∀ j, Tendsto (fun q : ι × E => iteratedFDerivWithin ℝ j (f q.1) s q.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j f₀ s x)))
    (hgl : ∀ j, Tendsto (fun q : ι × F => iteratedFDerivWithin ℝ j (g q.1) t q.2)
      (l ×ˢ 𝓝[t] f₀ x) (𝓝 (iteratedFDerivWithin ℝ j g₀ t (f₀ x)))) (k : ℕ) :
    Tendsto (fun q : ι × E => iteratedFDerivWithin ℝ k (g q.1 ∘ f q.1) s q.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ k (g₀ ∘ f₀) s x)) := by
  have hval : Tendsto (fun q : ι × E => (q.1, f q.1 q.2)) (l ×ˢ 𝓝[s] x) (l ×ˢ 𝓝[t] f₀ x) := by
    refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, hf.mono fun q hq => hq.2⟩)
    have h := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp (hfl 0)
    simpa [Function.comp_def] using h
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hft := eventually_eventually_prod_nhdsWithin (P := fun i y => f i y ∈ t)
    (hf.mono fun q hq => hq.2)
  rw [iteratedFDerivWithin_comp_of_eventually_mem hg₀ hf₀ ht hs hx hf₀t hk]
  refine Tendsto.congr' (f₁ := fun q : ι × E => (ftaylorSeriesWithin ℝ (g q.1) t
      (f q.1 q.2)).taylorComp (ftaylorSeriesWithin ℝ (f q.1) s q.2) k) ?_ ?_
  · filter_upwards [hf, hft, hval.eventually hg, tendsto_snd.eventually eventually_mem_nhdsWithin]
      with q h1 h2 h3 h4
    exact (iteratedFDerivWithin_comp_of_eventually_mem h3 h1.1 ht hs h4 h2 hk).symm
  simp only [FormalMultilinearSeries.taylorComp]
  refine tendsto_finsetSum _ fun c _ => ?_
  exact ((c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear.tendsto
    _).comp (((hgl c.length).comp hval).prodMk_nhds
      (tendsto_pi_nhds.2 fun m => hfl (c.partSize m)))

end Vector

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → V → M}
  {g : V → M} {p : Filter ι} {S : Set V} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set M} {Φ : M → F} {x : V}

/-- Maps that converge smoothly on compact parts converge continuously. -/
theorem TendstoSmoothlyOn.tendsto_prod (h : TendstoSmoothlyOn I f g p S) (hx : x ∈ S) :
    Tendsto (fun q : ι × V => f q.1 q.2) (p ×ˢ 𝓝[S] x) (𝓝 (g x)) := by
  obtain ⟨K, hK, -, -, hfK, hu⟩ := h.2 x hx
  have hev : ∀ᶠ q in p ×ˢ 𝓝[S] x, f q.1 q.2 ∈ (extChartAt I (g x)).source := by
    filter_upwards [hfK.prod_mk (show ∀ᶠ z in 𝓝[S] x, z ∈ K from hK)] with q hq
      using (hq.1 _ hq.2).1
  have hc : ContinuousWithinAt (extChartAt I (g x) ∘ g) S x :=
    (continuousAt_extChartAt (g x)).comp_continuousWithinAt (h.1.continuousOn x hx)
  have h0 : Tendsto (fun q : ι × V => extChartAt I (g x) (f q.1 q.2)) (p ×ˢ 𝓝[S] x)
      (𝓝 (extChartAt I (g x) (g x))) :=
    FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn
      (F' := fun i z => extChartAt I (g x) (f i z)) hK hc (by
        have h1 := hu 0
        rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
        simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
          LinearIsometryEquiv.dist_map] using h1)
  have h1 := ((continuousAt_extChartAt_symm (g x)).tendsto.comp h0).congr'
    (hev.mono fun q hq => (extChartAt I (g x)).left_inv hq)
  rwa [extChartAt_to_inv] at h1

/-- Smoothly convergent maps are smooth near a point of the set and near their limit there. -/
theorem TendstoSmoothlyOn.eventually_mem (h : TendstoSmoothlyOn I f g p S) (hx : x ∈ S)
    (hU : IsOpen U) (hgx : g x ∈ U) : ∀ᶠ q in p ×ˢ 𝓝[S] x,
      f q.1 q.2 ∈ U ∧ ContMDiffWithinAt 𝓘(ℝ, V) I ∞ (f q.1) S q.2 := by
  obtain ⟨K, hK, -, -, hfK, -⟩ := h.2 x hx
  filter_upwards [(h.tendsto_prod hx).eventually (hU.mem_nhds hgx),
    hfK.prod_mk (show ∀ᶠ z in 𝓝[S] x, z ∈ K from hK)] with q hq hq'
  exact ⟨hq, (hq'.1 _ hq'.2).2⟩

/-- A smooth limit is the limit at every point. -/
theorem TendstoSmoothlyOn.tendsto_apply (h : TendstoSmoothlyOn I f g p S) (hx : x ∈ S) :
    Tendsto (fun i => f i x) p (𝓝 (g x)) :=
  (h.tendsto_prod hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx))

/-- The derivatives of the compositions with a smooth map to a normed space converge. -/
theorem TendstoSmoothlyOn.tendsto_iteratedFDerivWithin_comp [IsManifold I ∞ M]
    (h : TendstoSmoothlyOn I f g p S) (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) (hU : IsOpen U)
    (hΦ : ContMDiffOn I 𝓘(ℝ, F) ∞ Φ U) (hgx : g x ∈ U) (k : ℕ) :
    Tendsto (fun q : ι × V => iteratedFDerivWithin ℝ k (Φ ∘ f q.1) S q.2) (p ×ˢ 𝓝[S] x)
      (𝓝 (iteratedFDerivWithin ℝ k (Φ ∘ g) S x)) := by
  set φ := extChartAt I (g x)
  obtain ⟨K, hK, -, hgK, hfK, hu⟩ := h.2 x hx
  have hW : IsOpen (U ∩ φ.source) := hU.inter (isOpen_extChartAt_source _)
  have hgW : g x ∈ U ∩ φ.source := ⟨hgx, mem_extChartAt_source _⟩
  set t := φ.target ∩ φ.symm ⁻¹' U
  have ht : UniqueDiffOn ℝ t := hU.uniqueMDiffOn.uniqueDiffOn_target_inter _
  have hT : ContDiffOn ℝ ∞ (Φ ∘ φ.symm) t := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hΦ.comp ((contMDiffOn_extChartAt_symm (g x)).mono inter_subset_left) fun y hy => hy.2
  have hev := h.eventually_mem hx hW hgW
  have hg : ∀ᶠ y in 𝓝[S] x, g y ∈ U ∩ φ.source :=
    (h.1.continuousOn x hx).eventually (hW.mem_nhds hgW)
  have hmem : ∀ y ∈ U ∩ φ.source, φ y ∈ t := fun y hy =>
    ⟨φ.map_source hy.2, by rw [mem_preimage, φ.left_inv hy.2]; exact hy.1⟩
  have hφ : ∀ {u : V → M} {z : V}, ContMDiffWithinAt 𝓘(ℝ, V) I ∞ u S z → u z ∈ φ.source →
      ContDiffWithinAt ℝ ∞ (φ ∘ u) S z := fun hu hz => by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hz)).comp_contMDiffWithinAt _ hu
  have hc := Manifold.tendsto_iteratedFDerivWithin_comp (f := fun i => φ ∘ f i) (f₀ := φ ∘ g)
    (g := fun _ => Φ ∘ φ.symm) (g₀ := Φ ∘ φ.symm) (l := p) hS ht hx
    (hev.mono fun q hq => ⟨hφ hq.2 hq.1.2, hmem _ hq.1⟩) (hφ (h.1 x hx) hgW.2)
    (hg.mono fun y hy => hmem _ hy)
    ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun q hq => hT _ hq)
    (hT _ (hmem _ hgW))
    (fun j => FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hK
      (continuousWithinAt_iteratedFDerivWithin hS hx (hφ (h.1 x hx) hgW.2) j) (hu j))
    (fun j => (continuousWithinAt_iteratedFDerivWithin ht (hmem _ hgW)
      (hT _ (hmem _ hgW)) j).tendsto.comp tendsto_snd) k
  have hinv : ∀ {u : V → M} {z : V}, (∀ᶠ y in 𝓝[S] z, u y ∈ φ.source) → u z ∈ φ.source →
      iteratedFDerivWithin ℝ k ((Φ ∘ φ.symm) ∘ (φ ∘ u)) S z =
        iteratedFDerivWithin ℝ k (Φ ∘ u) S z :=
    fun hu hz => Filter.EventuallyEq.iteratedFDerivWithin_eq
      (hu.mono fun y hy => congrArg Φ (φ.left_inv hy)) (congrArg Φ (φ.left_inv hz)) k
  rw [hinv (hg.mono fun y hy => hy.2) hgW.2] at hc
  refine hc.congr' ?_
  filter_upwards [hev, eventually_eventually_prod_nhdsWithin
    (P := fun i y => f i y ∈ U ∩ φ.source) (hev.mono fun q hq => hq.1)] with q h1 h2
  exact hinv (h2.mono fun y hy => hy.2) h1.1.2

end Manifold
