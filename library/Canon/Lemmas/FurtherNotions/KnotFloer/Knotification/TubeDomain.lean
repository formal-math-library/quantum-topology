/-
Domains on a surface with a tube.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.CarriedEuler
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeComponents

/-!
# Domains on a surface with a tube

A function on the regions of a diagram with the same value at the two ends of a tube is one on the
surface with the tube, and conversely.

## Main results

* `FurtherNotions.KnotFloer.IsTube.isCarried`: the circles stay when the surface gets a tube.
* `FurtherNotions.KnotFloer.exists_carried`: functions constant near the points off a set.
* `FurtherNotions.KnotFloer.IsTube.exists_pull`: functions on the regions of the surface with the tube.
* `FurtherNotions.KnotFloer.IsTube.exists_isPeriodicDomain`: periodic domains.
-/

open Set Metric Filter Function Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- A function on a compact space that is constant near the points off a closed set in the source of
a partial homeomorphism, and has one value outside the source, is carried to such a function. -/
theorem exists_carried {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : OpenPartialHomeomorph X Y) {K : Set X} (hK : IsClosed K) (hKs : K ⊆ f.source)
    {g : X → ℤ} (hg : ∀ x ∉ K, ∀ᶠ y in 𝓝 x, g y = g x) {c : ℤ} (hc : ∀ x ∉ f.source, g x = c) :
    ∃ g' : Y → ℤ, (∀ x ∈ f.source, g' (f x) = g x) ∧ (∀ y ∉ f.target, g' y = c) ∧
      ∀ y ∉ f '' K, ∀ᶠ z in 𝓝 y, g' z = g' y := by
  classical
  set g' : Y → ℤ := fun y => if y ∈ f.target then g (f.symm y) else c
  have h1 : ∀ y ∈ f.target, g' y = g (f.symm y) := fun y hy => if_pos hy
  have h2 : ∀ y ∉ f.target, g' y = c := fun y hy => if_neg hy
  refine ⟨g', fun x hx => by rw [h1 _ (f.map_source hx), f.left_inv hx], h2, fun y hy => ?_⟩
  by_cases hyt : y ∈ f.target
  · have hyK : f.symm y ∉ K := fun h => hy ⟨_, h, f.right_inv hyt⟩
    filter_upwards [f.open_target.mem_nhds hyt,
      (f.continuousAt_symm hyt).eventually (hg _ hyK)] with z hz hzy
    rw [h1 z hz, h1 y hyt, hzy]
  · -- the points where the function does not have the value `c` are compact in the source
    set V : Set X := {x | x ∉ K ∧ g x = c}
    have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hK.isOpen_compl.mem_nhds hx.1, hg x hx.1] with z hz hzx
      exact ⟨hz, hzx.trans hx.2⟩
    have hVs : Vᶜ ⊆ f.source := fun x hx => by_contra fun hxs => hx ⟨fun h => hxs (hKs h), hc x hxs⟩
    have hcl : IsClosed (f '' Vᶜ) :=
      (hV.isClosed_compl.isCompact.image_of_continuousOn (f.continuousOn.mono hVs)).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨x, hx, e⟩ => hyt (e ▸ f.map_source (hVs hx))]
      with z hz
    rw [h2 y hyt]
    by_cases hzt : z ∈ f.target
    · rw [h1 z hzt]
      exact (not_not.1 fun h => hz ⟨_, h, f.right_inv hzt⟩ : f.symm z ∈ V).2
    · exact h2 z hzt

variable {D E : PointedDiagram} {f : OpenPartialHomeomorph D.Surface E.Surface}
  {b : Bool → ℂ → D.Surface} {ν : ℝ × Circle → E.Surface}

/-- The circles stay when the surface gets a tube. -/
theorem IsTube.isCarried (hf : IsTube f b ν)
    (hoff : ∀ c, b c 0 ∉ circleSet D.lower ∪ circleSet D.upper)
    (hlo : (range fun i => range (E.lower i)) = (range fun i => range (f ∘ D.lower i)))
    (hup : (range fun i => range (E.upper i)) = (range fun i => range (f ∘ D.upper i))) :
    IsCarried f where
  contMDiffOn := hf.contMDiffOn
  contMDiffOn_symm := hf.contMDiffOn_symm
  isOrientationPreservingOn := hf.isOrientationPreservingOn
  lower := ⟨fun i u => hf.source_eq ▸ fun ⟨c, hc⟩ => hoff c (Or.inl (mem_iUnion.2 ⟨i, u, hc.symm⟩)),
    hlo⟩
  upper := ⟨fun i u => hf.source_eq ▸ fun ⟨c, hc⟩ => hoff c (Or.inr (mem_iUnion.2 ⟨i, u, hc.symm⟩)),
    hup⟩

/-- **Periodic domains stay**: a function on the regions that agrees with a periodic domain near the
circles is one. -/
theorem IsCarried.isPeriodicDomain (h : IsCarried f) {g : D.Surface → ℤ} {g' : E.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x)
    (hgg' : ∀ x ∈ f.source, g' (f x) = g x) {O : Set D.Surface} {O' : Set E.Surface}
    (hO : ∀ x ∈ O, g x = 0)
    (hg' : IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) O' g') :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) O g := by
  have hreg := BP.eq_on_regions hg
  refine ⟨fun x hx y hy => hreg x hx.2 y (by rwa [compl_eq_univ_sdiff]), hO,
    fun p hp c hc q hq => ?_⟩
  have hcar : Sheet.CarriesCurves f (range ∘ E.lower) (range ∘ E.upper) (range ∘ D.lower)
      (range ∘ D.upper) := ⟨fun q hq => h.lower.mem_iff hq, fun q hq => h.upper.mem_iff hq⟩
  have hps := h.lower.subset_source hp.1
  obtain ⟨c', r, hr, hr1, hc', hmap⟩ := Sheet.exists_chart hcar.symm (f.map_source hps)
    (c := c) (by rw [f.left_inv hps]; exact hc)
  have key : ∀ j, g (q j) = g' (quadrantPoint c' j) := fun j => by
    have hm := CornerChart.middle_mem_sector j
    obtain ⟨hs, he⟩ := hmap _ (Manifold3.sector_subset_ball j hm)
    obtain ⟨z, hz, hzq⟩ := hq j
    rw [← hzq, CornerChart.apply_eq_quadrantPoint hreg hc hz,
      ← CornerChart.apply_eq_quadrantPoint hreg hc (Manifold3.smul_mem_sector hm hr hr1), ← he,
      ← hgg' _ (f.map_target hs), f.right_inv hs]
    rfl
  simp only [key]
  exact hg'.2.2 _ ⟨(h.lower.mem_iff hps).1 hp.1, (h.upper.mem_iff hps).1 hp.2⟩ c' hc' _
    fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩

/-- The middle of a tube lies outside the target. -/
theorem IsTube.notMem_target (hf : IsTube f b ν) (u : Circle) : ν (0, u) ∉ f.target := by
  rw [hf.target_eq]
  exact fun hn => hn ⟨u, rfl⟩

/-- **A function on the regions of a surface with a tube** is one on the regions of the old surface
with one value at the two ends of the tube. -/
theorem IsTube.exists_pull (hf : IsTube f b ν) (h : IsCarried f) {g' : E.Surface → ℤ}
    (hg' : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper, ∀ᶠ y in 𝓝 x, g' y = g' x) :
    ∃ (g : D.Surface → ℤ) (c : ℤ),
      (∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x) ∧
      (∀ x ∈ f.source, g' (f x) = g x) ∧ (∀ x ∉ f.source, g x = c) ∧ ∀ y ∉ f.target, g' y = c := by
  have hsub : circleSet E.lower ∪ circleSet E.upper ⊆ f.target :=
    union_subset h.symm.lower.subset_source h.symm.upper.subset_source
  have hc' : ∀ p ∉ f.target, g' p = g' (ν (0, 1)) := fun p hp => by
    rw [hf.target_eq] at hp
    obtain ⟨u, rfl⟩ := not_not.1 hp
    have hs : range (fun u => ν (0, u)) ⊆ (circleSet E.lower ∪ circleSet E.upper)ᶜ :=
      range_subset_iff.2 fun v hv => hf.notMem_target v (hsub hv)
    exact BP.eq_on_regions hg' _ (hs (mem_range_self 1)) _
      ((isPreconnected_range (hf.contMDiffOn_tube.continuousOn.comp_continuous (by fun_prop)
        fun u => ⟨by simp, mem_univ _⟩)).subset_connectedComponentIn (mem_range_self 1) hs
          (mem_range_self u))
  obtain ⟨g, hgf, hc, hg⟩ := exists_carried f.symm ((BP.PairData.isClosed_circleSet E).1.union
    (BP.PairData.isClosed_circleSet E).2) hsub hg' hc'
  rw [image_union, ← h.symm.lower.circleSet_eq, ← h.symm.upper.circleSet_eq] at hg
  exact ⟨g, _, hg, fun p hp => by rw [← hgf _ (f.map_source hp), f.left_inv hp], hc, hc'⟩

/-- **A periodic domain on a surface with a tube** is one on the old surface with one value at the
two ends of the tube. -/
theorem IsTube.exists_isPeriodicDomain (hf : IsTube f b ν) (h : IsCarried f) {O' : Set E.Surface}
    {g' : E.Surface → ℤ}
    (hg' : IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) O' g') :
    ∃ (g : D.Surface → ℤ) (c : ℤ),
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (f.source ∩ f ⁻¹' O') g ∧
      (∀ x ∈ f.source, g' (f x) = g x) ∧ (∀ x ∉ f.source, g x = c) ∧ ∀ y ∉ f.target, g' y = c := by
  obtain ⟨g, c, hg, hgg', hc, hc'⟩ := hf.exists_pull h fun x hx =>
    DomainBoundary.eventually_eq_of_regions (BP.PairData.isClosed_circleSet E).1
      (BP.PairData.isClosed_circleSet E).2 (DomainBoundary.eq_on_regions_of_isPeriodicDomain hg') hx
  exact ⟨g, c, h.isPeriodicDomain hg hgg' (fun x hx => (hgg' x hx.1).symm.trans (hg'.2.1 _ hx.2))
    hg', hgg', hc, hc'⟩

/-- A function with one value at the two ends of a tube has this value outside the source. -/
theorem IsTube.eq_of_notMem_source (hf : IsTube f b ν) {g : D.Surface → ℤ} {n : ℤ}
    (h : ∀ c, g (b c 0) = n) : ∀ x ∉ f.source, g x = n := fun x hx => by
  rw [hf.source_eq] at hx
  obtain ⟨c, rfl⟩ := not_not.1 hx
  exact h c

/-- The points other than the ends of a tube lie in the source. -/
theorem IsTube.sdiff_subset_source (hf : IsTube f b ν) {w z : Set D.Surface}
    (hw : b true 0 ∈ w) (hz : b false 0 ∈ z) (hwz : Disjoint w z) :
    w \ {b true 0} ⊆ f.source ∧ z \ {b false 0} ⊆ f.source := by
  rw [hf.source_eq]
  constructor <;> rintro x ⟨hx, hxb⟩ ⟨c, rfl⟩ <;> cases c
  exacts [disjoint_left.1 hwz hx hz, hxb rfl, hxb rfl, disjoint_left.1 hwz hw hx]

/-- The further points of a diagram with a tube are finitely many and no basepoints. -/
theorem IsTubed.finite_and_disjoint {z : Set D.Surface} {y : Set E.Surface} (h : IsTubed D z E y)
    (hz : z.Finite) (hwz : Disjoint (range D.w) z) : y.Finite ∧ Disjoint (range E.w) y := by
  obtain ⟨f, b, ν, hf, hw, hb, -, -, -, hEw, rfl⟩ := h
  obtain ⟨hws, hzs⟩ := hf.sdiff_subset_source hw hb hwz
  refine ⟨(hz.subset sdiff_subset).image f, ?_⟩
  rw [hEw, disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  exact disjoint_left.1 hwz hp.1 (f.injOn (hzs hq) (hws hp) hqp ▸ hq.1)

/-- The number of basepoints when one of them is taken away. -/
theorem k_add_one_of_range_eq {p : D.Surface} (hw : p ∈ range D.w)
    (hws : range D.w \ {p} ⊆ f.source) (hEw : range E.w = f '' (range D.w \ {p})) :
    E.k + 1 = D.k := by
  have hn : ∀ F : PointedDiagram, (range F.w).ncard = F.k := fun F => by
    rw [← image_univ, ncard_image_of_injective _ F.w_injective, ncard_univ, Nat.card_fin]
  rw [← hn E, ← hn D, hEw, (f.injOn.mono hws).ncard_image,
    ncard_sdiff_singleton_add_one hw (finite_range _)]

/-- The indicator of a component without the lower circles is constant near the points off them. -/
theorem eventually_indicator_component (D : PointedDiagram) (p : D.Surface) :
    ∀ x ∉ circleSet D.lower, ∀ᶠ y in 𝓝 x,
      (connectedComponentIn (circleSet D.lower)ᶜ p).indicator (fun _ => (1 : ℤ)) y =
        (connectedComponentIn (circleSet D.lower)ᶜ p).indicator (fun _ => 1) x := fun x hx => by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  filter_upwards [(BP.PairData.isClosed_circleSet D).1.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hx)] with y hy
  exact indicator_connectedComponentIn_eq hy

/-- The end of a tube at a further point is not in the component of the basepoint at its other end
without the lower circles. -/
theorem IsTube.notMem_component (hf : IsTube f b ν) (h : IsCarried f) {m : Fin D.k}
    (hm : D.w m = b true 0) (hws : range D.w \ {b true 0} ⊆ f.source)
    (hEw : range E.w = f '' (range D.w \ {b true 0})) :
    b false 0 ∉ connectedComponentIn (circleSet D.lower)ᶜ (D.w m) := fun hC => by
  have hmid := hf.notMem_target 1
  have hmC := (D.w_mem_lowerComponent_iff m m).2 rfl
  obtain ⟨χ, hχf, hχ1, hχ'⟩ := exists_carried f (BP.PairData.isClosed_circleSet D).1
    h.lower.subset_source (eventually_indicator_component D _) (c := 1)
    (hf.eq_of_notMem_source fun c => by
      cases c
      exacts [indicator_of_mem hC _, hm ▸ indicator_of_mem hmC _])
  rw [← h.lower.circleSet_eq] at hχ'
  obtain ⟨j, hj, -⟩ := E.lower_component (ν (0, 1)) fun hn =>
    hmid (h.symm.lower.subset_source hn)
  obtain ⟨-, ⟨⟨i, rfl⟩, hib⟩, hij⟩ := hEw.le (mem_range_self j)
  have hi := hχf _ (hws ⟨⟨i, rfl⟩, hib⟩)
  rw [hij, BP.eq_of_mem_connectedComponentIn (fun p hp => hχ' p hp) hj, hχ1 _ hmid] at hi
  refine hib ((congrArg D.w ((D.w_mem_lowerComponent_iff m i).1 ?_)).trans hm)
  exact by_contra fun hn => one_ne_zero (hi.trans (indicator_of_notMem hn _))

end FurtherNotions.KnotFloer
