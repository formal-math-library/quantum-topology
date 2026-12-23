/-
The surface of the complex points of a curve is unique.
-/
import Canon.Lemmas.GromovWitten.PointSurface.Morphisms
import Canon.Lemmas.GromovWitten.PointSurface.RegularFunctions

/-!
# The surface is determined by the curve

Let two nodal Riemann surfaces be surfaces of the complex points of the same curve.  The map between
the normalisations that is the identity on the points of the curve has a limit at each point, since
meromorphic functions have limits and take different values at different points, and the limits are
an isomorphism.

## Main results

* `GromovWitten.IsPointSurface.exists_biholomorph`: two surfaces of the points of a curve are
  isomorphic over these points.
-/

open CategoryTheory AlgebraicGeometry Function Set Filter Topology StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions.SchemePoints (pointsIn)
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- The limits of a map at all points depend continuously on the point. -/
theorem continuous_of_tendsto_nhdsNE {A Y : Type*} [TopologicalSpace A] [T1Space A]
    [TopologicalSpace Y] [RegularSpace Y] [∀ x : A, (𝓝[≠] x).NeBot] {f g : A → Y}
    (h : ∀ x, Tendsto f (𝓝[≠] x) (𝓝 (g x))) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x =>
    (closed_nhds_basis (g x)).tendsto_right_iff.2 fun V hV => ?_
  filter_upwards [eventually_nhds_nhdsWithin.2 ((h x).eventually hV.1)] with y hy
  refine hV.2.mem_of_tendsto (h y) (hy.filter_mono ?_)
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  · rw [isOpen_compl_singleton.nhdsWithin_eq hyx]
    exact nhdsWithin_le_nhds

section Functions

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- A meromorphic function has a limit at each point or tends to infinity there. -/
theorem tendsto_or_tendsto_cobounded {F : S → ℂ} {x : S} (hF : RiemannSurface.MeromorphicAt F x) :
    (∃ c, Tendsto F (𝓝[≠] x) (𝓝 c)) ∨ Tendsto F (𝓝[≠] x) (Bornology.cobounded ℂ) := by
  have ht := tendsto_chartAt_punctured x
  have he : (F ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x =ᶠ[𝓝[≠] x] F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds
      (mem_chart_source ℂ x))] with y hy using congrArg F ((chartAt ℂ x).left_inv hy)
  rcases le_or_gt 0 (RiemannSurface.order F x) with h | h
  · obtain ⟨c, hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hF).2 h
    exact .inl ⟨c, (hc.comp ht).congr' he⟩
  · exact .inr (((tendsto_cobounded_iff_meromorphicOrderAt_neg hF).2 h |>.comp ht).congr' he)

/-- A function that is continuous and meromorphic at a point is analytic in the chart there. -/
theorem analyticAt_comp_symm_of_continuousAt {F : S → ℂ} {x : S}
    (hF : RiemannSurface.MeromorphicAt F x) (hc : ContinuousAt F x) :
    AnalyticAt ℂ (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  _root_.MeromorphicAt.analyticAt hF (ContinuousAt.comp_of_eq hc
    ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x))
    ((chartAt ℂ x).left_inv (mem_chart_source ℂ x)))

/-- A continuous map is holomorphic if its composite with a coordinate is meromorphic. -/
theorem mdifferentiableAt_of_meromorphicAt_comp {T : S → S'} {F : S' → ℂ} {x : S}
    (hT : ContinuousAt T x) (hF : RiemannSurface.MeromorphicAt F (T x))
    (hFc : ContinuousAt F (T x))
    (h1 : RiemannSurface.order (fun y => F y - F (T x)) (T x) = ((1 : ℤ) : WithTop ℤ))
    (h : RiemannSurface.MeromorphicAt (F ∘ T) x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) T x := by
  have hy := mem_chart_source ℂ (T x)
  have hu := analyticAt_comp_symm_of_continuousAt hF hFc
  have hs := hu.hasStrictDerivAt
  have hu' := deriv_comp_symm_ne_zero (IsManifold.chart_mem_maximalAtlas (T x)) hy hu h1
  have hk := mdifferentiableAt_iff_differentiableAt.2
    (hs.to_localInverse hu').hasDerivAt.differentiableAt
  have hFT := mdifferentiableAt_of_comp_symm
    (analyticAt_comp_symm_of_continuousAt h (hFc.comp hT)).differentiableAt
  have hψ := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (T x))
    (mem_chart_target ℂ (T x))
  have hl := hs.eventually_left_inverse hu'
  have hFy : (F ∘ (chartAt ℂ (T x)).symm) (chartAt ℂ (T x) (T x)) = F (T x) :=
    congrArg F ((chartAt ℂ (T x)).left_inv hy)
  refine (hψ.comp_of_eq x (hk.comp_of_eq x hFT hFy.symm) ?_).congr_of_eventuallyEq ?_
  · exact (congrArg _ hFy.symm).trans hl.self_of_nhds
  · filter_upwards [hT.eventually ((chartAt ℂ (T x)).open_source.mem_nhds hy),
      (((chartAt ℂ (T x)).continuousAt hy).comp hT).eventually hl] with z hz hlz
    have h2 := congrArg (chartAt ℂ (T x)).symm hlz
    simp only [comp_apply, (chartAt ℂ (T x)).left_inv hz] at h2 ⊢
    exact h2.symm

end Functions

namespace IsPointSurface

variable {n n' : ℕ} {N : NodalCurve n} {N' : NodalCurve n'} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {q' : N'.carrier → analyticPoints X}

/-- The nodes are the pairs of different points over a point of the curve. -/
theorem mk_mem_nodePairs_iff (h : IsPointSurface N q) {x y : N.carrier} :
    s(x, y) ∈ N.nodePairs ↔ x ≠ y ∧ q x = q y := by
  refine ⟨fun hk => ⟨?_, h.apply_eq_iff.2 (.inr hk)⟩,
    fun hxy => (h.apply_eq_iff.1 hxy.2).resolve_left hxy.1⟩
  rintro rfl
  obtain ⟨k, hk⟩ := hk
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
  all_goals exact N.node_fst_ne_snd k (h1.trans h2.symm)

/-- Only the branches of the nodes are identified. -/
theorem eq_of_notMem (h : IsPointSurface N q) {x y : N.carrier} (hx : q x ∉ q '' N.branchSet)
    (hxy : q x = q y) : x = y :=
  (h.apply_eq_iff.1 hxy).resolve_right fun hk =>
    hx (mem_image_of_mem q (mem_branchSet_of_mem_nodePairs hk).1)

/-- Next to a point no point of the normalisation lies over finitely many points of the curve. -/
theorem eventually_notMem (h : IsPointSurface N q) {B : Set (analyticPoints X)} (hB : B.Finite)
    (x₀ : N.carrier) : ∀ᶠ x in 𝓝[≠] x₀, q x ∉ B :=
  (hB.preimage' fun p _ => h.finite_fibre p).eventually_cofinite_notMem.filter_mono
    (nhdsNE_le_cofinite x₀)

variable [LocallyOfFiniteType X.hom]

/-- A meromorphic function on a surface of the points of a curve that is regular off finitely many
points of the curve gives a meromorphic function on every other surface of these points. -/
theorem exists_function_of_function (h : IsPointSurface N q) (h' : IsPointSurface N' q')
    {B : Set (analyticPoints X)} (hB : B.Finite) {F : N.carrier → ℂ}
    (hF : RiemannSurface.MeromorphicOn F univ)
    (hd : ∀ x, q x ∉ B → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hn : ∀ x y, q x ∉ B → q x = q y → F x = F y) :
    ∃ G : N'.carrier → ℂ, RiemannSurface.MeromorphicOn G univ ∧
      ∀ x y, q x = q' y → q x ∉ B → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y ∧ G y = F x := by
  obtain ⟨U, hU⟩ := exists_pointsIn_eq_compl hB
  obtain ⟨s, hs⟩ := h.exists_section (U := U) hF (fun x hx => hd x (hU ▸ hx : _ ∈ Bᶜ))
    fun x y hx => hn x y (hU ▸ hx : _ ∈ Bᶜ)
  obtain ⟨G, hG, hGs⟩ := h'.exists_function s
  refine ⟨G, hG, fun x y hxy hx => ?_⟩
  have hxU : q x ∈ pointsIn U := hU ▸ hx
  have h1 := hGs y (hxy ▸ hxU)
  exact ⟨h1.1, h1.2.trans ((congrArg (evalOrZero s) hxy.symm).trans (hs x hxU).symm)⟩

/-- A meromorphic function on a surface of the points of a curve is meromorphic on every other. -/
theorem exists_comp_eventuallyEq (h : IsPointSurface N q) (h' : IsPointSurface N' q')
    {F : N'.carrier → ℂ} (hF : RiemannSurface.MeromorphicOn F univ)
    (hfin : {y | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y}.Finite) {T : N.carrier → N'.carrier}
    (hT : ∀ x, q' (T x) = q x) :
    ∃ G : N.carrier → ℂ, RiemannSurface.MeromorphicOn G univ ∧ ∀ x₀, F ∘ T =ᶠ[𝓝[≠] x₀] G := by
  have hB := (hfin.image q').union ((finite_range N'.branch).image q')
  obtain ⟨G, hG, hGF⟩ := h'.exists_function_of_function h hB hF
    (fun z hz => by_contra fun hz' => hz (.inl ⟨z, hz', rfl⟩))
    fun z z' hz hzz => congrArg F (h'.eq_of_notMem (fun hz' => hz (.inr hz')) hzz)
  refine ⟨G, hG, fun x₀ => ?_⟩
  filter_upwards [h.eventually_notMem hB x₀] with x hx
  exact (hGF (T x) x (hT x) (hT x ▸ hx)).2.symm

/-- A map over the points of the curve has a limit at each point. -/
theorem exists_tendsto (h : IsPointSurface N q) (h' : IsPointSurface N' q')
    {T : N.carrier → N'.carrier} (hT : ∀ x, q' (T x) = q x) (x₀ : N.carrier) :
    ∃ y, Tendsto T (𝓝[≠] x₀) (𝓝 y) := by
  classical
  have := (tendsto_chartAt_symm_punctured x₀).neBot
  obtain ⟨y, hy : MapClusterPt y _ _⟩ := exists_clusterPt_of_compactSpace (map T (𝓝[≠] x₀))
  refine ⟨y, tendsto_nhds_of_unique_mapClusterPt fun y' hy' => by_contra fun hne => ?_⟩
  obtain ⟨F, hF, hfin, hFv, -⟩ := exists_meromorphicOn_apply_eq {y, y'}
    fun z => if z = y then 1 else 0
  obtain ⟨hFy, h1⟩ := hFv y (by simp)
  obtain ⟨hFy', h0⟩ := hFv y' (by simp)
  obtain ⟨G, hG, he⟩ := h.exists_comp_eventuallyEq h' hF hfin hT
  have hc := hy.continuousAt_comp hFy.continuousAt
  have hc' := hy'.continuousAt_comp hFy'.continuousAt
  rw [h1, if_pos rfl] at hc
  rw [h0, if_neg hne] at hc'
  rcases tendsto_or_tendsto_cobounded (hG x₀ trivial) with ⟨c, hG0⟩ | hG0
  · have h2 := hG0.congr' (he x₀).symm
    exact one_ne_zero ((eq_of_nhds_neBot (ClusterPt.mono hc h2)).trans
      (eq_of_nhds_neBot (ClusterPt.mono hc' h2)).symm)
  · exact NeBot.ne (ClusterPt.mono hc (hG0.congr' (he x₀).symm))
      (Metric.disjoint_nhds_cobounded _).eq_bot

/-- The limits lie over the same points of the curve. -/
theorem apply_eq_of_tendsto (h : IsPointSurface N q) (h' : IsPointSurface N' q')
    {T : N.carrier → N'.carrier} (hT : ∀ x, q' (T x) = q x) {x₀ : N.carrier} {y₀ : N'.carrier}
    (hy : Tendsto T (𝓝[≠] x₀) (𝓝 y₀)) : q' y₀ = q x₀ := by
  classical
  have := (tendsto_chartAt_symm_punctured x₀).neBot
  by_contra hne
  have hA := (toFinite {q x₀, q' y₀}).preimage' fun p _ => h.finite_fibre p
  obtain ⟨F, hF, hfin, hFv, -⟩ := exists_meromorphicOn_apply_eq hA.toFinset
    fun z => if q z = q' y₀ then 1 else 0
  simp only [Finite.mem_toFinset, mem_preimage] at hFv
  let B := (q '' {z | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z} ∪ q '' N.branchSet) \ {q x₀, q' y₀}
  have hB : B.Finite := ((hfin.image q).union ((finite_range N.branch).image q)).sdiff
  have hd (z) (hz : q z ∉ B) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z := by_contra fun hz' =>
    hz ⟨.inl ⟨z, hz', rfl⟩, fun hzA => hz' (hFv z hzA).1⟩
  have hn (z z') (hz : q z ∉ B) (hzz : q z = q z') : F z = F z' := by
    by_cases hzA : q z ∈ ({q x₀, q' y₀} : Set _)
    · rw [(hFv z hzA).2, (hFv z' (hzz ▸ hzA)).2, hzz]
    · exact congrArg F (h.eq_of_notMem (fun hz' => hz ⟨.inr hz', hzA⟩) hzz)
  obtain ⟨G, hG, hGF⟩ := h.exists_function_of_function h' hB hF hd hn
  obtain ⟨x₁, hx₁⟩ := h.surjective (q' y₀)
  obtain ⟨hGd, hG1⟩ := hGF x₁ y₀ hx₁ fun hB => hB.2 (.inr hx₁)
  rw [(hFv x₁ (.inr hx₁)).2, if_pos hx₁] at hG1
  obtain ⟨hFd, hF0⟩ := hFv x₀ (.inl rfl)
  rw [if_neg (Ne.symm hne)] at hF0
  have he : G ∘ T =ᶠ[𝓝[≠] x₀] F := by
    filter_upwards [h.eventually_notMem hB x₀] with x hx using (hGF x (T x) (hT x).symm hx).2
  have h1 := (hGd.continuousAt.tendsto.comp hy).congr' he
  have h2 := hFd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x₀}ᶜ))
  exact one_ne_zero (hG1.symm.trans ((tendsto_nhds_unique h1 h2).trans hF0))

/-- The limits are a holomorphic map. -/
theorem mdifferentiable_of_tendsto (h : IsPointSurface N q) (h' : IsPointSurface N' q')
    {T T' : N.carrier → N'.carrier} (hT : ∀ x, q' (T x) = q x)
    (hT' : ∀ x, Tendsto T (𝓝[≠] x) (𝓝 (T' x))) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T' := by
  have := fun x : N.carrier => (tendsto_chartAt_symm_punctured x).neBot
  have hc : Continuous T' := continuous_of_tendsto_nhdsNE hT'
  intro x
  obtain ⟨F, hF, h1, -, -, hd⟩ := exists_meromorphicOn_order_eq (S := N'.carrier) finite_empty
    (notMem_empty (T' x)) 1 0
  have hdx := hd (T' x) (h1 ▸ by norm_num)
  have h0 : F (T' x) = 0 := (hF.order_pos_iff hdx).1 (h1 ▸ by norm_num)
  obtain ⟨G, hG, he⟩ := h.exists_comp_eventuallyEq h' hF
    (hF.finite_setOf_order_neg.subset fun y hy => not_le.1 fun h => hy (hd y h))
    fun x => h.apply_eq_of_tendsto h' hT (hT' x)
  refine mdifferentiableAt_of_meromorphicAt_comp hc.continuousAt (hF _ trivial) hdx.continuousAt
    (by simpa only [h0, sub_zero] using h1) ?_
  exact _root_.MeromorphicAt.congr (hG x trivial)
    ((tendsto_chartAt_symm_punctured x).eventually (he x).symm)

/-- Any two surfaces of the points of a curve are related by a holomorphic map. -/
theorem exists_lift (h : IsPointSurface N q) (h' : IsPointSurface N' q') :
    ∃ T : N.carrier → N'.carrier, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T ∧ ∀ x, q' (T x) = q x := by
  have hT (x) : q' (surjInv h'.surjective (q x)) = q x := surjInv_eq h'.surjective (q x)
  choose T' hT' using fun x => h.exists_tendsto h' hT x
  exact ⟨T', h.mdifferentiable_of_tendsto h' hT hT', fun x => h.apply_eq_of_tendsto h' hT (hT' x)⟩

omit [LocallyOfFiniteType X.hom] in
/-- A continuous map over the points of the curve is the identity. -/
theorem eq_id_of_continuous (h : IsPointSurface N q) {T : N.carrier → N.carrier}
    (hc : Continuous T) (hT : ∀ x, q (T x) = q x) (x : N.carrier) : T x = x := by
  have := (tendsto_chartAt_symm_punctured x).neBot
  refine tendsto_nhds_unique ((hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [h.eventually_notMem ((finite_range N.branch).image q) x] with y hy
  exact h.eq_of_notMem hy (hT y).symm

/-- **The surface is determined by the curve**: the normalisations of two nodal Riemann surfaces of
the complex points of a curve are isomorphic over these points, and the nodes correspond. -/
theorem exists_biholomorph (h : IsPointSurface N q) (h' : IsPointSurface N' q') :
    ∃ e : RiemannSurface.Biholomorph N.carrier N'.carrier,
      Sym2.map e.toEquiv '' N.nodePairs = N'.nodePairs ∧ ∀ x, q' (e.toEquiv x) = q x := by
  obtain ⟨T, hT, hqT⟩ := h.exists_lift h'
  obtain ⟨T', hT', hqT'⟩ := h'.exists_lift h
  let e : N.carrier ≃ N'.carrier :=
    { toFun := T
      invFun := T'
      left_inv := h.eq_id_of_continuous (hT'.continuous.comp hT.continuous)
        fun x => (hqT' (T x)).trans (hqT x)
      right_inv := h'.eq_id_of_continuous (hT.continuous.comp hT'.continuous)
        fun y => (hqT (T' y)).trans (hqT' y) }
  refine ⟨⟨e, hT, hT'⟩, ?_, hqT⟩
  have hl : LeftInverse (Sym2.map e.symm) (Sym2.map e) := fun p => by simp [Sym2.map_map]
  have hr : RightInverse (Sym2.map e.symm) (Sym2.map e) := fun p => by simp [Sym2.map_map]
  rw [image_eq_preimage_of_inverse hl hr]
  refine Set.ext fun p => p.ind fun y y' => ?_
  rw [mem_preimage, Sym2.map_mk, h.mk_mem_nodePairs_iff, h'.mk_mem_nodePairs_iff,
    e.symm.injective.ne_iff]
  exact and_congr_right' (by rw [← hqT', ← hqT']; rfl)

end IsPointSurface

end GromovWitten
