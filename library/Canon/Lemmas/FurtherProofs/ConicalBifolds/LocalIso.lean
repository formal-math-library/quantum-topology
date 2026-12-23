/-
Maps which are isomorphisms of bifolds near a point.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Local isomorphisms of bifolds

Near a point a map of manifolds is an isomorphism of two bifolds if it lifts to a local
diffeomorphism from a chart of the first one to a chart of the second one.  Then it lifts to any two
charts.  At free points these are the local diffeomorphisms of the manifolds.

## Main definition

* `InstantonWeb.BifoldAtlas.IsIsoAt`: maps that are isomorphisms of bifolds near a point.

## Main results

* `InstantonWeb.BifoldAtlas.IsIsoAt.exists_lift`: lifts to given charts.
* `InstantonWeb.BifoldAtlas.IsIsoAt.trans`, `InstantonWeb.BifoldAtlas.IsIsoAt.symm`,
  `InstantonWeb.BifoldAtlas.IsIsoAt.eventually`.
* `InstantonWeb.BifoldAtlas.isIsoAt_iff_of_notMem`: isomorphisms at free points.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace InstantonWeb.BifoldAtlas

variable {n : ℕ} {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace M''] [ChartedSpace H'' M''] {S : Set M} {S' : Set M'}
  {S'' : Set M''}

/-- Near the point `p` the map `h` is an isomorphism of the bifolds `A` and `A'`: it lifts to a
local diffeomorphism from a chart of `A` to one of `A'`. -/
def IsIsoAt (A : BifoldAtlas n I M S) (A' : BifoldAtlas n I' M' S') (h : M → M') (p : M) : Prop :=
  ∃ (i : A.Index) (j : A'.Index) (ψ : Coord n → Coord n), ∃ x ∈ A.domain i, A.chart i x = p ∧
    ψ x ∈ A'.domain j ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x ∧
      ∀ᶠ y in 𝓝 x, A'.chart j (ψ y) = h (A.chart i y)

variable {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I' M' S'} {A'' : BifoldAtlas n I'' M'' S''}
  {h h' : M → M'} {p : M}

/-- Changes of charts lift to local diffeomorphisms. -/
theorem exists_isLocalDiffeomorphAt {i j : A.Index} {x y : Coord n} (hx : x ∈ A.domain i)
    (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y) : ∃ ψ : Coord n → Coord n, ψ x = y ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x ∧
        ∀ᶠ r in 𝓝 x, A.chart j (ψ r) = A.chart i r := by
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy e
  refine ⟨ψ, hψx, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_, eventually_of_mem (hU.mem_nhds hxU) hc⟩
  · filter_upwards [hU.mem_nhds hxU] with r hr
    exact (hψ.contDiffAt (hU.mem_nhds hr)).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    have h1 := GaugeAnalysis.det_fderiv_lift_ne_zero ⟨hU, hUd, hm, hψ, hc⟩ hxU
    exact ((fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero h1).bijective

theorem continuousAt_chart {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    ContinuousAt (A.chart i) x :=
  (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)

/-- Charts are open. -/
theorem nhds_le_map {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    𝓝 (A.chart i x) ≤ map (A.chart i) (𝓝 x) := fun U hU => by
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem ((A.isOpen_domain i).mem_nhds hx) hU)
  exact mem_of_superset ((A.isOpen_image i V hVo fun y hy => (hV hy).1).mem_nhds ⟨x, hxV, rfl⟩)
    (image_subset_iff.2 fun y hy => (hV hy).2)

theorem eventually_isRegularPoint {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) :
    ∀ᶠ y in 𝓝 x, A.IsRegularPoint i y := by
  have h1 : ∀ s : Fin n → ℤˣ, Continuous (signAct s) := fun s => by
    unfold signAct; fun_prop
  have h2 : ∀ s : Fin n → ℤˣ, s ∈ signGroup (A.axes i) → s ≠ 1 → ∀ᶠ y in 𝓝 x, signAct s y ≠ y :=
    fun s hs h => (isOpen_ne_fun (h1 s) continuous_id).mem_nhds fun e => h (hx.2 s hs e)
  filter_upwards [(A.isOpen_domain i).mem_nhds hx.1,
    eventually_all.2 fun s => eventually_imp_distrib_left.2 fun hs =>
      eventually_imp_distrib_left.2 (h2 s hs)] with y h3 h4
  exact ⟨h3, fun s hs e => by_contra fun h => h4 s hs h e⟩

/-- Charts are local diffeomorphisms at free points. -/
theorem isLocalDiffeomorphAt_chart [CompleteSpace E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ (A.chart i) x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((eventually_isRegularPoint hx).mono fun y hy => A.contMDiffAt_chart i y hy.1 hy.2)
    (A.bijective_mfderiv i x hx.1 hx.2)

namespace IsIsoAt

/-- Isomorphisms lift to any two charts. -/
theorem exists_lift (hp : A.IsIsoAt A' h p) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (hxp : A.chart i x = p) {j : A'.Index} {y : Coord n} (hy : y ∈ A'.domain j)
    (hyp : A'.chart j y = h p) : ∃ ψ : Coord n → Coord n, ψ x = y ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x ∧
        ∀ᶠ r in 𝓝 x, A'.chart j (ψ r) = h (A.chart i r) := by
  obtain ⟨k, l, θ, z, hz, hzp, hθz, hθ, he⟩ := hp
  obtain ⟨α, hαx, hα, hαc⟩ := exists_isLocalDiffeomorphAt hx hz (hxp.trans hzp.symm)
  obtain ⟨β, hβθ, hβ, hβc⟩ := exists_isLocalDiffeomorphAt hθz hy
    (he.self_of_nhds.trans ((congrArg h hzp).trans hyp.symm))
  subst hαx
  refine ⟨β ∘ θ ∘ α, hβθ, (hα.comp (g := θ) _ _ hθ).comp (g := β) _ _ hβ, ?_⟩
  filter_upwards [hαc, hα.contMDiffAt.continuousAt.eventually he,
    (hα.comp (g := θ) _ _ hθ).contMDiffAt.continuousAt.eventually hβc] with r h1 h2 h3
  exact h3.trans (h2.trans (congrArg h h1))

variable (A) in
protected theorem refl (p : M) : A.IsIsoAt A id p := by
  obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
  exact ⟨i, i, id, x, hx, hxp, hx, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x,
    .of_forall fun _ => rfl⟩

theorem congr (hp : A.IsIsoAt A' h p) (e : h' =ᶠ[𝓝 p] h) : A.IsIsoAt A' h' p := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  refine ⟨i, j, ψ, x, hx, rfl, hψx, hψ, ?_⟩
  filter_upwards [hc, (continuousAt_chart hx).eventually e] with r h1 h2 using h1.trans h2.symm

protected theorem trans {g : M' → M''} (hp : A.IsIsoAt A' h p) (hg : A'.IsIsoAt A'' g (h p)) :
    A.IsIsoAt A'' (g ∘ h) p := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  obtain ⟨k, z, hz, hzg⟩ := A''.exists_chart (g (h (A.chart i x)))
  obtain ⟨θ, rfl, hθ, hθc⟩ := hg.exists_lift hψx hc.self_of_nhds hz hzg
  refine ⟨i, k, θ ∘ ψ, x, hx, rfl, hz, hψ.comp (g := θ) _ _ hθ, ?_⟩
  filter_upwards [hc, hψ.contMDiffAt.continuousAt.eventually hθc] with r h1 h2
  exact h2.trans (congrArg g h1)

/-- A left inverse of an isomorphism is one. -/
protected theorem symm {g : M' → M} (hp : A.IsIsoAt A' h p) (e : ∀ᶠ q in 𝓝 p, g (h q) = q) :
    A'.IsIsoAt A g (h p) := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  have hl : hψ.localInverse (ψ x) = x := hψ.localInverse_left_inv hψ.localInverse_mem_target
  refine ⟨j, i, hψ.localInverse, ψ x, hψx, hc.self_of_nhds, by rwa [hl],
    hψ.localInverse_isLocalDiffeomorphAt, ?_⟩
  have h1 : Tendsto hψ.localInverse (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ContinuousAt, hl] using hψ.localInverse_contMDiffAt.continuousAt
  have h2 : ∀ᶠ r in 𝓝 (ψ x), ψ (hψ.localInverse r) = r := hψ.localInverse_eventuallyEq_right
  filter_upwards [h1.eventually hc, h2, h1.eventually ((continuousAt_chart hx).eventually e)]
    with r h3 h4 h5
  rw [← h5, ← h3, h4]

/-- An isomorphism near a point is one near all points close to it. -/
theorem eventually (hp : A.IsIsoAt A' h p) : ∀ᶠ q in 𝓝 p, A.IsIsoAt A' h q := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  have h1 : ∀ᶠ r in 𝓝 x, IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ r := by
    obtain ⟨Φ, hΦ, e⟩ := hψ
    filter_upwards [Φ.open_source.mem_nhds hΦ] with r hr using ⟨Φ, hr, e⟩
  refine nhds_le_map hx (mem_map.2 ?_)
  filter_upwards [(A.isOpen_domain i).mem_nhds hx, h1, hc.eventually_nhds,
    hψ.contMDiffAt.continuousAt.eventually ((A'.isOpen_domain j).mem_nhds hψx)] with r h2 h3 h4 h5
  exact ⟨i, j, ψ, r, h2, rfl, h5, h3, h4⟩

end IsIsoAt

/-- At free points the isomorphisms are the local diffeomorphisms of the manifolds. -/
theorem isIsoAt_iff_of_notMem [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompleteSpace E'] [IsManifold I' ∞ M'] [BoundarylessManifold I' M'] (hp : p ∉ S)
    (hhp : h p ∉ S') : A.IsIsoAt A' h p ↔ IsLocalDiffeomorphAt I I' ∞ h p := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨j, y, hy, hyp⟩ := A'.exists_chart (h (A.chart i x))
  have h1 := isLocalDiffeomorphAt_chart ⟨hx, not_not.1 (mt (A.chart_mem_iff i x hx).2 hp)⟩
  have h2 := isLocalDiffeomorphAt_chart
    ⟨hy, not_not.1 (mt (A'.chart_mem_iff j y hy).2 (hyp ▸ hhp))⟩
  have h3 : h1.localInverse (A.chart i x) = x := h1.localInverse_left_inv h1.localInverse_mem_target
  have h4 : h2.localInverse (A'.chart j y) = y :=
    h2.localInverse_left_inv h2.localInverse_mem_target
  constructor
  · intro hi
    obtain ⟨ψ, rfl, hψ, hc⟩ := hi.exists_lift hx rfl hy hyp
    have h5 := h1.localInverse_isLocalDiffeomorphAt
    rw [← h3] at h2 hψ
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((h5.comp (g := ψ) _ _ hψ).comp (g := A'.chart j) _ _ h2) ?_
    have h6 : Tendsto h1.localInverse (𝓝 (A.chart i x)) (𝓝 x) := by
      simpa only [ContinuousAt, h3] using h5.contMDiffAt.continuousAt
    filter_upwards [h6.eventually hc, h1.localInverse_eventuallyEq_right] with q h7 h8
    exact h7.trans (congrArg h h8)
  · intro hl
    have h5 := h1.comp (g := h) _ _ hl
    have h6 : IsLocalDiffeomorphAt I' 𝓘(ℝ, Coord n) ∞ h2.localInverse (h (A.chart i x)) :=
      hyp ▸ h2.localInverse_isLocalDiffeomorphAt
    refine ⟨i, j, h2.localInverse ∘ h ∘ A.chart i, x, hx, rfl, ?_,
      h5.comp (g := h2.localInverse) _ _ h6, ?_⟩
    · rwa [Function.comp_apply, Function.comp_apply, ← hyp, h4]
    · have h7 := h2.localInverse_eventuallyEq_right
      rw [hyp] at h7
      exact h5.contMDiffAt.continuousAt.eventually h7

end InstantonWeb.BifoldAtlas
