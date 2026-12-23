import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartModel
import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.ReducedManifold
import Mathlib.Analysis.Complex.AbsMax

/-!
# Harmonic spinors on closed surfaces

The harmonic spinors on a closed super Euclidean surface over a point are parallel, which means that
their coefficients in the charts are locally constant.  They are a vector space of finite dimension.
The same is true of harmonic spinors that vanish outside a compact set.

## Main results

* `FurtherTheory.eventually_hasCoefficient`: such harmonic spinors are parallel.
* `FurtherTheory.finiteDimensional_of_isCompact`: the dimension is finite.
* `FurtherTheory.finiteDimensional_harmonicSpinors`: closed surfaces.
-/

open TopologicalSpace Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

variable {M S : CSManifold.{0}} {p : Hom M S} {c : PlaneChart M} {x : M.space}

theorem PlaneChart.IsOpenEmbedding.restrict_θ_ne_zero (hc : c.IsOpenEmbedding p)
    {W : Opens M.space} (h : W ≤ c.domain) (hx : x ∈ W) : M.restrict h c.coords.θ ≠ 0 := by
  have hc' := hc
  obtain ⟨O, -, hO, hu⟩ := hc
  obtain ⟨w, hw, hwO⟩ := hO x (h hx)
  obtain ⟨f, hf, -⟩ := exists_const (superPoint 1) (p x)
  let m : PlanePoint (superPoint 1) ⊤ :=
    { z := algebraMap ℂ _ w
      zbar := algebraMap ℂ _ (starRingEnd ℂ w)
      θ := oddCoord 0
      parity_z := ComplexSuperalgebra.parity_algebraMap _ _
      parity_zbar := ComplexSuperalgebra.parity_algebraMap _ _
      parity_θ := parity_oddCoord 0
      conj := fun t ht => ⟨w, hasValue_algebraMap _ ht _, hasValue_algebraMap _ ht _⟩ }
  obtain ⟨g, ⟨hg, hgp, hgm⟩, -⟩ := hu (superPoint 1) f m fun t =>
    ⟨w, hasValue_algebraMap (superPoint 1) (U := ⊤) trivial w, (hf t).symm ▸ hwO⟩
  have hgW : ∀ t, g t ∈ W := fun t => by
    have e : p (g t) = p x := (congrArg (fun k : Hom _ S => k t) hgp).trans (hf t)
    have hz := (pullback_eq_restrict_iff c.coords g hg m).1 hgm
    obtain ⟨v, hv⟩ := exists_hasValue (hg t) c.coords.z
    have hm : (superPoint 1).HasValue m.z t w := hasValue_algebraMap _ (U := ⊤) trivial w
    rw [← hz.1] at hm
    have hvw := HasValue.unique (U := ⊤) trivial
      ((hv.pullback g).restrict (top_le_comap hg) trivial)
      hm
    exact hc'.eq_of_hasValue (hg t) (h hx) e (hvw ▸ hv) hw ▸ hx
  intro h0
  refine oddCoord_ne_zero (p := 0) (W := ⊤) ⟨0, trivial⟩ (0 : Fin 1) ?_
  have hz := ((pullback_eq_restrict_iff c.coords g hg m).1 hgm).2.2
  exact hz.symm.trans ((Hom.onOpen_restrict' h hgW _).symm.trans ((congrArg _ h0).trans
    (map_zero _)))

/-- The coefficient of a spinor at a point of a chart is unique. -/
theorem CSManifold.HasCoefficient.unique (hc : c.IsOpenEmbedding p) {U : Opens M.space}
    {a : M.functions U} {v w : ℂ} (h : HasCoefficient a c.coords.θ x v)
    (h' : HasCoefficient a c.coords.θ x w) : v = w := by
  obtain ⟨W, k, k', f, hxW, hf, e⟩ := h
  obtain ⟨W', l, l', g, hxW', hg, e'⟩ := h'
  by_contra hne
  have hx : x ∈ W ⊓ W' := ⟨hxW, hxW'⟩
  obtain ⟨V, hV, hxV, hu⟩ := (hf.restrict inf_le_left hx).sub hx (hg.restrict inf_le_right hx) 0
    (sub_ne_zero.2 hne).symm
  refine hc.restrict_θ_ne_zero (hV.trans (inf_le_left.trans k')) hxV ((hu.mul_right_eq_zero).1 ?_)
  have e₁ := congrArg (M.restrict (hV.trans inf_le_left)) e
  have e₂ := congrArg (M.restrict (hV.trans inf_le_right)) e'
  rw [map_mul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
  rw [map_zero, sub_zero, map_sub, sub_mul, M.restrict_restrict, M.restrict_restrict, ← e₁, ← e₂,
    sub_self]

section Closed

variable {Y : EuclideanFamily S} {a : Y.total.functions ⊤}

/-- In a chart a harmonic spinor has an antiholomorphic coefficient. -/
theorem exists_antiholomorphic (ha : a ∈ harmonicSpinors Y ⊤) {c : PlaneChart Y.total}
    (hc : c ∈ Y.atlas) (x : c.domain) : ∃ f : ℂ → ℂ, ∀ᶠ y in 𝓝 x,
      HasCoefficient a c.coords.θ y.1 (f (c.position Y.proj y).2) ∧
        ContinuousAt f (c.position Y.proj y).2 ∧
          DifferentiableAt ℂ (fun w => starRingEnd ℂ (f w)) (c.position Y.proj y).2 := by
  obtain ⟨f, hf⟩ := ha.2 c hc x x.2 trivial
  refine ⟨f, (continuous_subtype_val.continuousAt.eventually hf).mono ?_⟩
  rintro y ⟨w, L, hw, hfw, hL, hD⟩
  rw [c.position_eq y hw]
  exact ⟨hfw, hL.continuousAt, (dirac_eq_zero_iff hL).1 hD⟩

/-- The norm of a harmonic spinor at the points of a surface. -/
theorem exists_continuous_norm (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    (ha : a ∈ harmonicSpinors Y ⊤) : ∃ N : Y.total.space → ℝ, Continuous N ∧ (∀ x, 0 ≤ N x) ∧
      ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, ∀ w, HasCoefficient a c.coords.θ x w → ‖w‖ = N x := by
  choose C hC hx using Y.exists_chart
  have hf x := ha.2 (C x) (hC x) x (hx x) trivial
  have hn : ∀ x, ∃ w, HasCoefficient a (C x).coords.θ x w := fun x => by
    obtain ⟨f, hf⟩ := hf x
    obtain ⟨w, L, -, h, -⟩ := hf.self_of_nhds
    exact ⟨_, h⟩
  choose n hn using hn
  have key : ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, ∀ w, HasCoefficient a c.coords.θ x w → ‖w‖ = ‖n x‖ := by
    intro c hc x hxc w hw
    obtain ⟨b, v, h⟩ := (Y.isometricAt c hc (C x) (hC x) x hxc (hx x)).exists_turn_coefficient h₀ h₁
    rw [(hn x).unique (Y.isOpenEmbedding (C x) (hC x)) (h.self_of_nhds.2 a w hw), norm_mul,
      Circle.norm_coe, one_mul]
  refine ⟨fun x => ‖n x‖, continuous_iff_continuousAt.2 fun x => ?_, fun x => norm_nonneg _, key⟩
  obtain ⟨f, hf⟩ := exists_antiholomorphic ha (hC x) ⟨x, hx x⟩
  refine ((C x).domain.isOpenEmbedding'.continuousAt_iff (x := ⟨x, hx x⟩)).1 ?_
  have hz : ContinuousAt (fun y => ((C x).position Y.proj y).2) ⟨x, hx x⟩ :=
    (Y.isOpenEmbedding (C x) (hC x)).isOpenEmbedding_position.continuous.snd.continuousAt
  refine (ContinuousAt.comp (f := fun y => ((C x).position Y.proj y).2)
    (g := fun w => ‖f w‖) hf.self_of_nhds.2.1.norm hz).congr ?_
  filter_upwards [hf] with y hy
  exact key _ (hC x) _ y.2 _ hy.1

/-- Where the norm of a harmonic spinor has a local maximum, the spinor is parallel. -/
theorem eventually_hasCoefficient_of_isLocalMax (ha : a ∈ harmonicSpinors Y ⊤)
    {N : Y.total.space → ℝ}
    (hN : ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, ∀ w, HasCoefficient a c.coords.θ x w → ‖w‖ = N x)
    {x : Y.total.space} (hx : IsLocalMax N x) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas)
    (hxc : x ∈ c.domain) : ∃ w, ∀ᶠ y in 𝓝 x, HasCoefficient a c.coords.θ y w := by
  obtain ⟨f, hf⟩ := exists_antiholomorphic ha hc ⟨x, hxc⟩
  have he := (Y.isOpenEmbedding c hc).isOpenEmbedding_position
  obtain ⟨s, z, hs⟩ : ∃ s z, c.position Y.proj ⟨x, hxc⟩ = (s, z) := ⟨_, _, rfl⟩
  have h₁ : ∀ᶠ q in 𝓝 (s, z), DifferentiableAt ℂ (fun w => starRingEnd ℂ (f w)) q.2 ∧
      ‖f q.2‖ ≤ ‖f z‖ := by
    rw [← hs, ← he.map_nhds_eq, eventually_map]
    filter_upwards [hf, continuous_subtype_val.continuousAt.eventually hx] with y hy hyx
    refine ⟨hy.2.2, ?_⟩
    have h := hf.self_of_nhds.1
    rw [hs] at h
    rw [hN c hc _ y.2 _ hy.1, hN c hc x hxc _ h]
    exact hyx
  have h₂ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w => starRingEnd ℂ (f w)) w ∧ ‖f w‖ ≤ ‖f z‖ :=
    (Continuous.prodMk_right s).continuousAt.eventually h₁
  have h₃ := Complex.eventually_eq_of_isLocalMax_norm (h₂.mono fun _ h => h.1)
    (h₂.mono fun w h => by
    simpa only [Function.comp_apply, RCLike.norm_conj] using h.2)
  refine ⟨f z, ?_⟩
  rw [← c.domain.isOpenEmbedding'.map_nhds_eq ⟨x, hxc⟩, eventually_map]
  have hz := (he.continuous.snd.continuousAt (x := ⟨x, hxc⟩)).tendsto
  rw [hs] at hz
  filter_upwards [hf, hz.eventually h₃] with y hy hyz
  exact (starRingEnd ℂ).injective hyz ▸ hy.1

variable {K : Set Y.total.space}

/-- Harmonic spinors that vanish outside a compact set are parallel: their coefficients are locally
constant. -/
theorem eventually_hasCoefficient (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    (ha : a ∈ harmonicSpinors Y ⊤) (hK : IsCompact K)
    (haK : ∀ y ∉ K, ∃ W : Opens Y.total.space, y ∈ W ∧ Y.total.restrict (le_top : W ≤ ⊤) a = 0)
    {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {x : Y.total.space} (hx : x ∈ c.domain) :
    ∃ w, ∀ᶠ y in 𝓝 x, HasCoefficient a c.coords.θ y w := by
  let := Y.total.chartedSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin Y.total.evenDim)) Y.total.space
  obtain ⟨N, hNc, hN₀, hN⟩ := exists_continuous_norm h₀ h₁ ha
  have hNK : ∀ y ∉ K, N y = 0 := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
    obtain ⟨V, hyV, h0⟩ := haK y hy
    obtain ⟨W, h, h', f, hyW, hf, e⟩ := hasCoefficient_zero c.coords.θ hyV hyc
    rw [← h0, Y.total.restrict_restrict] at e
    exact (hN c hc y hyc 0 ⟨W, _, h', f, hyW, hf, e⟩).symm.trans norm_zero
  obtain ⟨x₁, hx₁, hmax⟩ : ∃ x₁ ∈ connectedComponent x, IsMaxOn N (connectedComponent x) x₁ := by
    by_cases h : ∃ y ∈ connectedComponent x, y ∈ K
    · obtain ⟨x₁, hx₁, hmax⟩ := (hK.inter_left isClosed_connectedComponent).exists_isMaxOn h
        hNc.continuousOn
      refine ⟨x₁, hx₁.1, fun y hy => ?_⟩
      by_cases hyK : y ∈ K
      · exact hmax ⟨hy, hyK⟩
      · exact (hNK y hyK).trans_le (hN₀ x₁)
    · push Not at h
      exact ⟨x, mem_connectedComponent, fun y hy => (hNK y (h y hy)).trans_le (hN₀ x)⟩
  let A := connectedComponent x ∩ N ⁻¹' {N x₁}
  have hA : ∀ y ∈ A, IsLocalMax N y := fun y hy => by
    filter_upwards [isOpen_connectedComponent.mem_nhds hy.1] with y' hy'
    exact (hmax hy').trans hy.2.ge
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨c', hc', hyc⟩ := Y.exists_chart y
    obtain ⟨w, hw⟩ := eventually_hasCoefficient_of_isLocalMax ha hN (hA y hy) hc' hyc
    filter_upwards [isOpen_connectedComponent.mem_nhds hy.1, hw, c'.domain.2.mem_nhds hyc]
      with y' hy' hw' hyc'
    exact ⟨hy', (hN c' hc' y' hyc' w hw').symm.trans
      ((hN c' hc' y hyc w hw.self_of_nhds).trans hy.2)⟩
  have hAc : IsClopen A :=
    ⟨isClosed_connectedComponent.inter (isClosed_singleton.preimage hNc), hAo⟩
  have hx' := hAc.connectedComponent_subset ⟨hx₁, rfl⟩
  rw [← connectedComponent_eq hx₁] at hx'
  exact eventually_hasCoefficient_of_isLocalMax ha hN (hA x (hx' mem_connectedComponent)) hc hx

/-- A spinor whose coefficients are zero is zero. -/
theorem exists_restrict_eq_zero (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    (ha : (Y.total.functions ⊤).parity a = -a) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas)
    {x : Y.total.space} (hx : x ∈ c.domain)
    (h : ∀ᶠ y in 𝓝 x, HasCoefficient a c.coords.θ y 0) :
    ∃ W : Opens Y.total.space, x ∈ W ∧ Y.total.restrict (le_top : W ≤ ⊤) a = 0 := by
  obtain ⟨t, ht⟩ := S.locallyTrivial (Y.proj x)
  revert t
  rw [h₀, h₁]
  intro t ht
  obtain ⟨D, hD, g, hg, hgp, hgc⟩ := (Y.isOpenEmbedding c hc).exists_model t
  have he := hg.isOpenEmbedding
  obtain ⟨x₀, rfl⟩ : x ∈ range g := he.2.ge ⟨hx, ht⟩
  obtain ⟨B, hB, hBo, hxB⟩ :=
    mem_nhds_iff.1 (g.toContinuousMap.continuous.continuousAt.eventually h)
  let b := g.onGlobal a
  have hb : ((planeDomain 0 D).functions ⊤).parity b = -b :=
    (g.onGlobal.map_parity a).symm.trans ((congrArg g.onGlobal ha).trans (map_neg _ _))
  have hb0 : ∀ y ∈ B, b.1 ⟨y.1, y, trivial, rfl⟩ = 0 := fun y hy => by
    obtain ⟨W, k, k', f, hyW, hf, e⟩ := hB hy
    have e₁ := congrArg (g.pullback W) e
    have e₂ : (planeDomain 0 D).restrict (U := Opens.comap g.toContinuousMap W) le_top b =
        g.pullback W f * (planeDomain 0 D).restrict le_top (oddCoord 0) := by
      rw [map_mul, g.pullback_restrict, g.pullback_restrict,
        show g.pullback c.domain c.coords.θ = _ from congrArg PlanePoint.θ hgc] at e₁
      exact e₁
    have h := lineCoeff_of_restrict_eq (p := 0 + 2) e₂ hyW (hf.pullback g)
    refine (eq_smul_of_involute (congrFun (congrArg Subtype.val hb) _)).trans ?_
    rw [h, zero_smul]
  let W : Opens Y.total.space := ⟨g '' B, he.1.isOpenMap _ hBo⟩
  have hW : W ≤ c.domain ⊓ Opens.comap Y.proj.toContinuousMap t.domain := by
    rintro _ ⟨y, -, rfl⟩
    exact hg.1 y
  refine ⟨W, ⟨x₀, hxB, rfl⟩, (hg.bijective_pullback hW).1 (Eq.trans ?_ (map_zero _).symm)⟩
  refine (g.pullback_restrict _ a).trans (Subtype.ext (funext ?_))
  rintro ⟨_, y, ⟨y', hy', e⟩, rfl⟩
  obtain rfl := he.1.injective e
  exact hb0 _ hy'

/-- A space of harmonic spinors that vanish outside a compact set has finite dimension. -/
theorem finiteDimensional_of_isCompact (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0) (hK : IsCompact K)
    {P : Submodule ℂ (Y.total.functions ⊤)} (hP : ∀ a ∈ P, a ∈ harmonicSpinors Y ⊤ ∧
      ∀ y ∉ K, ∃ W : Opens Y.total.space, y ∈ W ∧ Y.total.restrict (le_top : W ≤ ⊤) a = 0) :
    FiniteDimensional ℂ P := by
  let := Y.total.chartedSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin Y.total.evenDim)) Y.total.space
  choose x hx using ConnectedComponents.surjective_coe (α := Y.total.space)
  choose C hC hxC using fun i => Y.exists_chart (x i)
  have hpar : ∀ a ∈ P, ∀ c ∈ Y.atlas, ∀ y ∈ c.domain,
      ∃ w, ∀ᶠ y' in 𝓝 y, HasCoefficient a c.coords.θ y' w := fun a ha c hc y hy =>
    eventually_hasCoefficient h₀ h₁ (hP a ha).1 hK (hP a ha).2 hc hy
  have hn : ∀ (a : P) i, ∃ w, HasCoefficient a.1 (C i).coords.θ (x i) w :=
    fun a i => let ⟨w, hw⟩ := hpar a a.2 _ (hC i) _ (hxC i)
      ⟨w, hw.self_of_nhds⟩
  choose n hn using hn
  have hu {a : Y.total.functions ⊤} i {v w} (h : HasCoefficient a (C i).coords.θ (x i) v)
      (h' : HasCoefficient a (C i).coords.θ (x i) w) : v = w :=
    h.unique (Y.isOpenEmbedding (C i) (hC i)) h'
  have := (hK.image ConnectedComponents.continuous_coe).finite_of_discrete.to_subtype
  let ev : P →ₗ[ℂ] (ConnectedComponents.mk '' K : Set (ConnectedComponents Y.total.space)) → ℂ :=
    { toFun := fun a i => n a i
      map_add' := fun a b => funext fun i => hu i (hn _ i) ((hn a i).add (hn b i))
      map_smul' := fun r a => funext fun i => hu i (hn _ i) ((hn a i).smul r) }
  refine FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero ev).2 fun a ha => ?_)
  obtain ⟨N, -, -, hN⟩ := exists_continuous_norm h₀ h₁ (hP a a.2).1
  have hNl : IsLocallyConstant N := (IsLocallyConstant.iff_eventually_eq N).2 fun y => by
    obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
    obtain ⟨w, hw⟩ := hpar a a.2 c hc y hyc
    filter_upwards [hw, c.domain.2.mem_nhds hyc] with y' hy' hyc'
    exact (hN c hc y' hyc' w hy').symm.trans (hN c hc y hyc w hw.self_of_nhds)
  refine Subtype.ext (eq_of_locally_eq fun y _ => ?_)
  by_cases hy : y ∈ K
  · obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
    obtain ⟨w, hw⟩ := hpar a a.2 c hc y hyc
    have h := hNl.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 (hx y)) mem_connectedComponent
    rw [← hN _ (hC y) _ (hxC y) _ (hn a y), show n a y = 0 from congrFun ha ⟨y, y, hy, rfl⟩,
      norm_zero] at h
    obtain rfl : w = 0 := norm_eq_zero.1 ((hN c hc y hyc w hw.self_of_nhds).trans h.symm)
    obtain ⟨W, hyW, h⟩ := exists_restrict_eq_zero h₀ h₁ (hP a a.2).1.1 hc hyc hw
    exact ⟨W, le_top, hyW, h.trans (map_zero _).symm⟩
  · obtain ⟨W, hyW, h⟩ := (hP a a.2).2 y hy
    exact ⟨W, le_top, hyW, h.trans (map_zero _).symm⟩

/-- The harmonic spinors on a closed surface are a vector space of finite dimension. -/
theorem finiteDimensional_harmonicSpinors [CompactSpace Y.total.space] (h₀ : S.evenDim = 0)
    (h₁ : S.oddDim = 0) : FiniteDimensional ℂ (harmonicSpinors Y ⊤) :=
  finiteDimensional_of_isCompact h₀ h₁ isCompact_univ fun _ ha => ⟨ha, fun _ h => (h trivial).elim⟩

end Closed

end FurtherTheory

end
