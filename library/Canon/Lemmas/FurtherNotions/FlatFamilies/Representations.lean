/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Gauge.FlatHolonomy.Transport
import Canon.Lemmas.FurtherNotions.FlatFamilies.Connection
import Canon.Lemmas.FurtherNotions.FlatFamilies.Potentials
import Canon.Lemmas.FurtherNotions.FlatFamilies.SmoothTopology

/-!
# Flat connections for nearby representations

Near the holonomy of a flat connection every representation of the fundamental group is the
holonomy of a flat connection on the same bundle, which tends to the given one in the smooth
topology.

## Main results

* `PrincipalBundle.IsFlatTransport.isHorizontalSection`: horizontal sections from potentials.
* `PrincipalBundle.exists_isFlatTransport_of_sections`: a transport from horizontal sections.
* `PrincipalBundle.exists_continuousAt_flatConnections`: the connections of nearby representations.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

/-- Near a point of a manifold without boundary the points are the values of a smooth map of the
model space at continuous coordinates. -/
theorem Manifold.exists_parametrization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [IsManifold I ∞ G]
    (a₀ : G) :
    ∃ (e : E → G) (κ : G → E), ContMDiff 𝓘(ℝ, E) I ∞ e ∧ ContinuousAt κ a₀ ∧
      ∀ᶠ a in 𝓝 a₀, e (κ a) = a := by
  obtain ⟨r, hr, hrO, hr1⟩ := PrincipalBundle.exists_parameter_cutoff
    (isOpen_extChartAt_target (I := I) a₀) (mem_extChartAt_target a₀)
  have hκ := continuousAt_extChartAt (I := I) a₀
  refine ⟨(extChartAt I a₀).symm ∘ r, extChartAt I a₀,
    (contMDiffOn_extChartAt_symm a₀).comp_contMDiff hr.contMDiff hrO, hκ, ?_⟩
  filter_upwards [hκ.eventually hr1, extChartAt_source_mem_nhds (I := I) a₀] with a ha has
  rw [Function.comp_apply, ha, (extChartAt I a₀).left_inv has]

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'} {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
  {q : M → P.E} {τ : PathTransport M G}

/-- A potential of the transport of a connection gives a horizontal section. -/
theorem IsFlatTransport.isHorizontalSection [LocallyPathConnectedSpace M]
    (hτ : IsFlatTransport IM I' Θ q τ) (hΘ : P.IsConnection I I' hP Θ)
    (hq : ∀ x, P.proj (q x) = x) (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s)
    {W : Set M} (hW : IsOpen W) {u : M → G} (hu : τ.IsPotentialOn W u) :
    IsHorizontalSection IM I' Θ W fun y => op (u y)⁻¹ • q y := by
  refine isHorizontalSection_of_locally hΘ hW fun y hy => ?_
  obtain ⟨U, s, hyU, hs⟩ := hloc y
  obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
  obtain ⟨c, hc⟩ := ((hτ hs g hg).mono (pathComponentIn_subset.trans
    inter_subset_left)).exists_const_mul (hu.mono (pathComponentIn_subset.trans inter_subset_right))
      (isPathConnected_pathComponentIn ⟨hyU, hy⟩)
  refine ⟨U, s, hyU, hs, c⁻¹, ?_⟩
  filter_upwards [((hs.1.inter hW).pathComponentIn y).mem_nhds (mem_pathComponentIn_self ⟨hyU, hy⟩)]
    with z hz
  rw [hc z hz, ← hg z (pathComponentIn_subset hz).1, smul_smul, ← op_mul]
  simp

/-- Horizontal sections over an open cover that differ by the quotients of potentials of a path
transport give it as the transport of the connection. -/
theorem exists_isFlatTransport_of_sections (hΘ : P.IsConnection I I' hP Θ) {ι : Type*}
    {W : ι → Set M} {t : ι → M → P.E} (hcov : ∀ x, ∃ i, x ∈ W i)
    (ht : ∀ i, IsHorizontalSection IM I' Θ (W i) (t i)) {u : ι → M → G}
    (hu : ∀ i, τ.IsPotentialOn (W i) (u i))
    (h : ∀ i j, ∀ x ∈ W i ∩ W j, t j x = op (u i x * (u j x)⁻¹) • t i x) :
    ∃ q : M → P.E, (∀ x, P.proj (q x) = x) ∧ IsFlatTransport IM I' Θ q τ := by
  choose idx hidx using hcov
  have hq : ∀ i, ∀ y ∈ W i, op (u i y)⁻¹ • op (u (idx y) y) • t (idx y) y = t i y :=
    fun i y hy => by rw [smul_smul, ← op_mul, ← h _ i y ⟨hidx y, hy⟩]
  refine ⟨fun y => op (u (idx y) y) • t (idx y) y,
    fun y => (P.proj_smul _ _).trans ((ht _).2.2.1 y (hidx y)), fun U s hs g hg => ?_⟩
  exact PathTransport.isPotentialOn_of_cover (fun i => (ht i).1) (fun x => ⟨idx x, hidx x⟩) hu hs.1
    fun i x hx => (hs.eventually_coord (ht i) hΘ hg (hq i) hx).filter_mono nhdsWithin_le_nhds

/-- **Connections of nearby representations.**  See the module documentation. -/
theorem exists_continuousAt_flatConnections [FiniteDimensional ℝ EM] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space G] [SigmaCompactSpace M] [T2Space M]
    [PathConnectedSpace M] (hM : SemilocallySimplyConnected M) {r : C(M, M)}
    (hr : ContMDiff IM IM ∞ r) (hid : (ContinuousMap.id M).Homotopic r) {K : Set M}
    (hK : IsCompact K) (hrK : ∀ x, r x ∈ K)
    (hΘ : Θ ∈ P.flatConnections I I' hP) (hq : ∀ x, P.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s)
    (hτ : IsFlatTransport IM I' Θ q τ) (x : M) :
    ∃ A : ((FundamentalGroup M x)ᵐᵒᵖ →* G) → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
      A (τ.loopHom x) = Θ ∧
      Tendsto (fun φ p => .ofSubsingleton ℝ (TangentSpace I' p) E (0 : Fin 1) (A φ p))
        (@nhds _ (Goldman.homTopology _ G) (τ.loopHom x))
        (@nhds _ (Manifold.smoothFormTopology I' P.E E 1)
          fun p => .ofSubsingleton ℝ (TangentSpace I' p) E (0 : Fin 1) (Θ p)) ∧
      ∀ᶠ φ in @nhds _ (Goldman.homTopology _ G) (τ.loopHom x), A φ ∈ P.flatConnections I I' hP ∧
        ∃ (q' : M → P.E) (τ' : PathTransport M G), (∀ y, P.proj (q' y) = y) ∧
          IsFlatTransport IM I' (A φ) q' τ' ∧ τ'.loopHom x = φ := by
  classical
  let _ := Goldman.homTopology (FundamentalGroup M x)ᵐᵒᵖ G
  set φ₀ := τ.loopHom x
  -- a universal transport, whose image under the holonomy is that of the connection
  obtain ⟨T, hT⟩ := PathTransport.exists_loopHom_eq_id x
  have hTp : ∀ p : Path x x, T.toFun p =
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := fun p =>
    DFunLike.congr_fun hT (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
  have hTφ : ∀ φ : (FundamentalGroup M x)ᵐᵒᵖ →* G, (T.map φ).loopHom x = φ := fun φ =>
    MonoidHom.ext fun a => by
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.unop
      obtain rfl : op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = a :=
        congrArg op hp
      exact congrArg φ (hTp p)
  obtain ⟨k, hk⟩ := τ.exists_gauge_eq_of_conj (T.map φ₀) fun y =>
    ⟨x, PathConnectedSpace.joined x y, 1, fun p => by
      rw [inv_one, one_mul, mul_one]
      exact (congrArg φ₀ (hTp p)).symm⟩
  have hq₁ : ∀ y, P.proj (op (k y) • q y) = y := fun y => (P.proj_smul _ _).trans (hq y)
  have hτ₁ : IsFlatTransport IM I' Θ (fun y => op (k y) • q y) (T.map φ₀) :=
    hk ▸ hτ.change fun y => rfl
  -- coordinates for the finitely many values that the transition functions need
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners IM M
  obtain ⟨F, U, u, Γ, hUo, hUcov, hu', hΓ⟩ := T.exists_finite_potentials hM hK
  obtain ⟨l, hl⟩ := T.exists_isPotentialOn_preimage hid
  have hu : ∀ i, T.IsPotentialOn (r ⁻¹' U i) fun y => u i (r y) * l y := fun i => hl (hu' i)
  choose e κ he hκ heκ using fun a => Manifold.exists_parametrization I (φ₀ a)
  let c : ((FundamentalGroup M x)ᵐᵒᵖ →* G) → Γ → E := fun φ a => κ a (φ a)
  let g : F → F → (Γ → E) × M → G := fun i j z =>
    if h : u i z.2 * (u j z.2)⁻¹ ∈ Γ then e (u i z.2 * (u j z.2)⁻¹) (z.1 ⟨_, h⟩) else 1
  have hgev : ∀ i j, ∀ y (hy : y ∈ U i ∩ U j), ∀ᶠ z in 𝓝 y, ∀ v, g i j (v, z) =
      e (u i y * (u j y)⁻¹) (v ⟨_, (hΓ i j y hy).1⟩) := fun i j y hy => by
    filter_upwards [(hΓ i j y hy).2] with z hz v
    simp only [g, hz, dif_pos (hΓ i j y hy).1]
  have hgφ : ∀ φ : (FundamentalGroup M x)ᵐᵒᵖ →* G, (∀ a ∈ Γ, e a (κ a (φ a)) = φ a) → ∀ i j,
      ∀ y ∈ U i ∩ U j, g i j (c φ, y) = φ (u i y * (u j y)⁻¹) := fun φ hφ i j y hy =>
    ((hgev i j y hy).self_of_nhds _).trans (hφ _ (hΓ i j y hy).1)
  have hg : ∀ i j, ContMDiffOn (𝓘(ℝ, Γ → E).prod IM) I ∞ (g i j) (univ ×ˢ (U i ∩ U j)) := by
    intro i j z hz
    have h : ContMDiff (𝓘(ℝ, Γ → E).prod IM) I ∞ fun w : (Γ → E) × M =>
        e (u i z.2 * (u j z.2)⁻¹) (w.1 ⟨_, (hΓ i j z.2 hz.2).1⟩) :=
      (he _).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Γ => E)
        ⟨_, (hΓ i j z.2 hz.2).1⟩).contMDiff.comp contMDiff_fst)
    refine (h.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuous_snd.continuousAt.eventually (hgev i j z.2 hz.2)] with w hw
    exact hw w.1
  have hφ₀ := hgφ φ₀ fun a _ => (heκ a).self_of_nhds
  obtain ⟨γ, hγ₀, hγs, hγ⟩ := exists_flatFamily (v₀ := c φ₀) hΘ hr hK hrK hUo hUcov
    (fun i => hτ₁.isHorizontalSection hΘ.1 hq₁ hloc ((hUo i).preimage r.continuous)
      ((hu i).map φ₀)) hg
    (fun i j v y hy => (hgev i j y hy).mono fun z hz =>
      (hz v).trans ((hgev i j y hy).self_of_nhds v).symm)
    (fun i j l y hy => by
      rw [hφ₀ i j y hy.1, hφ₀ j l y ⟨hy.1.2, hy.2⟩, hφ₀ i l y ⟨hy.1.1, hy.2⟩, ← map_mul]
      congr 1
      group) fun i j y hy => by
        rw [hφ₀ i j (r y) hy]
        simp only [map_mul, map_inv, smul_smul, ← op_mul]
        congr 2
        group
  have hev : ∀ a : Γ, Tendsto (fun φ : (FundamentalGroup M x)ᵐᵒᵖ →* G => φ a) (𝓝 φ₀)
      (𝓝 (φ₀ a)) := fun a =>
    ((continuous_apply (a : (FundamentalGroup M x)ᵐᵒᵖ)).comp continuous_induced_dom).tendsto φ₀
  have hc : Tendsto c (𝓝 φ₀) (𝓝 (c φ₀)) := tendsto_pi_nhds.2 fun a => (hκ a).tendsto.comp (hev a)
  refine ⟨fun φ => γ (c φ), hγ₀, ?_, ?_⟩
  · have h := (@Continuous.tendsto _ _ _ (Manifold.smoothFormTopology I' P.E E 1) _
      (Manifold.continuous_family hγs) (c φ₀)).comp hc
    rwa [hγ₀] at h
  · filter_upwards [hc.eventually hγ, eventually_all.2 fun a : Γ => (hev a).eventually (heκ a)]
      with φ h1 h2
    have hφ := hgφ φ fun a ha => h2 ⟨a, ha⟩
    obtain ⟨hflat, W, t, hWcov, ht, htg⟩ := h1 fun i j l y hy => by
      rw [hφ i j y hy.1, hφ j l y ⟨hy.1.2, hy.2⟩, hφ i l y ⟨hy.1.1, hy.2⟩, ← map_mul]
      congr 1
      group
    obtain ⟨q', hq', hτ'⟩ := exists_isFlatTransport_of_sections hflat.1 hWcov
      (fun i => (ht i).2) (fun i => ((hu i).map φ).mono (ht i).1) fun i j y hy => by
        rw [htg i j y hy, hφ i j (r y) ⟨(ht i).1 hy.1, (ht j).1 hy.2⟩]
        simp only [map_mul, map_inv, mul_inv_rev]
        congr 2
        group
    exact ⟨hflat, q', T.map φ, hq', hτ', hTφ φ⟩

end PrincipalBundle
