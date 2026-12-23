/-
The flat structures of the proofs on universal coverings are the official ones.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Universal
import Canon.Lemmas.Links2.HalfTranslation.Covering
import Canon.Lemmas.Links2.Proofs.FlatCover.Cusps
import Canon.Lemmas.Links2.Proofs.FlatCover.Stretch

/-!
# Flat covers and flat structures on universal coverings

The proofs describe a flat structure on the universal covering `X` of a punctured surface by its
natural charts and by the quarter discs around its cone points and cusps, with a group `G` that acts
on `X` with the surface as quotient. Every such structure is an official one. Conversely every
official one arises, on every surface but the plane.

## Main results

* `Published2.Links.FlatCover.exists_flatCovering`: the official flat structure.
* `Published2.Links.FlatCover.exists_flatCover_iff`: the two notions agree.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation Published2.Links.HalfTranslation
open scoped Real

namespace Published2.Links.FlatCover

variable {G X S Sbar : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  [TopologicalSpace Sbar] {p : X → S} {ι : S → Sbar} {g n : ℕ}

/-- The group preserves the half-translation structure. -/
theorem isStretch_smul [T2Space X] [ContinuousConstSMul G X] (D : Surface.FlatCover G X) (γ : G) :
    (toFlatStructure D).IsStretch (Homeomorph.smul γ) 1 :=
  ((isStretch_iff one_ne_zero (θ := MulAut.conj γ)).1
    ⟨fun δ x => by simp [mul_smul], fun f U hf => by simpa using D.smul_natural γ f U hf⟩).1

/-- A deck transformation is the action of an element of the group. -/
theorem exists_eq_smul [PreconnectedSpace X] [Nonempty X] (hp : IsQuotientCoveringMap p G)
    {h : X ≃ₜ X} (hh : h ∈ deckTransformations p) : ∃ γ : G, ∀ x, h x = γ • x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (congrFun hh x₀)
  have := hp.toContinuousConstSMul
  exact ⟨γ, fun x => congrFun (hp.isCoveringMap.eq_of_comp_eq h.continuous (continuous_const_smul γ)
    (funext fun x => (congrFun hh x).trans (hp.map_smul γ).symm) x₀ hγ.symm) x⟩

/-- The natural charts of a flat cover have prongs at the punctures. -/
theorem exists_hasProngs [T2Space X] (D : Surface.FlatCover G X) (hp : IsQuotientCoveringMap p G)
    (hS : Surface.IsPuncturedSurface ι g n) {y : Sbar} (hy : y ∉ range ι) :
    ∃ k, HasProngs D.charts (ι ∘ p) y k := by
  obtain ⟨q, hq, hl⟩ := exists_map_polar_eq_nhdsNE D hp hS hy
  obtain ⟨k, hk, hper⟩ := exists_map_polar_eq_iff hp hq
  have hι := hS.2.1
  refine ⟨k, hasProngs_of_isPolar D.compatible (hι.isOpenMap.comp hp.isCoveringMap.isOpenMap)
    (hι.continuous.comp hp.continuous) (fun e _ x _ h => hy ⟨_, h⟩) (isPolar D q) hk hl
    (fun ζ ζ' hζ hζ' => hι.injective.eq_iff.trans (hper ζ ζ' hζ hζ')) fun ζ x hζ h => ?_⟩
  obtain ⟨γ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (hι.injective h).symm
  exact ⟨_, isPolar_smul γ q, rfl, fun _ _ => congrArg ι (hp.map_smul γ)⟩

/-- There are finitely many cone points up to the group. -/
theorem finite_image_singular [T2Space X] (D : Surface.FlatCover G X)
    (hp : IsQuotientCoveringMap p G) : (p '' singular D).Finite := by
  obtain ⟨F, hF, h⟩ := D.exists_finite_quarters
  refine ((hF.image fun i => (D.point i.1).map p).preimage
    (Option.some_injective S).injOn).subset ?_
  rintro _ ⟨x, ⟨q, hq⟩, rfl⟩
  obtain ⟨γ, i, hi, hγ⟩ := h q 0
  obtain ⟨q', s, -, hq', hs⟩ := D.smul_quarter γ q
  have hr := D.radius_pos
  have hz : ((D.radius / 2 : ℝ) : ℂ) ∈ Surface.quarterDisc D.radius :=
    Surface.ofReal_mem_quarterDisc ⟨half_pos hr, half_lt_self hr⟩
  have hre : 0 < ((D.radius / 2 : ℝ) : ℂ).re := half_pos hr
  obtain ⟨rfl, -⟩ := D.quarter_injective _ _ _ _ _ _ hz hz hre hre
    ((hs 0 _ hz).symm.trans (hγ _ hz))
  exact ⟨i, hi, by simp [hq', hq, hp.map_smul]⟩

/-- A flat cover of a punctured surface is a flat structure on the universal covering. -/
theorem exists_flatCovering [SimplyConnectedSpace X] (D : Surface.FlatCover G X)
    (hp : IsQuotientCoveringMap p G) (hS : Surface.IsPuncturedSurface ι g n) :
    ∃ F : FlatCovering ι p, F.charts = D.charts ∧ F.singular = singular D := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have : T2Space X := Canon.t2Space_of_isCoveringMap hp.isCoveringMap
  have := hp.toContinuousConstSMul
  refine ⟨{
    toFlatStructure := toFlatStructure D
    isPuncturedSurface := ⟨g, n, hS⟩
    isCoveringMap := hp.isCoveringMap
    simplyConnectedSpace := ‹_›
    isStretch_deck := fun h hh => ?_
    finite_image_singular := finite_image_singular D hp
    cusps := fun y hy => exists_hasProngs D hp hS hy }, rfl, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_eq_smul hp hh
  obtain rfl : h = Homeomorph.smul γ := Homeomorph.ext hγ
  exact isStretch_smul D γ

/-- Natural maps depend on the charts only up to `z ↦ ± z + c`. -/
theorem isNatural_of_eventually {A B : Set (OpenPartialHomeomorph X ℂ)}
    (h : ∀ e ∈ A, ∀ x ∈ e.source, ∃ e' ∈ B, x ∈ e'.source ∧ ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    {f : ℂ → X} {U : Set ℂ} (hf : Surface.IsNatural A f U) : Surface.IsNatural B f U :=
  fun z hz => by
    obtain ⟨e, he, σ, b, hx, hev⟩ := hf z hz
    obtain ⟨e', he', hx', τ, c, hτ⟩ := h e he _ hx
    have hc := hf.continuousWithinAt hz
    refine ⟨e', he', τ * σ, ((τ : ℤ) : ℂ) * b + c, hx', ?_⟩
    filter_upwards [hev, hc.eventually hτ, hc.eventually (e'.open_source.mem_nhds hx')]
      with w h1 h2 h3
    refine ⟨h3, ?_⟩
    rw [h2, h1.2]
    push_cast
    ring

/-- A flat cover with other charts, which differ from the given ones by `z ↦ ± z + c`. -/
theorem exists_charts_eq (D : Surface.FlatCover G X) {A : Set (OpenPartialHomeomorph X ℂ)}
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    (h1 : ∀ e ∈ A, ∀ x ∈ e.source, ∃ e' ∈ D.charts, x ∈ e'.source ∧ ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    (h2 : ∀ e ∈ D.charts, ∀ x ∈ e.source, ∃ e' ∈ A, x ∈ e'.source ∧ ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c) :
    ∃ D' : Surface.FlatCover G X, D'.charts = A :=
  ⟨{ D with
    charts := A
    compatible := hA
    smul_natural := fun γ f U hf => isNatural_of_eventually h2
      (D.smul_natural γ f U (isNatural_of_eventually h1 hf))
    quarter_natural := fun q k => isNatural_of_eventually h2 (D.quarter_natural q k)
    exists_chart := fun x hx =>
      let ⟨e, he, hxe⟩ := D.exists_chart x hx
      let ⟨e', he', hx', _⟩ := h2 e he x hxe
      ⟨e', he', hx'⟩
    notMem_source := fun q x hq e he hxe =>
      let ⟨e', he', hx', _⟩ := h1 e he x hxe
      D.notMem_source q x hq e' he' hx'
    exists_square := by
      obtain ⟨ρ₀, hρ₀, h⟩ := D.exists_square
      refine ⟨ρ₀, hρ₀, fun ρ hρ x hx hstar => ?_⟩
      obtain ⟨f, h0, hf, h'⟩ := h ρ hρ x hx hstar
      exact ⟨f, h0, isNatural_of_eventually h2 hf, h'⟩ }, rfl⟩

/-- The charts of a flat cover determine its cone points. -/
theorem singular_eq {F : FlatStructure X} {D : Surface.FlatCover G X} (h : D.charts = F.charts) :
    singular D = F.singular := by
  ext x
  constructor
  · intro hx
    by_contra hxF
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hxF
    exact notMem_singular (h ▸ he) hxe hx
  · intro hx
    by_contra hxD
    obtain ⟨e, he, hxe⟩ := D.exists_chart x fun q hq => hxD ⟨q, hq⟩
    exact disjoint_left.1 (disjoint_singular F e (h ▸ he)) hxe hx

/-- A punctured surface has an atlas. -/
theorem nonempty_chartedSpace (hS : Surface.IsPuncturedSurface ι g n) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) := by
  choose e he _ using exists_chart_eq_zero hS
  have hι := hS.2.1
  let c : S → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) := fun x =>
    have : Nonempty S := ⟨x⟩
    ((hι.toOpenPartialHomeomorph ι).trans (e (ι x))).transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph
  exact ⟨{
    atlas := range c
    chartAt := c
    mem_chart_source := fun x => ⟨mem_univ _, he _⟩
    chart_mem_atlas := mem_range_self }⟩

/-- A flat structure on the universal covering of a punctured surface other than the plane is a flat
cover. -/
theorem exists_flatCover {G X S Sbar : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace S] [TopologicalSpace Sbar] {p : X → S} {ι : S → Sbar}
    (F : FlatCovering ι p) (hp : IsQuotientCoveringMap p G)
    (hS : Surface.IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n = 1)) :
    ∃ D : Surface.FlatCover G X, D.charts = F.charts ∧ singular D = F.singular := by
  obtain ⟨T, -, hT⟩ := exists_foliations F
  obtain ⟨M, hM, -⟩ := Surface.exists_flatModel hS T
  obtain ⟨hbar, hι, hfin, -⟩ := id hS
  have := hbar.t2Space
  have := hbar.compactSpace
  have : T2Space S := hι.isEmbedding.t2Space
  have : LocallyCompactSpace S := hι.locallyCompactSpace
  have : SecondCountableTopology S := hS.isOfType.isTopologicalManifold.secondCountableTopology
  have := hS.isOfType.locallyPathConnectedSpace
  have := F.simplyConnectedSpace
  have : LocallyPathConnectedSpace X := hp.isCoveringMap.locallyPathConnectedSpace
  have : LocallyCompactSpace X := hp.isCoveringMap.locallyCompactSpace_of_t2Space
  have : Countable G := hp.countable_group
  obtain ⟨_⟩ := nonempty_chartedSpace hS
  let D := M.cover hp fun q hq m hm =>
    M.starDeck_zpow_eq_one hp hS hgn (M.exists_puncture_tendsto hι hfin hq) hm
  suffices ∃ D' : Surface.FlatCover G X, D'.charts = F.charts from
    let ⟨D', h⟩ := this; ⟨D', h, singular_eq h⟩
  refine exists_charts_eq D F.compatible (fun e he x hx => ?_) fun E hE x hx => ?_
  · obtain ⟨s, hxs, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph x
    obtain ⟨E, hE, hxE, -, hEe⟩ := Surface.exists_mem_liftCharts hp.isCoveringMap.isLocalHomeomorph
      (e := s.symm.trans e) (C := M.charts) (x := x) (by rw [hM, hT]; exact ⟨e, he, s, rfl, rfl⟩)
      ⟨s.map_source hxs, show s.symm (s x) ∈ e.source by rwa [s.left_inv hxs]⟩
    refine ⟨E, hE, hxE, 1, 0, ?_⟩
    filter_upwards [E.open_source.mem_nhds hxE, s.open_source.mem_nhds hxs] with w h1 h2
    simp [hEe h1, s.left_inv h2]
  · obtain ⟨d, hd, hsub, hEd⟩ := hE
    rw [hM, hT] at hd
    obtain ⟨e, he, s, rfl, rfl⟩ := hd
    have hpx : s x ∈ s.target ∧ s.symm (s x) ∈ e.source := hsub hx
    obtain ⟨e', he', hx'⟩ := F.exists_chart x fun h => disjoint_left.1
      (disjoint_singular _ e he) hpx.2 ((mem_singular_iff F).1 (by
        rw [s.right_inv hpx.1]
        exact mem_image_of_mem _ h))
    obtain ⟨σ, c, hev⟩ := eventually_chart F he he' hpx.2 hx' (s.right_inv hpx.1) (z := x)
      (u := fun w => s.symm (s w)) (u' := id)
      ((s.continuousAt_symm hpx.1).comp hp.continuous.continuousAt) continuousAt_id rfl rfl (by
        filter_upwards [hp.continuous.continuousAt.eventually (s.open_target.mem_nhds hpx.1)]
          with w hw using s.right_inv hw)
    refine ⟨e', he', hx', σ, c, ?_⟩
    filter_upwards [hev, E.open_source.mem_nhds hx] with w h1 h2
    rw [hEd h2]
    exact h1

/-- **Flat covers are flat structures on universal coverings.** Let the simply connected surface `X`
cover a punctured surface other than the plane, with the group `G`. A set `C` of charts and a set
`s` of points are the natural charts and the cone points of a flat cover exactly when they are those
of an official flat structure on the universal covering. -/
theorem exists_flatCover_iff {G X S Sbar : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [SimplyConnectedSpace X] [TopologicalSpace S] [TopologicalSpace Sbar] {p : X → S} {ι : S → Sbar}
    (hp : IsQuotientCoveringMap p G) (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : ¬ (g = 0 ∧ n = 1)) {C : Set (OpenPartialHomeomorph X ℂ)} {s : Set X} :
    (∃ D : Surface.FlatCover G X, D.charts = C ∧ singular D = s) ↔
      ∃ F : FlatCovering ι p, F.charts = C ∧ F.singular = s := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    exact exists_flatCovering D hp hS
  · rintro ⟨F, rfl, rfl⟩
    exact exists_flatCover F hp hS hgn

end Published2.Links.FlatCover
