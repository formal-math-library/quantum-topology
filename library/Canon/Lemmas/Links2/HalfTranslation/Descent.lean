/-
The half-translation structure that a covering surface gives the surface below.
-/
import Canon.Lemmas.Links2.HalfTranslation.Basic
import Canon.Published2.HalfTranslation.Trajectory
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Half-translation structures below a covering

## Main definitions

* `Published2.Links.HalfTranslation.Descends F π`: the half-translation structure `F` comes from the
  surface below.
* `Published2.Links.HalfTranslation.Descends.flatStructure`: this structure of the surface below.

## Main results

* `Published2.Links.HalfTranslation.Descends.isStraight_comp`,
  `Published2.Links.HalfTranslation.Descends.exists_isStraight`: the straight segments of the
  surface below are those of the covering surface.
* `Published2.Links.HalfTranslation.descends_of_isQuotientCoveringMap`: a half-translation structure
  that the deck transformations preserve comes from the surface below.
-/

open Filter Set Complex
open Published2.HalfTranslation
open scoped Topology

namespace Published2.Links.HalfTranslation

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- Horizontal segments are the straight ones in the direction `1`. -/
theorem isHorizontal_iff {F : FlatStructure X} {I : Set ℝ} {γ : ℝ → X} :
    F.IsHorizontal I γ ↔ F.IsStraight 1 I γ := by
  simp [FlatStructure.IsHorizontal, FlatStructure.IsStraight]

/-- Vertical segments are the straight ones in the direction `i`. -/
theorem isVertical_iff {F : FlatStructure X} {I : Set ℝ} {γ : ℝ → X} :
    F.IsVertical I γ ↔ F.IsStraight ⟨Complex.I, by simp [Submonoid.unitSphere]⟩ I γ := by
  simp [FlatStructure.IsVertical, FlatStructure.IsStraight]

/-- A part of a straight segment is straight. -/
theorem isStraight_mono {F : FlatStructure X} {u : Circle} {I J : Set ℝ} {γ : ℝ → X}
    (hγ : F.IsStraight u I γ) (hJ : J ⊆ I) : F.IsStraight u J γ := fun t ht => by
  obtain ⟨e, he, σ, c, hev⟩ := hγ t (hJ ht)
  exact ⟨e, he, σ, c, hev.filter_mono (nhdsWithin_mono t hJ)⟩

/-- Straight segments are continuous. -/
theorem continuousOn_of_isStraight {F : FlatStructure X} {u : Circle} {I : Set ℝ} {γ : ℝ → X}
    (hγ : F.IsStraight u I γ) : ContinuousOn γ I := fun t ht => by
  obtain ⟨e, -, σ, c, hev⟩ := hγ t ht
  obtain ⟨h0, h1⟩ := hev.self_of_nhdsWithin ht
  have h2 : Tendsto (fun s : ℝ => ((σ : ℤ) : ℂ) * (s * u) + c) (𝓝[I] t) (𝓝 (e (γ t))) := by
    rw [h1]
    exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  exact ((e.tendsto_symm h0).comp h2).congr' (hev.mono fun s hs => by
    rw [Function.comp_apply, ← hs.2, e.left_inv hs.1])

/-- The half-translation structure `F` on `X` belongs to one of `S`, of which `π : X → S` is a
covering or another local homeomorphism: at points with the same image the natural charts differ by
`z ↦ ± z + c`, and either both points are cone points or neither is. -/
structure Descends (F : FlatStructure X) (π : X → S) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph π
  surjective : Function.Surjective π
  mem_singular : ∀ x x', π x = π x' → x ∈ F.singular → x' ∈ F.singular
  eventually_chart : ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source, ∀ x' ∈ e'.source,
    π x = π x' → ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ p in 𝓝 (x, x'), π p.1 = π p.2 →
      e' p.2 = ((σ : ℤ) : ℂ) * e p.1 + c

namespace Descends

variable {F : FlatStructure X} {π : X → S}

/-- There is a natural chart at every point over a point of a natural chart. -/
theorem exists_chart (h : Descends F π) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ F.charts)
    {x x' : X} (hx : x ∈ e.source) (hxx' : π x' = π x) : ∃ e' ∈ F.charts, x' ∈ e'.source :=
  F.exists_chart x' fun hx' =>
    disjoint_left.1 (disjoint_singular F e he) hx (h.mem_singular x' x hxx' hx')

/-- The half-translation structure of `S`: its natural charts are those of `X` after local inverses
of `π`. -/
def flatStructure [T2Space S] (h : Descends F π) : FlatStructure S where
  t2Space := inferInstance
  singular := π '' F.singular
  charts := {d | ∃ e ∈ F.charts, ∃ s : OpenPartialHomeomorph X S, ⇑s = π ∧ d = s.symm.trans e}
  eventually_notMem_singular y := by
    obtain ⟨x, rfl⟩ := h.surjective y
    obtain ⟨s, hxs, rfl⟩ := h.isLocalHomeomorph x
    have h2 := eventually_nhdsWithin_iff.1 (F.eventually_notMem_singular x)
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(s.tendsto_symm hxs).eventually h2, s.open_target.mem_nhds (s.map_source hxs)]
      with y hy hys hne ⟨x', hx', hxy⟩
    refine hy (fun hyx => hne ?_) (h.mem_singular x' _ (hxy.trans (s.right_inv hys).symm) hx')
    rw [← s.right_inv hys, hyx, mem_singleton_iff]
  exists_chart y hy := by
    obtain ⟨x, rfl⟩ := h.surjective y
    obtain ⟨e, he, hxe⟩ := F.exists_chart x fun hx => hy (mem_image_of_mem π hx)
    obtain ⟨s, hxs, hs⟩ := h.isLocalHomeomorph x
    refine ⟨_, ⟨e, he, s, hs.symm, rfl⟩, hs ▸ s.map_source hxs, ?_⟩
    show s.symm (π x) ∈ e.source
    rwa [hs, s.left_inv hxs]
  compatible := by
    rintro _ ⟨e, he, s, hs, rfl⟩ _ ⟨e', he', s', hs', rfl⟩ y ⟨hy, hy'⟩
    have hπ : ∀ᶠ w in 𝓝 y, π (s.symm w) = π (s'.symm w) := by
      filter_upwards [s.open_target.mem_nhds hy.1, s'.open_target.mem_nhds hy'.1] with w hw hw'
      rw [← hs, s.right_inv hw, hs, ← hs', s'.right_inv hw']
    obtain ⟨σ, c, hσ⟩ := h.eventually_chart e he e' he' _ hy.2 _ hy'.2 hπ.self_of_nhds
    exact ⟨σ, c, (((s.continuousAt_symm hy.1).prodMk_nhds (s'.continuousAt_symm hy'.1)).eventually
      hσ).mp (hπ.mono fun w hw hσ => hσ hw)⟩
  prongs := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, k, hqk, h0, hpr⟩ := F.prongs q hq
    obtain ⟨s, hqs, hs⟩ := h.isLocalHomeomorph q
    have hsq : s.symm (π q) = q := by rw [hs, s.left_inv hqs]
    refine ⟨p, hp, s.symm.trans k, ⟨hs ▸ s.map_source hqs, ?_⟩, ?_, ?_⟩
    · show s.symm (π q) ∈ k.source
      rwa [hsq]
    · show k (s.symm (π q)) = 0
      rw [hsq, h0]
    · rintro _ ⟨e, he, t, ht, rfl⟩ y hy hyk
      have hπ : ∀ᶠ w in 𝓝 y, π (s.symm w) = π (t.symm w) := by
        filter_upwards [s.open_target.mem_nhds hyk.1, t.open_target.mem_nhds hy.1] with w hw hw'
        rw [hs, s.right_inv hw, ← hs, ← ht, t.right_inv hw']
      obtain ⟨e₁, he₁, hye₁⟩ := h.exists_chart he hy.2 hπ.self_of_nhds
      obtain ⟨a, ha⟩ := hpr e₁ he₁ _ hye₁ hyk.2
      obtain ⟨σ, c, hσ⟩ := h.eventually_chart e₁ he₁ e he _ hye₁ _ hy.2 hπ.self_of_nhds
      refine ⟨((σ : ℤ) : ℂ) * a + c, ?_⟩
      have hc := (s.continuousAt_symm hyk.1).prodMk_nhds (t.continuousAt_symm hy.1)
      filter_upwards [hc.eventually hσ, hπ, (s.continuousAt_symm hyk.1).eventually ha]
        with w h1 h2 h3
      show (e (t.symm w) - _) ^ 2 = k (s.symm w) ^ p
      rw [id_eq] at h3
      rw [h1 h2, ← h3]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> ring

variable {u : Circle} {I : Set ℝ}

/-- A straight segment of `X` lies over one of `S`. -/
theorem isStraight_comp [T2Space S] (h : Descends F π) {γ : ℝ → X} (hγ : F.IsStraight u I γ) :
    h.flatStructure.IsStraight u I (π ∘ γ) := fun t ht => by
  obtain ⟨e, he, σ, c, hev⟩ := hγ t ht
  obtain ⟨s, hs, hsπ⟩ := h.isLocalHomeomorph (γ t)
  refine ⟨_, ⟨e, he, s, hsπ.symm, rfl⟩, σ, c, ?_⟩
  filter_upwards [hev, (continuousOn_of_isStraight hγ t ht).eventually (s.open_source.mem_nhds hs)]
    with r hr hrs
  have hr' : s.symm (π (γ r)) = γ r := by rw [hsπ, s.left_inv hrs]
  refine ⟨⟨hsπ ▸ s.map_source hrs, ?_⟩, ?_⟩
  · show s.symm (π (γ r)) ∈ e.source
    rw [hr']
    exact hr.1
  · show e (s.symm (π (γ r))) = _
    rw [hr', hr.2]

/-- A straight segment of `S` on a closed interval, to which `ρ` is a retraction of the real line,
has a straight segment over it in a covering. -/
theorem exists_isStraight [T2Space S] (h : Descends F π) (hπ : IsCoveringMap π) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρI : ∀ t, ρ t ∈ I) (hρ' : ∀ t ∈ I, ρ t = t) {γ : ℝ → S}
    (hγ : h.flatStructure.IsStraight u I γ) :
    ∃ δ : ℝ → X, F.IsStraight u I δ ∧ EqOn (π ∘ δ) γ I := by
  obtain ⟨x, hx⟩ := h.surjective (γ (ρ 0))
  obtain ⟨δ, ⟨-, hδ⟩, -⟩ := hπ.existsUnique_continuousMap_lifts
    ⟨_, (continuousOn_of_isStraight hγ).comp_continuous hρ hρI⟩ 0 x hx
  have hδ' : EqOn (π ∘ δ) γ I := fun t ht => (congrFun hδ t).trans (congrArg γ (hρ' t ht))
  refine ⟨δ, fun t ht => ?_, hδ'⟩
  obtain ⟨_, ⟨e, he, s, hs, rfl⟩, σ, c, hev⟩ := hγ t ht
  have h0 : γ t ∈ (s.symm.trans e).source := (hev.self_of_nhdsWithin ht).1
  have hπs (r : ℝ) (hr : r ∈ I) (hrs : γ r ∈ s.target) : π (s.symm (γ r)) = π (δ r) := by
    rw [← hs, s.right_inv hrs, hs]
    exact (hδ' hr).symm
  obtain ⟨e₁, he₁, hte₁⟩ := h.exists_chart he h0.2 (hπs t ht h0.1).symm
  obtain ⟨τ, d, hτ⟩ := h.eventually_chart e he e₁ he₁ _ h0.2 _ hte₁ (hπs t ht h0.1)
  have hc : Tendsto (fun r => (s.symm (γ r), δ r)) (𝓝[I] t) (𝓝 (s.symm (γ t), δ t)) :=
    ((s.continuousAt_symm h0.1).tendsto.comp (continuousOn_of_isStraight hγ t ht)).prodMk_nhds
      (δ.continuous.continuousAt.mono_left nhdsWithin_le_nhds)
  refine ⟨e₁, he₁, τ * σ, ((τ : ℤ) : ℂ) * c + d, ?_⟩
  filter_upwards [hev, hc.eventually hτ, self_mem_nhdsWithin,
    (δ.continuous.continuousAt.eventually (e₁.open_source.mem_nhds hte₁)).filter_mono
      nhdsWithin_le_nhds] with r h1 h2 hr h3
  refine ⟨h3, (h2 (hπs r hr h1.1.1)).trans ?_⟩
  have h4 : e (s.symm (γ r)) = ((σ : ℤ) : ℂ) * (r * u) + c := h1.2
  rw [h4]
  push_cast
  ring

end Descends

/-- A half-translation structure that the deck transformations preserve comes from the surface
below. -/
theorem descends_of_isQuotientCoveringMap {G : Type*} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {F : FlatStructure X} {π : X → S} (hπ : IsQuotientCoveringMap π G)
    (hF : ∀ g : G, F.IsStretch (Homeomorph.smul g) 1) : Descends F π where
  isLocalHomeomorph := hπ.isCoveringMap.isLocalHomeomorph
  surjective := hπ.surjective
  mem_singular x x' h hx := by
    obtain ⟨g, rfl⟩ := hπ.apply_eq_iff_mem_orbit.1 h.symm
    exact (hF g).1 ▸ mem_image_of_mem _ hx
  eventually_chart e he e' he' x hx x' hx' h := by
    obtain ⟨g, rfl⟩ := hπ.apply_eq_iff_mem_orbit.1 h.symm
    obtain ⟨σ, c, hσ⟩ := (hF g).2 e he e' he' x hx hx'
    obtain ⟨s, hs, rfl⟩ := hπ.isCoveringMap.isLocalHomeomorph (g • x)
    refine ⟨σ, c, ?_⟩
    have h1 : Tendsto (fun p : X × X => g • p.1) (𝓝 (x, g • x)) (𝓝 (g • x)) :=
      ((continuous_const_smul g).comp continuous_fst).tendsto _
    filter_upwards [continuous_fst.continuousAt.eventually hσ,
      h1.eventually (s.open_source.mem_nhds hs),
      continuous_snd.continuousAt.eventually (s.open_source.mem_nhds hs)] with p h2 h3 h4 h5
    have h6 : g • p.1 = p.2 := s.injOn h3 h4 (by rw [← h5, hπ.map_smul])
    have h7 : e' (g • p.1) = _ := h2
    rw [← h6, h7]
    simp

end Published2.Links.HalfTranslation
