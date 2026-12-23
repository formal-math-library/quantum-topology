/-
Maps of a surface with boundary that are curves of a path of structures inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves
import Canon.Lemmas.RiemannSurface.StripCover

/-!
# Curves inside

A map `(u, v)` of a bordered Riemann surface to a surface times the strip may solve the equation of
a path of structures at the interior points only, while the boundary goes to a set `C` of the
surface on which nothing is asked.  This is what a curve with moving boundary conditions looks like
from inside.  Such a map is constant near an interior point or open there; if it is constant near
a point it is constant on the component; off `C` its fibres are finite and its critical values are
isolated.

## Main definitions

* `BorderedFloer.Isotopy.IsInsideCurve`: these maps.

## Main results

* `BorderedFloer.Isotopy.IsInsideCurve.local_cases`: the behaviour near an interior point.
* `BorderedFloer.Isotopy.IsInsideCurve.eqOn_component_of_eventually_eq`: continuation.
* `BorderedFloer.Isotopy.IsInsideCurve.finite_fibre`,
  `BorderedFloer.Isotopy.IsInsideCurve.eventually_regular_fibre`: the fibres off `C`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A map `(u, v)` to a surface times the strip with punctures `Pm`, `Pp` at the two ends that
inside is a curve of the path `J` and takes the boundary to `C` times the two lines. -/
structure IsInsideCurve (J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a)
    (Pm Pp : Set X) (C : Set S) (u : X → S) (v : X → ℂ) : Prop where
  /-- The second projection is a map to the strip. -/
  isStripMap : StripCover.IsStripMap v Pm Pp
  /-- The first projection is continuous. -/
  continuous : Continuous u
  /-- Inside it is a curve of the path. -/
  curve : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, CauchyTransform.IsSurfaceCurveOn J (u ∘ param e)
    (v ∘ param e) {z | 0 < z.im ∧ ofComplex z ∈ e.target}
  /-- The boundary goes to `C`. -/
  mem_of_boundary : ∀ q ∈ (𝓡∂ 2).boundary X, u q ∈ C

namespace IsInsideCurve

variable {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a} {Pm Pp : Set X}
  {C : Set S} {u : X → S} {v : X → ℂ} (h : IsInsideCurve J Pm Pp C u v)
include h

/-- The set to which the boundary goes may be enlarged. -/
theorem mono {C' : Set S} (hC : C ⊆ C') : IsInsideCurve J Pm Pp C' u v :=
  ⟨h.isStripMap, h.continuous, h.curve, fun q hq => hC (h.mem_of_boundary q hq)⟩

/-- A point with a value outside `C` is interior. -/
theorem notMem_boundary {q : X} (hq : u q ∉ C) : q ∉ (𝓡∂ 2).boundary X :=
  fun hb => hq (h.mem_of_boundary q hb)

/-- An interior point is no puncture. -/
theorem notMem_punctures {q : X} (hq : q ∈ (𝓡∂ 2).interior X) : q ∉ Pm ∪ Pp := fun hP =>
  (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hq, h.isStripMap.subset_boundary hP⟩

variable [BorderedRiemannSurface X]

/-- **Local behaviour inside**: the map is constant near an interior point, or the point is isolated
in its fibre, the map is open there and is a local homeomorphism at the other nearby points. -/
theorem local_cases {q : X} (hq : q ∉ (𝓡∂ 2).boundary X) :
    (∀ᶠ r in 𝓝 q, u r = u q) ∨ (∀ᶠ r in 𝓝[≠] q, u r ≠ u q) ∧
      (∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q)) ∧
      ∀ᶠ r in 𝓝[≠] q, (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 (u r) := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  set s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} with hs
  set z₀ := coord e q with hz₀
  have hz₀s : z₀ ∈ s := ⟨lt_of_le_of_ne (coord_im_nonneg e q) fun h0 =>
    hq ((coord_im_eq_zero_iff he hqe).1 h0.symm), (coord_mem_half e hqe).2⟩
  have hcurve := h.curve e he
  have hcoord : ∀ {r}, r ∈ e.source → ContinuousAt (coord e) r := fun hr =>
    (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hr)
  have hmap : ∀ z ∈ s, map (param e) (𝓝 z) = 𝓝 (param e z) := by
    intro z hz
    have hzh : z ∈ half e := ⟨hz.1.le, hz.2⟩
    refine le_antisymm ((continuousOn_param e).continuousAt
      ((isOpen_preimage_target e).mem_nhds hz.2)) fun M hM => ?_
    have hr := param_mem_source e hzh
    have hpre : coord e ⁻¹' (param e ⁻¹' M) ∈ 𝓝 (param e z) :=
      (hcoord hr).preimage_mem_nhds (by rw [coord_param e hzh]; exact hM)
    filter_upwards [hpre, e.open_source.mem_nhds hr] with r hr1 hr2
    rw [← param_coord e hr2]
    exact hr1
  have hq0 : param e z₀ = q := param_coord e hqe
  have hto : Tendsto (coord e) (𝓝[≠] q) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hcoord hqe).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hqe), self_mem_nhdsWithin]
      with r hr hne he'
    exact hne (by rw [mem_singleton_iff, ← param_coord e hr, he', hq0])
  have hnear : ∀ᶠ r in 𝓝 q, r ∈ e.source ∧ coord e r ∈ s :=
    (eventually_mem_set.2 (e.open_source.mem_nhds hqe)).and
      ((hcoord hqe).eventually (eventually_mem_set.2 (hcurve.isOpen.mem_nhds hz₀s)))
  rcases CauchyTransform.surface_trichotomy hcurve hz₀s with hc | ⟨h1, h2, h3⟩
  · refine Or.inl ?_
    filter_upwards [(hcoord hqe).eventually hc, hnear] with r hr hr'
    simpa [Function.comp_apply, param_coord e hr'.1, hq0] using hr
  refine Or.inr ⟨?_, fun N hN => ?_, ?_⟩
  · filter_upwards [hto.eventually h1, nhdsWithin_le_nhds hnear] with r hr hr'
    simpa [Function.comp_apply, param_coord e hr'.1, hq0] using hr
  · rw [← hq0, ← hmap z₀ hz₀s] at hN
    have h' := h2 (param e ⁻¹' N) hN
    rw [image_comp, Function.comp_apply, hq0] at h'
    exact mem_of_superset h' (image_mono (image_preimage_subset _ _))
  · filter_upwards [hto.eventually h3, nhdsWithin_le_nhds hnear] with r hr hr'
    obtain ⟨⟨N, hN, hinj⟩, hm⟩ := hr
    have hr0 := param_coord e hr'.1
    rw [← Filter.map_map, hmap _ hr'.2, Function.comp_apply, hr0] at hm
    refine ⟨⟨coord e ⁻¹' N ∩ e.source, inter_mem ((hcoord hr'.1).preimage_mem_nhds hN)
      (e.open_source.mem_nhds hr'.1), ?_⟩, hm⟩
    intro a ha b hb hab
    rw [← param_coord e ha.2, ← param_coord e hb.2] at hab ⊢
    rw [hinj ha.1 hb.1 hab]

/-- **Continuation.**  A map that is constant near a point of a component is constant on the
component. -/
theorem eqOn_component_of_eventually_eq [T1Space S] {p q : X} {a : S}
    (hp : p ∈ connectedComponent q) (hev : ∀ᶠ r in 𝓝 p, u r = a) :
    EqOn u (fun _ => a) (connectedComponent q) := by
  set K := connectedComponent q ∩ (𝓡∂ 2).interior X
  set G := {r | ∀ᶠ r' in 𝓝 r, u r' = a}
  obtain ⟨U, hUo, hpU, hUC, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior hp
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
  obtain ⟨r₀, hr₀O, hr₀U, hr₀i⟩ := mem_closure_iff.1 (hdense hpU) O hOo hpO
  have hK : K ⊆ G := by
    refine (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior
      q).subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨r₀, ⟨hUC hr₀U, hr₀i⟩, mem_of_superset (hOo.mem_nhds hr₀O) hO⟩ ?_
    rintro r ⟨hr, hrK⟩
    have hra : u r = a :=
      closure_minimal (fun z (hz : z ∈ G) => (hz.self_of_nhds : u z = a))
        (isClosed_singleton.preimage h.continuous) hr
    rcases h.local_cases (fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hrK.2, hb⟩)
      with h1 | ⟨h1, -, -⟩
    · exact h1.mono fun z hz => hz.trans hra
    · obtain ⟨z, hz, hzG⟩ := mem_closure_iff_nhds.1 hr _ (eventually_nhdsWithin_iff.1 h1)
      by_cases hzr : z = r
      · exact hzr ▸ hzG
      · exact absurd (hzG.self_of_nhds.trans hra.symm) (hz hzr)
  intro r hr
  obtain ⟨U', hU'o, hrU', hU'C, -, hdense'⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior hr
  exact closure_minimal (fun z hz => (hK ⟨hU'C hz.1, hz.2⟩ : z ∈ G).self_of_nhds)
    (isClosed_singleton.preimage h.continuous) (hdense' hrU')

/-- The map takes a value that is none of those at the punctures at `-∞` on no open set. -/
theorem not_eventually_eq_of_notMem [T1Space S] {q : X} {a : S} (ha : a ∉ u '' Pm) :
    ¬∀ᶠ r in 𝓝 q, u r = a := by
  intro hc
  obtain ⟨p, hpc, hpP⟩ := h.isStripMap.meets q
  exact ha ⟨p, hpP, h.eqOn_component_of_eventually_eq mem_connectedComponent hc hpc⟩

/-- Near a point with a value outside `C` the map is not constant. -/
theorem not_eventually_eq [T1Space S] {q : X} (hq : u q ∉ C) : ¬∀ᶠ r in 𝓝 q, u r = u q := by
  refine h.not_eventually_eq_of_notMem ?_
  rintro ⟨p, hp, hpq⟩
  exact hq (hpq ▸ h.mem_of_boundary p (h.isStripMap.subset_boundary (.inl hp)))

variable [CompactSpace X]

/-- **Fibres outside `C` are finite.** -/
theorem finite_fibre [T1Space S] {a : S} (ha : a ∉ C) : (u ⁻¹' {a}).Finite := by
  refine ((isClosed_singleton.preimage h.continuous).isCompact).finite
    (IsDiscrete.of_nhdsWithin fun r hr => ?_)
  have ha' : u r ∉ C := by rwa [show u r = a from hr]
  obtain ⟨h1, -⟩ := (h.local_cases (h.notMem_boundary ha')).resolve_left (h.not_eventually_eq ha')
  rw [le_pure_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨_, eventually_nhdsWithin_iff.1 h1,
    fun p hp => by_contra fun hne => hp.1 hne ((hp.2 : u p = a).trans (hr : u r = a).symm)⟩

/-- Near a value outside `C` the map is a local homeomorphism at all points of the other fibres. -/
theorem eventually_regular_fibre [T2Space S] {a : S} (ha : a ∉ C) :
    ∀ᶠ b in 𝓝[≠] a, ∀ r, u r = b → (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 b := by
  have hr : ∀ r : u ⁻¹' {a}, ∃ O : Set X, IsOpen O ∧ (r : X) ∈ O ∧
      ∀ p ∈ O, p ≠ r → (∃ N ∈ 𝓝 p, InjOn u N) ∧ map u (𝓝 p) = 𝓝 (u p) := fun r => by
    have ha' : u r ∉ C := by rwa [show u r = a from r.2]
    obtain ⟨O, hO, hOo, hrO⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((h.local_cases (h.notMem_boundary ha')).resolve_left (h.not_eventually_eq ha')).2.2)
    exact ⟨O, hOo, hrO, hO⟩
  choose O hOo hrO hO using hr
  have haK : a ∉ u '' (⋃ r, O r)ᶜ := by
    rintro ⟨r, hr, hra⟩
    exact hr (mem_iUnion.2 ⟨⟨r, hra⟩, hrO _⟩)
  have hK : IsClosed (u '' (⋃ r, O r)ᶜ) :=
    ((isOpen_iUnion hOo).isClosed_compl.isCompact.image h.continuous).isClosed
  filter_upwards [nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds haK), self_mem_nhdsWithin]
    with b hb hba r hrb
  obtain ⟨r₀, hr₀⟩ := mem_iUnion.1 (not_not.1 fun hr => hb ⟨r, hr, hrb⟩)
  have hne : r ≠ r₀ := fun e => hba (by rw [mem_singleton_iff, ← hrb, e]; exact r₀.2)
  rw [← hrb]
  exact hO r₀ r hr₀ hne

end IsInsideCurve

end BorderedFloer.Isotopy
