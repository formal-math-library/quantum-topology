/-
The map of a link cobordism between links in 3-spheres.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Marked
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ReadingExists
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabExists

/-!
# The map of a cobordism between links in 3-spheres

Between marked links in 3-spheres a link cobordism is read, in product coordinates, as a link
cobordism of space between the links seen in two charts of linked balls.  The map of the latter,
followed by the comparisons with the standard charts, does not depend on the reading.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.HasSphereInputs N k`: what is used of the homology of links of space.
* `FurtherTheorems.LinksInSpheres.IsCobordismMap P Q C φ`: `φ` is the map of each reading of `C`.
* `FurtherTheorems.LinksInSpheres.existsUnique_isCobordismMap`: there is exactly one such map.
-/

open BordismB FoamCat Set Manifold Function Metric FloerLinks
open FloerLinks.Ball hiding linkMap isKhRMap_linkMap
open KhovanovStudies.RingMachine (linkMap isKhRMap_linkMap)
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- What is used of the homology of links of space with `N` colours: cobordisms have maps, charts of
linked balls are joined by paths whose maps depend on their ends only, and the maps see neither a
strand that passes behind infinity nor full turns. -/
structure HasSphereInputs (N : ℕ) (k : Type) [CommRing k] : Prop where
  /-- Cobordisms have maps. -/
  maps : HasLinkMaps N k
  /-- Charts are joined by paths. -/
  paths : HasChartPaths
  /-- The map of a path depends on its ends only. -/
  independent : IsPathIndependent N k
  /-- A strand may pass behind infinity. -/
  blind : ∀ n, Lasagna.SphereBlind (linkFunctor maps n)
  /-- Full turns act as the identity. -/
  turns : ∀ n, Lasagna.ForgetsTurns (linkFunctor maps n)

variable {N : ℕ} {k : Type} [CommRing k] {X Y Z : LinkInSphere}

/-- The map `φ` is that of the link cobordism `C` between marked links: for each reading of `C` in
product coordinates it is the map of the cobordism of space, after the comparisons of the charts. -/
def IsCobordismMap (P : Marking X) (Q : Marking Y) (C : OrientedCobordism X Y)
    (φ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link) : Prop :=
  ∀ (f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.sphere.carrier) (g : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (Θ : S₃ × ℝ → C.space.carrier) (q : S₃) (τ : R3 → S₃) (a : LinkChart P.ball)
    (b : LinkChart Q.ball) (S : Knot.LinkCobordism a.link b.link)
    (u : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k a.link)
    (v : LinkKhR N k b.link →ₗ[k] LinkKhR N k Q.chart.link)
    (h : LinkKhR N k a.link →ₗ[k] LinkKhR N k b.link),
    (sphereOrientation 3).Preserves X.sphere.orientation f → IsSlabChart C.space f g Θ →
      IsChartReading P.toBall Q.toBall C.surface f g Θ q τ S → IsComparison P.chart a u →
        IsComparison b Q.chart v → IsKhRMap N k S h → φ = v.comp (h.comp u)

/-- The surface meets the incoming end in the link. -/
theorem OrientedCobordism.mem_inCollar_iff (C : OrientedCobordism X Y) (x : X.sphere.carrier) :
    C.space.inCollar (halfLineMk 0, x) ∈ C.surface.carrier ↔ x ∈ X.link.carrier := by
  obtain ⟨ε, hε, h⟩ := C.incoming'
  exact (h _ ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)).1 x

/-- The surface meets the outgoing end in the link. -/
theorem OrientedCobordism.mem_outCollar_iff (C : OrientedCobordism X Y) (y : Y.sphere.carrier) :
    C.space.outCollar (halfLineMk 0, y) ∈ C.surface.carrier ↔ y ∈ Y.link.carrier := by
  obtain ⟨ε, hε, h⟩ := C.outgoing'
  exact (h _ ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)).1 y

/-- A chart of the sphere whose point misses the surface gives charts of the two linked balls. -/
theorem OrientedCobordism.exists_linkCharts (C : OrientedCobordism X Y) (P : Marking X)
    (Q : Marking Y) {f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.sphere.carrier}
    {g : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier}
    (hf : (sphereOrientation 3).Preserves X.sphere.orientation f)
    (hg : (sphereOrientation 3).Preserves Y.sphere.orientation g) {Θ : S₃ × ℝ → C.space.carrier}
    (hΘ : IsSlabChart C.space f g Θ) {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ C.surface.carrier) :
    ∃ (a : LinkChart P.ball) (b : LinkChart Q.ball), (a.point = P.toBall (f q) ∧
      ∀ x, a.toFun x = P.toBall (f (τ x))) ∧ b.point = Q.toBall (g q) ∧
      ∀ x, b.toFun x = Q.toBall (g (τ x)) := by
  obtain ⟨a, ha⟩ := P.exists_linkChart hf hτ fun h => hq 0 (left_mem_Icc.2 zero_le_one)
    (hΘ.bottom q ▸ (C.mem_inCollar_iff _).2 h)
  obtain ⟨b, hb⟩ := Q.exists_linkChart hg hτ fun h => hq 1 (right_mem_Icc.2 zero_le_one)
    (hΘ.top q ▸ (C.mem_outCollar_iff _).2 h)
  exact ⟨a, b, ha, hb⟩

/-- **A link cobordism has a reading** in product coordinates with a smooth inverse. -/
theorem OrientedCobordism.exists_isChartReading (C : OrientedCobordism X Y) (P : Marking X)
    (Q : Marking Y) :
    ∃ (f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.sphere.carrier) (g : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
      (Θ : S₃ × ℝ → C.space.carrier) (Φ : C.space.carrier → S₃ × ℝ) (q : S₃) (τ : R3 → S₃)
      (a : LinkChart P.ball) (b : LinkChart Q.ball) (S : Knot.LinkCobordism a.link b.link),
      (sphereOrientation 3).Preserves X.sphere.orientation f ∧
        (sphereOrientation 3).Preserves Y.sphere.orientation g ∧ IsSlabChart C.space f g Θ ∧
        IsSlabInverse Θ Φ ∧ IsChartReading P.toBall Q.toBall C.surface f g Θ q τ S := by
  have := P.preconnectedSpace
  have := Q.preconnectedSpace
  obtain ⟨e⟩ := C.isProduct'
  obtain ⟨g, Θ, Φ, hg, hΘ, hcol, hΦ⟩ := exists_isSlabChart e P.toDiffeo P.preserves'
  obtain ⟨q, hq⟩ := (dense_off C.surface hΦ).nonempty_iff.2 ⟨Knot.spherePole⟩
  have hτ := isSphereChart_sphereTurn_symm q
  obtain ⟨a, b, ⟨ha, ha'⟩, hb, hb'⟩ := C.exists_linkCharts P Q P.preserves' hg hΘ hτ hq
  obtain ⟨S, hS⟩ := exists_isReadIn C hΘ hcol hΦ hτ hq (P.isLinkSeen_link ha')
    (Q.isLinkSeen_link hb')
  exact ⟨_, g, Θ, Φ, q, _, a, b, S, P.preserves', hg, hΘ, hΦ, hτ, hq, ha, ha', hb, hb', hS⟩

variable (H : HasSphereInputs N k)
include H

/-- **There is exactly one map of a link cobordism between marked links.** -/
theorem existsUnique_isCobordismMap (P : Marking X) (Q : Marking Y) (C : OrientedCobordism X Y) :
    ∃! φ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link, IsCobordismMap P Q C φ := by
  obtain ⟨f, g, Θ, Φ, q, τ, a, b, S, hf, hg, hΘ, hΦ, hS⟩ := C.exists_isChartReading P Q
  have hu := isComparison_comparison H.maps H.paths H.independent P.chart a
  have hv := isComparison_comparison H.maps H.paths H.independent b Q.chart
  have hh := isKhRMap_linkMap H.maps S
  refine ⟨_, fun f' g' Θ' q' τ' a' b' S' u' v' h' hf' hΘ' hS' hu' hv' hh' => ?_, fun φ hφ =>
    hφ f g Θ q τ a b S _ _ _ hf hΘ hS hu hv hh⟩
  have hw := isComparison_comparison H.maps H.paths H.independent a a'
  have hw' := isComparison_comparison H.maps H.paths H.independent b b'
  have key := agree_of_isChartReading H.maps H.blind H.turns H.paths H.independent
    P.contMDiff_toBall P.isBoundary_toBall Q.contMDiff_toBall Q.isBoundary_toBall hf hf' hg hΘ hΦ
    hΘ' hS hS' _ _ _ _ hw hw' hh hh'
  have e₁ := (exists_unique_isComparison H.maps H.paths H.independent P.chart a').unique hu'
    (hu.trans H.maps H.paths hw)
  have e₂ := (exists_unique_isComparison H.maps H.paths H.independent b Q.chart).unique hv
    (hw'.trans H.maps H.paths hv')
  rw [e₁, e₂, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ h', ← key]
  rfl

end FurtherTheorems.LinksInSpheres

end
