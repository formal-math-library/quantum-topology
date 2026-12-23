/-
The maps of link cobordisms between links in 3-spheres respect equivalence, gluing and cylinders.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CobordismMap
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Cylinder
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.EquivReading
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.GluedReading

/-!
# Laws of the maps of link cobordisms

The maps of link cobordisms between marked links in 3-spheres depend on the cobordism up to
equivalence only, move both degrees by a fixed amount and compose as the cobordisms do.

## Main results

* `FurtherTheorems.LinksInSpheres.IsCobordismMap.of_isDiffeomorphism`: diffeomorphic cobordisms have
  one map.
* `FurtherTheorems.LinksInSpheres.IsCobordismMap.exists_mem_part`: the change of the degrees.
* `FurtherTheorems.LinksInSpheres.IsCobordismMap.comp`: the map of a gluing is the composite.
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

variable {N : ℕ} {k : Type} [CommRing k] {X Y Z : LinkInSphere}

section Glued

variable {C₁ : OrientedCobordism X Y} {C₂ : OrientedCobordism Y Z} {C : OrientedCobordism X Z}
  {j₁ : C₁.space.carrier → C.space.carrier} {j₂ : C₂.space.carrier → C.space.carrier}
  (hC : C₁.IsGluingBy C₂ C j₁ j₂)
include hC

/-- The first piece of a gluing meets the surface in the first surface. -/
theorem mem_left_iff {w : C₁.space.carrier} :
    j₁ w ∈ C.surface.carrier ↔ w ∈ C₁.surface.carrier := by
  rw [hC.2.1]
  refine ⟨?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rintro (⟨w', hw', h⟩ | ⟨w', hw', h⟩)
  · exact hC.1.injective_left h ▸ hw'
  · obtain ⟨y, rfl, rfl⟩ := (hC.1.eq_iff _ _).1 h.symm
    exact (C₁.mem_outCollar_iff y).2 ((C₂.mem_inCollar_iff y).1 hw')

/-- The second piece of a gluing meets the surface in the second surface. -/
theorem mem_right_iff {w : C₂.space.carrier} :
    j₂ w ∈ C.surface.carrier ↔ w ∈ C₂.surface.carrier := by
  rw [hC.2.1]
  refine ⟨?_, fun h => Or.inr (mem_image_of_mem _ h)⟩
  rintro (⟨w', hw', h⟩ | ⟨w', hw', h⟩)
  · obtain ⟨y, rfl, rfl⟩ := (hC.1.eq_iff _ _).1 h
    exact (C₂.mem_inCollar_iff y).2 ((C₁.mem_outCollar_iff y).1 hw')
  · exact hC.1.injective_right h ▸ hw'

end Glued

variable (H : HasSphereInputs N k)
include H

/-- **Diffeomorphic link cobordisms have one map.** -/
theorem IsCobordismMap.of_isDiffeomorphism {P : Marking X} {Q : Marking Y}
    {C C' : OrientedCobordism X Y}
    {ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier}
    {φ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link} (h : C.IsDiffeomorphism C' ψ)
    (hφ : IsCobordismMap P Q C φ) : IsCobordismMap P Q C' φ := by
  obtain ⟨φ', hφ', -⟩ := existsUnique_isCobordismMap H P Q C'
  obtain ⟨f, g, Θ, Φ, q, τ, a, b, S, hf, -, hΘ, -, hS⟩ := C.exists_isChartReading P Q
  have hu := isComparison_comparison H.maps H.paths H.independent P.chart a
  have hv := isComparison_comparison H.maps H.paths H.independent b Q.chart
  have hh := isKhRMap_linkMap H.maps S
  have h₁ := hφ f g Θ q τ a b S _ _ _ hf hΘ hS hu hv hh
  have h₂ := hφ' f g (ψ ∘ Θ) q τ a b S _ _ _ hf (h.isSlabChart hΘ) ⟨hS.isSphereChart,
    fun t ht hw => hS.off t ht ((h.mem_iff _).1 hw), hS.lower_point, hS.lower_toFun, hS.upper_point,
    hS.upper_toFun, h.isReadIn hΘ hS.isSphereChart hS.isReadIn⟩ hu hv hh
  rwa [h₁, ← h₂]

/-- The map of a link cobordism moves the bidegree by a fixed amount. -/
theorem IsCobordismMap.exists_mem_part {P : Marking X} {Q : Marking Y} {C : OrientedCobordism X Y}
    {φ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link} (hφ : IsCobordismMap P Q C φ) :
    ∃ d : ℤ × ℤ, ∀ p, ∀ x ∈ LinkKhR.part P.chart.link p,
      φ x ∈ LinkKhR.part Q.chart.link (p + d) := by
  obtain ⟨f, g, Θ, Φ, q, τ, a, b, S, hf, -, hΘ, -, hS⟩ := C.exists_isChartReading P Q
  have hh := isKhRMap_linkMap H.maps S
  refine ⟨(0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface), fun p x hx => ?_⟩
  rw [hφ f g Θ q τ a b S _ _ _ hf hΘ hS
    (isComparison_comparison H.maps H.paths H.independent P.chart a)
    (isComparison_comparison H.maps H.paths H.independent b Q.chart) hh]
  exact comparison_mem_part H.maps H.paths H.independent b Q.chart _ _
    (H.maps.mem_part hh p _ (comparison_mem_part H.maps H.paths H.independent P.chart a p x hx))

/-- **The map of a gluing is the composite.** -/
theorem IsCobordismMap.comp {P : Marking X} {Q : Marking Y} {R : Marking Z}
    {C₁ : OrientedCobordism X Y} {C₂ : OrientedCobordism Y Z} {C : OrientedCobordism X Z}
    {j₁ : C₁.space.carrier → C.space.carrier} {j₂ : C₂.space.carrier → C.space.carrier}
    (hC : C₁.IsGluingBy C₂ C j₁ j₂)
    {φ₁ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link}
    {φ₂ : LinkKhR N k Q.chart.link →ₗ[k] LinkKhR N k R.chart.link} (h₁ : IsCobordismMap P Q C₁ φ₁)
    (h₂ : IsCobordismMap Q R C₂ φ₂) : IsCobordismMap P R C (φ₂.comp φ₁) := by
  obtain ⟨hj, hcar, hfr⟩ := id hC
  have := P.preconnectedSpace
  have := Q.preconnectedSpace
  have := R.preconnectedSpace
  obtain ⟨e₁⟩ := C₁.isProduct'
  obtain ⟨e₂⟩ := C₂.isProduct'
  obtain ⟨g, Θ₁, Φ₁, hg, hΘ₁, hcol₁, hΦ₁⟩ := exists_isSlabChart e₁ P.toDiffeo P.preserves'
  obtain ⟨l, Θ₂, Φ₂, hl, hΘ₂, hcol₂, hΦ₂⟩ := exists_isSlabChart e₂ g hg
  obtain ⟨q, hq₁, hq₂⟩ := ((dense_off C₁.surface hΦ₁).inter_of_isOpen_left
    (dense_off C₂.surface hΦ₂) (isOpen_off C₁.surface hΘ₁ hΦ₁)).nonempty_iff.2 ⟨Knot.spherePole⟩
  have hτ := isSphereChart_sphereTurn_symm q
  obtain ⟨a, b, ⟨ha, ha'⟩, hb, hb'⟩ := C₁.exists_linkCharts P Q P.preserves' hg hΘ₁ hτ hq₁
  obtain ⟨c, hc, hc'⟩ := R.exists_linkChart hl hτ fun h => hq₂ 1 (right_mem_Icc.2 zero_le_one)
    (hΘ₂.top q ▸ (C₂.mem_outCollar_iff _).2 h)
  obtain ⟨S, hS⟩ := exists_isReadIn C₁ hΘ₁ hcol₁ hΦ₁ hτ hq₁ (P.isLinkSeen_link ha')
    (Q.isLinkSeen_link hb')
  obtain ⟨T, hT⟩ := exists_isReadIn C₂ hΘ₂ hcol₂ hΦ₂ hτ hq₂ (Q.isLinkSeen_link hb')
    (R.isLinkSeen_link hc')
  have hu := isComparison_comparison H.maps H.paths H.independent P.chart a
  have hv := isComparison_comparison H.maps H.paths H.independent b Q.chart
  have hv' := isComparison_comparison H.maps H.paths H.independent Q.chart b
  have hw := isComparison_comparison H.maps H.paths H.independent c R.chart
  have hh := isKhRMap_linkMap H.maps S
  have hh' := isKhRMap_linkMap H.maps T
  have e₁ := h₁ P.toDiffeo g Θ₁ q _ a b S _ _ _ P.preserves' hΘ₁
    ⟨hτ, hq₁, ha, ha', hb, hb', hS⟩ hu hv hh
  have e₂ := h₂ g l Θ₂ q _ b c T _ _ _ hg hΘ₂ ⟨hτ, hq₂, hb, hb', hc, hc', hT⟩ hv' hw hh'
  obtain ⟨φ, hφ, -⟩ := existsUnique_isCobordismMap H P R C
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1,
      gluedChart (j₁ ∘ Θ₁) (j₂ ∘ Θ₂) (q, t) ∉ C.surface.carrier := fun t ht => by
    rcases le_or_gt t (1 / 2) with h | h
    · rw [gluedChart, if_pos h]
      exact fun hw => hq₁ _ ⟨by linarith [ht.1], by linarith⟩ ((mem_left_iff hC).1 hw)
    · rw [gluedChart, if_neg h.not_ge]
      exact fun hw => hq₂ _ ⟨by linarith, by linarith [ht.2]⟩ ((mem_right_iff hC).1 hw)
  have e := hφ P.toDiffeo l _ q _ a c (S.stack T) _ _ _ P.preserves'
    (hΘ₁.glued hj hcol₁ hΘ₂ hcol₂) ⟨hτ, hoff, ha, ha', hc, hc',
      isReadIn_stack hj hΘ₁ hcol₁ hΘ₂ hcol₂ hcar hfr C₁.mem_outCollar_iff C₂.incoming' hτ hS hT⟩
    hu hw (H.maps.stack hh hh')
  have hid : ∀ z, comparison H.maps H.paths H.independent Q.chart b
      (comparison H.maps H.paths H.independent b Q.chart z) = z := fun z =>
    LinearMap.congr_fun ((comparison_trans H.maps H.paths H.independent b Q.chart b).trans
      (comparison_self H.maps H.paths H.independent b)) z
  suffices h : φ₂.comp φ₁ = φ from h ▸ hφ
  rw [e₁, e₂, e]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hid]

end FurtherTheorems.LinksInSpheres

end
