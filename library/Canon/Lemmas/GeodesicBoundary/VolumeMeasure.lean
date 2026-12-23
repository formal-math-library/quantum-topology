/-
The volume measure of a hyperbolic structure with totally geodesic boundary.
-/
import Canon.Lemmas.GeodesicBoundary.GXStructure
import Canon.Lemmas.GeodesicBoundary.Volume
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.FurtherNotions.GeodesicBoundaryVolume

/-!
# The volume measure of a hyperbolic manifold with totally geodesic boundary

A chart of a hyperbolic structure on `M` gives coordinates `(z, t)`, `z = x + i y`, in which the
metric is `(dx² + dy² + dt²) / t²` and the volume form is `dx dy dt / t³`.  The changes of charts
are isometries, so these forms fit together to one measure on `M`.

## Main results

* `ComparisonTheorems.GeodesicBoundary.Atlas.existsUnique_isVolume`: the volume measure exists and is
  unique, and in coordinates it is the integral of `1 / t³`.
* `ComparisonTheorems.GeodesicBoundary.Atlas.measure_univ_eq_volume`: the volume of an orbit space of a
  region of hyperbolic 3-space is the total measure of the manifold.
-/

open MeasureTheory Set Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary.Atlas

/-- **The volume form of a hyperbolic manifold.**  A second countable manifold `M` with a hyperbolic
structure with totally geodesic boundary has exactly one volume measure.  It is the measure that is
`dx dy dt / t³` in the coordinates `(x + i y, t)` of each chart. -/
theorem existsUnique_isVolume {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    (S : Atlas M) :
    (∃! μ, S.IsVolume μ) ∧ ∀ μ, S.IsVolume μ ↔
      ∀ φ ∈ S.atlas, ∀ B ⊆ φ.source, MeasurableSet[borel M] B →
        μ B = ∫⁻ q in (fun x => ((φ x).z, (φ x).t)) '' B, ENNReal.ofReal (1 / q.2 ^ 3) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have ht : ∀ φ ∈ S.toGXStructure.atlas, MeasurableSet φ.target := by
    intro φ hφ
    obtain ⟨_, ⟨g, rfl⟩, U, hU, h⟩ := S.exists_halfSpace _ hφ
    have hside : MeasurableSet (g '' {p : UpperHalfSpace | 0 ≤ p.z.re}) :=
      (g.toHomeomorph.isClosedMap _ (isClosed_le continuous_const
        (Complex.continuous_re.comp continuous_fst_coord))).measurableSet
    exact (hU.measurableSet.inter hside).congr h.symm
  refine ⟨(existsUnique_congr fun μ => forall_mem_toGXStructure).1 <|
    GeodesicVolume.existsUnique_volume S.toGXStructure.isOpen_source ht
      S.toGXStructure.exists_mem_source S.toGXStructure.transition, fun μ => ?_⟩
  refine forall₂_congr fun φ hφ => forall₃_congr fun B hB hBm => ?_
  have hs : MeasurableSet (φ '' B) :=
    GeodesicVolume.measurableSet_image (φ := S.chart hφ) (ht _ hφ) hB hBm
  rw [volume_eq_lintegral hs, image_image]
  rfl

/-- **The volume of a quotient structure is the total volume of its manifold**: let `M` be the orbit
space of a region, and let the projection be near each point an isometry in the charts of the
hyperbolic structure `S`. Then the volume measure of `S` gives `M` the volume of the quotient
structure. -/
theorem measure_univ_eq_volume {M : Type*} [TopologicalSpace M] {S : Atlas M}
    {μ : @Measure M (borel M)} (hμ : S.IsVolume μ) {Q : GeodesicBoundaryStructure M}
    (hQ : S.IsDevelopingMap (regionProj Q) Subtype.val) :
    μ univ = GeodesicBoundaryStructure.volume Q := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hμ' := forall_mem_toGXStructure.2 hμ
  have hdev : ∀ x : Q.domain, ∀ φ ∈ S.toGXStructure.atlas, regionProj Q x ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in nhds x, φ (regionProj Q y) = g y := by
    intro x φ hφ hx
    obtain ⟨g, hg⟩ := hQ.isDevelopment x _ hφ hx
    refine ⟨g.symm, hg.mono fun y hy => ?_⟩
    rw [show (y : UpperHalfSpace) = g (φ (regionProj Q y)) from hy]
    exact (g.symm_apply_apply _).symm
  refine le_antisymm ?_ (iSup₂_le fun B hB => ?_)
  · let := Q.domainAction
    have : ContinuousConstSMul Q.Γ Q.domain :=
      ⟨fun g => (g.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
      Q.isQuotientCoveringMap_mk.disjoint
    have hF₁ : ∀ x ∈ Q.domain, ∃! y, y ∈ Subtype.val '' F ∧ ∃ g ∈ Q.Γ, g x = y := by
      intro x hx
      obtain ⟨g, hg, huniq⟩ := hF ⟨x, hx⟩
      refine ⟨g.1 x, ⟨⟨_, hg, rfl⟩, g, g.2, rfl⟩, ?_⟩
      rintro _ ⟨⟨y, hy, hyk⟩, k, hk, rfl⟩
      have h : (⟨k, hk⟩ : Q.Γ) • (⟨x, hx⟩ : Q.domain) = y := Subtype.ext hyk.symm
      rw [← huniq ⟨k, hk⟩ (show _ ∈ F by rwa [h])]
    have hFD : Subtype.val '' F ⊆ Q.domain := Subtype.coe_image_subset _ _
    rw [GeodesicVolume.measure_univ_eq_volume_of_orbits S.toGXStructure.isOpen_source
      S.toGXStructure.exists_mem_source hμ' Q hdev (Q.isClosed.measurableSet.subtype_image hFm) hFD
      hF₁]
    refine le_iSup₂ (f := fun B _ => volume B) (Subtype.val '' F)
      ⟨Q.isClosed.measurableSet.subtype_image hFm, hFD, fun g hg h1 => ?_⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hgx
    exact h1 (Q.free g hg x ((hF₁ x (hFD hx)).unique ⟨hgx, g, hg, rfl⟩ ⟨hx, 1, one_mem _, rfl⟩))
  · rw [← GeodesicVolume.measure_image_eq_volume S.toGXStructure.isOpen_source
      S.toGXStructure.exists_mem_source hμ' Q.isClosed.measurableSet (regionProj Q).continuous hdev
      hB.1 hB.2.1 fun x hx y hy hxy => ?_]
    · exact measure_mono (subset_univ _)
    · obtain ⟨g, hg, h⟩ := (GeodesicVolume.mk_eq_mk_iff Q).1 (Q.homeomorph.symm.injective hxy)
      obtain rfl : g = 1 := by
        by_contra h1
        exact Set.disjoint_left.1 (hB.2.2 g hg h1) ⟨x, hx, h⟩ hy
      exact Subtype.ext h

end ComparisonTheorems.GeodesicBoundary.Atlas
