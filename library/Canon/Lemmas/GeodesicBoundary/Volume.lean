/-
The volume of a hyperbolic atlas with totally geodesic boundary.
-/
import Canon.Lemmas.GeodesicBoundary.ChartMeasure
import Canon.Lemmas.Hyperbolic.GeodesicBoundaryHalfSpace
import Canon.Lemmas.Hyperbolic.HausdorffVolume

/-!
# The volume of an atlas of hyperbolic charts

Let `A` be an atlas of a space `M` by charts in hyperbolic 3-space whose changes are isometries near
each point.  There is exactly one Borel measure on `M` that each chart carries to the hyperbolic
volume.  If `M` is the orbit space of a region `D` by a group `Γ` of isometries, and the projection
of `D` is near each point an isometry in the charts, then the measure of `M` is the volume of any
Borel set with exactly one point in each orbit.

* `ComparisonTheorems.GeodesicVolume.existsUnique_volume`: the measure.
* `ComparisonTheorems.GeodesicVolume.measure_image_eq_volume`: the measure of a part of `M`.
* `ComparisonTheorems.GeodesicVolume.measure_univ_eq_volume_of_orbits`: the total measure.
-/

open Set MeasureTheory Topology Filter Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicVolume

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- An isometry of hyperbolic 3-space preserves the volume of every set. -/
theorem volume_image_isometryEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (s : Set UpperHalfSpace) : volume (g '' s) = volume s :=
  volume_image_of_dist_eq fun x _ y _ => g.dist_eq x y

/-- **The volume of a hyperbolic atlas**: exactly one Borel measure is carried by each chart to the
hyperbolic volume. -/
theorem existsUnique_volume [SecondCountableTopology M] (ho : ∀ φ ∈ A, IsOpen φ.source)
    (ht : ∀ φ ∈ A, MeasurableSet φ.target) (hc : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source)
    (htr : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) :
    ∃! μ : Measure M, ∀ φ ∈ A, ∀ s ⊆ φ.source, MeasurableSet s → μ s = volume (φ '' s) := by
  obtain ⟨μ, hμ⟩ := exists_chartMeasure (ν := (volume : Measure UpperHalfSpace)) ho ht hc
    fun φ hφ ψ hψ x hx => by
      obtain ⟨g, hg⟩ := htr φ hφ ψ hψ x hx
      exact ⟨g, volume_image_isometryEquiv g, hg⟩
  exact ⟨μ, hμ, fun μ' hμ' => chartMeasure_ext ho hc hμ' hμ⟩

/-- **The volume of a part of a hyperbolic atlas**: let `p : D → M` be near each point an isometry
in the charts, and let `F ⊆ D` be a Borel set on which `p` is injective.  Then the measure of `p(F)`
is the hyperbolic volume of `F`. -/
theorem measure_image_eq_volume (ho : ∀ φ ∈ A, IsOpen φ.source)
    (hc : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source)
    {μ : Measure M} (hμ : ∀ φ ∈ A, ∀ s ⊆ φ.source, MeasurableSet s → μ s = volume (φ '' s))
    {D : Set UpperHalfSpace} (hD : MeasurableSet D) {p : D → M} (hp : Continuous p)
    (hdev : ∀ x : D, ∀ φ ∈ A, p x ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, φ (p y) = g y)
    {F : Set UpperHalfSpace} (hF : MeasurableSet F) (hFD : F ⊆ D)
    (hinj : InjOn p (Subtype.val ⁻¹' F)) : μ (p '' (Subtype.val ⁻¹' F)) = volume F := by
  have hval : ∀ s : Set D, MeasurableSet s →
      (volume : Measure UpperHalfSpace).comap Subtype.val s = volume (Subtype.val '' s) :=
    fun s hs => Measure.comap_apply _ Subtype.val_injective (fun t ht => hD.subtype_image ht) _ hs
  rw [measure_image_eq_of_injOn (μ := μ) (ν := (volume : Measure UpperHalfSpace).comap Subtype.val)
    (fun x => ?_) (measurable_subtype_coe hF) hinj, hval _ (measurable_subtype_coe hF),
    Subtype.image_preimage_coe, inter_eq_right.2 hFD]
  obtain ⟨φ, hφ, hx⟩ := hc (p x)
  obtain ⟨g, hg⟩ := hdev x φ hφ hx
  refine ⟨_, inter_mem hg (hp.continuousAt.preimage_mem_nhds ((ho φ hφ).mem_nhds hx)),
    fun s hs hsm => ?_⟩
  have hsφ : p '' s ⊆ φ.source := image_subset_iff.2 fun y hy => (hs hy).2
  have himg : φ '' (p '' s) = g '' (Subtype.val '' s) := by
    rw [image_image, image_image]
    exact image_congr fun y hy => (hs hy).1
  have hm : MeasurableSet (p '' s) := by
    have h1 : MeasurableSet (g '' (Subtype.val '' s)) :=
      g.toHomeomorph.measurableEmbedding.measurableSet_image.2 (hD.subtype_image hsm)
    have h2 : p '' s =
        Subtype.val '' ((fun y : φ.source => φ y) ⁻¹' (g '' (Subtype.val '' s))) := by
      rw [← himg]
      ext m
      constructor
      · exact fun hm => ⟨⟨m, hsφ hm⟩, ⟨m, hm, rfl⟩, rfl⟩
      · rintro ⟨⟨m, hm⟩, ⟨m', hm', e⟩, rfl⟩
        obtain rfl : m' = m := φ.injOn (hsφ hm') hm e
        exact hm'
    rw [h2]
    exact (ho φ hφ).measurableSet.subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 φ.continuousOn).measurable h1)
  exact ⟨hm, by rw [hμ φ hφ _ hsφ hm, himg, volume_image_isometryEquiv, hval s hsm]⟩

/-- Two points of the region of a quotient structure have the same projection exactly when an
element of the group maps one to the other. -/
theorem mk_eq_mk_iff {N : Type*} [TopologicalSpace N] (Q : GeodesicBoundaryStructure N)
    {x y : Q.domain} :
    Quot.mk (fun x y : Q.domain => ∃ g ∈ Q.Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace)) x =
      Quot.mk _ y ↔ ∃ g ∈ Q.Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace) := by
  let := Q.domainAction
  rw [eq_comm, Q.isQuotientCoveringMap_mk.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.1, g.2, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, hg⟩, Subtype.ext h⟩

/-- **The volume of an atlas and of the orbit space agree**: let the projection of the region of a
quotient structure to `M` be near each point an isometry in the charts.  Then the measure of `M` is
the hyperbolic volume of every Borel subset of the region with exactly one point in each orbit. -/
theorem measure_univ_eq_volume_of_orbits (ho : ∀ φ ∈ A, IsOpen φ.source)
    (hc : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source) {μ : Measure M}
    (hμ : ∀ φ ∈ A, ∀ s ⊆ φ.source, MeasurableSet s → μ s = volume (φ '' s))
    (Q : GeodesicBoundaryStructure M)
    (hdev : ∀ x : Q.domain, ∀ φ ∈ A, Q.homeomorph.symm (Quot.mk _ x) ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ᶠ y in 𝓝 x, φ (Q.homeomorph.symm (Quot.mk _ y)) = g y)
    {F : Set UpperHalfSpace} (hF : MeasurableSet F) (hFD : F ⊆ Q.domain)
    (hF1 : ∀ x ∈ Q.domain, ∃! y, y ∈ F ∧ ∃ g ∈ Q.Γ, g x = y) : μ univ = volume F := by
  rw [← measure_image_eq_volume ho hc hμ Q.isClosed.measurableSet
    (p := fun x => Q.homeomorph.symm (Quot.mk _ x))
    (Q.homeomorph.symm.continuous.comp continuous_quot_mk) hdev hF hFD fun x hx y hy hxy => ?_]
  · refine congrArg μ (eq_univ_of_forall fun m => ?_).symm
    obtain ⟨x, hx⟩ := Quot.mk_surjective (Q.homeomorph m)
    obtain ⟨y, hyF, g, hg, hgy⟩ := (hF1 x x.2).exists
    exact ⟨⟨y, hFD hyF⟩, hyF, (Q.homeomorph.symm_apply_eq).2
      (hx ▸ ((mk_eq_mk_iff Q).2 ⟨g, hg, hgy⟩).symm)⟩
  · exact Subtype.ext ((hF1 x x.2).unique ⟨hx, 1, one_mem _, rfl⟩
      ⟨hy, (mk_eq_mk_iff Q).1 (Q.homeomorph.symm.injective hxy)⟩)

end ComparisonTheorems.GeodesicVolume
