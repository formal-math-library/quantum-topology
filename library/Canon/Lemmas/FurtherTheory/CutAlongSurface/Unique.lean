/-
A manifold cut along a surface is unique.
-/
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Extension
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.CutAlongSurface

/-!
# Uniqueness of a manifold cut along a surface

Two manifolds cut along the same subset `S` of a Hausdorff space `M` are homeomorphic over `M`, by
one homeomorphism only.  The set `S` is always closed; this is where the cutting map must be
one-to-one near every point.  Once `M` can be cut along `S`, that clause follows from the others.

## Main results

* `Manifold3.IsCutAlongSurface.isClosed`: the surface is closed.
* `Manifold3.IsCutAlongSurface.existsUnique_homeomorph`: uniqueness of the cut manifold.
* `Manifold3.IsCutAlongSurface.isCutAlongSurface_of_clauses`: the other clauses suffice.
-/

open Set Filter Topology TopManifold

namespace Manifold3.IsCutAlongSurface

variable {M X Y : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
  [TopologicalSpace Y] {S : Set M} {π : X → M} {ρ : Y → M}

/-- A surface along which a Hausdorff space can be cut is closed: a point off the surface has one
preimage, and near this preimage the map is one-to-one. -/
theorem isClosed (h : IsCutAlongSurface S π) : IsClosed S := by
  obtain ⟨hK, -, hc, -, hinj, -, htwo, hloc⟩ := h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hfib : ∃ U : Set X, IsOpen U ∧ π ⁻¹' {y} ⊆ U ∧ InjOn π U := by
    rcases (π ⁻¹' {y}).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ⟨∅, isOpen_empty, h0.subset, injOn_empty _⟩
    · obtain ⟨U, hU, hUi⟩ := hloc x
      refine ⟨interior U, isOpen_interior, fun z hz => ?_, hUi.mono interior_subset⟩
      have hx' : π x = y := hx
      have hz' : π z = y := hz
      rw [hinj (show z ∈ (π ⁻¹' S)ᶜ from fun h => hy (hz' ▸ h))
        (show x ∈ (π ⁻¹' S)ᶜ from fun h => hy (hx' ▸ h)) (hz'.trans hx'.symm)]
      exact mem_interior_iff_mem_nhds.2 hU
  obtain ⟨U, hU, hyU, hUi⟩ := hfib
  have hcl : IsClosed (π '' Uᶜ) := (hU.isClosed_compl.isCompact.image hc).isClosed
  refine mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) fun z hz hzS => ?_
  · rintro ⟨x, hx, hxy⟩
    exact hx (hyU hxy)
  · obtain ⟨a, b, hab, hpre⟩ := ncard_eq_two.1 (htwo z hzS)
    have hmem : ∀ c ∈ π ⁻¹' {z}, c ∈ U := fun c hc => by
      by_contra hcU
      exact hz ⟨c, hcU, hc⟩
    have ha : a ∈ π ⁻¹' {z} := hpre ▸ Or.inl rfl
    have hb : b ∈ π ⁻¹' {z} := hpre ▸ Or.inr rfl
    exact hab (hUi (hmem a ha) (hmem b hb) ((mem_singleton_iff.1 ha).trans
      (mem_singleton_iff.1 hb).symm))

/-- From a manifold whose part over `S` is boundary there is a continuous map over `M` to every
compact Hausdorff space which is one-to-one over `M` off `S` and two-to-one over `S`. -/
theorem exists_continuous_over (hX : IsTopologicalManifold 3 X) (hπ : Continuous π)
    (hb : π ⁻¹' S ⊆ boundary 3 X) [CompactSpace Y] [T2Space Y] (hρ : Continuous ρ)
    (hs : Function.Surjective ρ) (hinj : InjOn ρ (ρ ⁻¹' S)ᶜ)
    (htwo : ∀ y ∈ S, (ρ ⁻¹' {y}).ncard = 2) : ∃ f : X → Y, Continuous f ∧ ∀ x, ρ (f x) = π x := by
  have he : IsHomeomorph (Sᶜ.restrictPreimage ρ) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hρ.restrictPreimage,
      hρ.isClosedMap.restrictPreimage _, fun x y hxy => Subtype.ext (hinj x.2 y.2
        (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hs y
    exact ⟨⟨x, show ρ x ∈ Sᶜ from hx ▸ y.2⟩, Subtype.ext hx⟩
  have hfin : ∀ m, (ρ ⁻¹' {m}).Finite := fun m => by
    by_cases hm : m ∈ S
    · exact finite_of_ncard_ne_zero (by rw [htwo m hm]; exact two_ne_zero)
    · refine Set.Subsingleton.finite fun a ha b hb => ?_
      have ha' : ρ a = m := ha
      have hb' : ρ b = m := hb
      exact hinj (fun h => hm (ha' ▸ h)) (fun h => hm (hb' ▸ h)) (ha'.trans hb'.symm)
  have hO : (boundary 3 X)ᶜ ⊆ (π ⁻¹' S)ᶜ := compl_subset_compl.2 hb
  let e := he.homeomorph
  let g : ↥(π ⁻¹' S)ᶜ → Y := fun x => e.symm ⟨π x, x.2⟩
  have hg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
    ((hπ.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨f, hf, -, hfπ⟩ := FurtherTheory.exists_continuous_extension hπ hρ hfin
    ((dense_compl_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).mono hO)
    (fun x W hW => by
      obtain ⟨Φ, hx⟩ := hX.exists_halfSpace_chart x
      exact FurtherTheory.exists_mem_nhds_isPreconnected_inter Φ hx hO hW) hg
    fun x => congrArg Subtype.val (e.apply_symm_apply ⟨π x, x.2⟩)
  exact ⟨f, hf, hfπ⟩

omit [TopologicalSpace M] [T2Space M] in
/-- Two continuous maps over `M` into a Hausdorff space which is one-to-one over `M` off `S` are
equal when the part over `S` is boundary. -/
theorem eq_of_over (hX : IsTopologicalManifold 3 X) (hb : π ⁻¹' S ⊆ boundary 3 X) [T2Space Y]
    (hinj : InjOn ρ (ρ ⁻¹' S)ᶜ) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, ρ (f x) = π x) (h' : ∀ x, ρ (g x) = π x) : f = g := by
  refine Continuous.ext_on ((dense_compl_boundary_of_forall_exists_chart fun x =>
    hX.exists_halfSpace_chart x).mono (compl_subset_compl.2 hb)) hf hg fun x hx => ?_
  refine hinj (fun hS => hx ?_) (fun hS => hx ?_) ((h x).trans (h' x).symm)
  · rwa [mem_preimage, h] at hS
  · rwa [mem_preimage, h'] at hS

/-- Two compact manifolds which are one-to-one over `M` off `S` and two-to-one over `S`, the part
over `S` being boundary, are homeomorphic over `M` by exactly one homeomorphism. -/
theorem existsUnique_homeomorph_of_clauses
    (hπ : CompactSpace X ∧ IsTopologicalManifold 3 X ∧ Continuous π ∧ Function.Surjective π ∧
      InjOn π (π ⁻¹' S)ᶜ ∧ π ⁻¹' S ⊆ boundary 3 X ∧ ∀ y ∈ S, (π ⁻¹' {y}).ncard = 2)
    (hρ : CompactSpace Y ∧ IsTopologicalManifold 3 Y ∧ Continuous ρ ∧ Function.Surjective ρ ∧
      InjOn ρ (ρ ⁻¹' S)ᶜ ∧ ρ ⁻¹' S ⊆ boundary 3 Y ∧ ∀ y ∈ S, (ρ ⁻¹' {y}).ncard = 2) :
    ∃! h : X ≃ₜ Y, ∀ x, ρ (h x) = π x := by
  obtain ⟨hXc, hX, hπc, hπs, hπi, hπb, hπ2⟩ := hπ
  obtain ⟨hYc, hY, hρc, hρs, hρi, hρb, hρ2⟩ := hρ
  have := hX.t2Space
  have := hY.t2Space
  obtain ⟨f, hf, hfπ⟩ := exists_continuous_over hX hπc hπb hρc hρs hρi hρ2
  obtain ⟨g, hg, hgρ⟩ := exists_continuous_over hY hρc hρb hπc hπs hπi hπ2
  have hgf : g ∘ f = id := eq_of_over hX hπb hπi (hg.comp hf) continuous_id
    (fun x => (hgρ (f x)).trans (hfπ x)) fun _ => rfl
  have hfg : f ∘ g = id := eq_of_over hY hρb hρi (hf.comp hg) continuous_id
    (fun y => (hfπ (g y)).trans (hgρ y)) fun _ => rfl
  refine ⟨⟨⟨f, g, congrFun hgf, congrFun hfg⟩, hf, hg⟩, hfπ, fun h hh => Homeomorph.ext fun x => ?_⟩
  exact congrFun (eq_of_over hX hπb hρi h.continuous hf hh hfπ) x

/-- **A manifold cut along a surface is unique**: two manifolds cut along the same surface are
homeomorphic over the manifold which is cut, by exactly one homeomorphism. -/
theorem existsUnique_homeomorph (hπ : IsCutAlongSurface S π) (hρ : IsCutAlongSurface S ρ) :
    ∃! h : X ≃ₜ Y, ∀ x, ρ (h x) = π x := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, -⟩ := hπ
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, -⟩ := hρ
  exact existsUnique_homeomorph_of_clauses ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩
    ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩

omit [T2Space M] in
/-- A space homeomorphic over `M` to a manifold cut along a surface is one. -/
theorem of_homeomorph_over (hπ : IsCutAlongSurface S π) (h : Y ≃ₜ X) (hh : ∀ y, π (h y) = ρ y) :
    IsCutAlongSurface S ρ := by
  obtain ⟨hK, hX, hc, hs, hinj, hb, htwo, hloc⟩ := hπ
  obtain rfl : π ∘ h = ρ := funext hh
  refine ⟨h.symm.compactSpace, hX.of_homeomorph h.symm, hc.comp h.continuous, hs.comp h.surjective,
    fun x hx y hy hxy => h.injective (hinj hx hy hxy), fun x hx => ?_, fun y hy => ?_, fun y => ?_⟩
  · rw [← preimage_boundary h]
    exact hb hx
  · rw [preimage_comp, ← h.image_symm, ncard_image_of_injective _ h.symm.injective, htwo y hy]
  · obtain ⟨U, hU, hUi⟩ := hloc (h y)
    exact ⟨h ⁻¹' U, h.continuous.continuousAt hU, fun a ha b hb hab => h.injective (hUi ha hb hab)⟩

/-- If a Hausdorff space can be cut along `S`, then every map which satisfies the other clauses is
one-to-one near every point and so cuts along `S`. -/
theorem isCutAlongSurface_of_clauses (hπ : IsCutAlongSurface S π)
    (hρ : CompactSpace Y ∧ IsTopologicalManifold 3 Y ∧ Continuous ρ ∧ Function.Surjective ρ ∧
      InjOn ρ (ρ ⁻¹' S)ᶜ ∧ ρ ⁻¹' S ⊆ boundary 3 Y ∧ ∀ y ∈ S, (ρ ⁻¹' {y}).ncard = 2) :
    IsCutAlongSurface S ρ := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, -⟩ := id hπ
  obtain ⟨h, hh, -⟩ := existsUnique_homeomorph_of_clauses hρ ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩
  exact hπ.of_homeomorph_over h hh

end Manifold3.IsCutAlongSurface
