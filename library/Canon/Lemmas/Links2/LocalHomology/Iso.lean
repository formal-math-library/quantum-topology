/-
Formulas for the isomorphisms of local homology.
-/
import Canon.Published2.LocalHomology

/-!
# The isomorphisms of local homology as induced maps

Excision and homeomorphisms act on local homology as maps of pairs.  The isomorphism along a chart
is determined by its composite with excision to the source of the chart.

## Main results

* `Published2.LocalHomology.excisionIso_hom`, `Published2.LocalHomology.homeomorphIso_hom`: the two
  isomorphisms as maps induced by maps of pairs.
* `Published2.LocalHomology.excisionIso_hom_comp_chartIso_hom`: the isomorphism along a chart, after
  excision to the source, is induced by the chart.
-/

universe u

open CategoryTheory Limits TopCat

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R]

/-- The projection of the singular chains of a space onto its chains modulo those of the empty
subspace gives, on homology, the isomorphism of absolute homology with the relative homology. -/
theorem absoluteIso_hom_comp_relativeSingularHomologyIso_hom (M : TopCat.{u}) (n : ℕ) :
    (absoluteIso R M n).hom ≫ (relativeSingularHomologyIso R (pair M ∅).hom n).hom =
      HomologicalComplex.homologyMap (cokernel.π ((singularChainFunctor R).map (pair M ∅).hom)) n :=
  (Category.assoc _ _ _).trans
    ((congrArg (HomologicalComplex.homologyMap _ n ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))

/-- The excision isomorphism is induced by the inclusion of pairs `(U, U ∖ K) → (M, M ∖ K)`. -/
theorem excisionIso_hom {M : TopCat.{u}} {K U : Set M} (h : closure K ⊆ interior U) (n : ℤ) :
    (excisionIso R h n).hom = (relativeSingularHomologyFunctor R n).map
      (pairMap (A := (Subtype.val ⁻¹' K : Set U)ᶜ) (B := Kᶜ)
        (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of U ⟶ M) fun _ hx => hx) := rfl

/-- A homeomorphism that carries `K` onto `L` carries the complement of `K` into that of `L`. -/
theorem mapsTo_compl_of_image_eq {M N : Type*} {K : Set M} {L : Set N} (e : M ≃ N)
    (h : e '' K = L) : Set.MapsTo e Kᶜ Lᶜ := fun x hx hex => hx (by
  obtain ⟨y, hy, hxy⟩ := h.symm.subset hex
  rwa [← e.injective hxy])

/-- The isomorphism of a homeomorphism is induced by it as a map of pairs. -/
theorem homeomorphIso_hom {M N : TopCat.{u}} {K : Set M} {L : Set N} (e : M ≃ₜ N) (h : e '' K = L)
    (n : ℤ) :
    (homeomorphIso R e h n).hom = (relativeSingularHomologyFunctor R n).map
      (pairMap (isoOfHomeo e).hom (mapsTo_compl_of_image_eq e.toEquiv h)) := rfl

/-- The inverse of the isomorphism of a homeomorphism is induced by the inverse homeomorphism. -/
theorem homeomorphIso_inv {M N : TopCat.{u}} {K : Set M} {L : Set N} (e : M ≃ₜ N) (h : e '' K = L)
    (h' : e.symm '' L = K) (n : ℤ) :
    (homeomorphIso R e h n).inv = (relativeSingularHomologyFunctor R n).map
      (pairMap (isoOfHomeo e).inv (mapsTo_compl_of_image_eq e.symm.toEquiv h')) := rfl

variable {M F : TopCat.{u}} {A : Set M} {B : Set F} (e : OpenPartialHomeomorph M F) (h : e '' A = B)
  (hA : closure A ⊆ e.source)

include h hA in
/-- A chart that carries `A` onto `B` carries the points of its source outside `A` to points outside
`B`. -/
theorem mapsTo_domRestrict_compl :
    Set.MapsTo (e.source.domRestrict e) (Subtype.val ⁻¹' A)ᶜ Bᶜ := by
  intro x hx hex
  obtain ⟨y, hy, hxy⟩ := h.symm.subset hex
  exact hx (Set.mem_of_eq_of_mem (e.injOn (hA (subset_closure hy)) x.2 hxy).symm hy : x.1 ∈ A)

/-- The isomorphism along a chart, after excision to the source of the chart, is induced by the
chart as a map of pairs from its source to the model space. -/
theorem excisionIso_hom_comp_chartIso_hom (hB : closure B ⊆ e.target) (n : ℤ) :
    (excisionIso R (e.open_source.interior_eq.symm ▸ hA) n).hom ≫ (chartIso R e h hA hB n).hom =
      (relativeSingularHomologyFunctor R n).map
        (pairMap (X := of e.source) (ofHom ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩)
          (mapsTo_domRestrict_compl e h hA)) := by
  rw [chartIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, homeomorphIso_hom,
    excisionIso_hom]
  exact ((relativeSingularHomologyFunctor R n).map_comp _ _).symm

end Published2.LocalHomology
