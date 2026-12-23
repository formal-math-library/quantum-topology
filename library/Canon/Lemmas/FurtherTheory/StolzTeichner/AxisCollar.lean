import Canon.FurtherTheory.StolzTeichner.Bordism
import Canon.Lemmas.FurtherTheory.StolzTeichner.Axis

/-!
# Collars from axes

## Main definitions

* `FurtherTheory.Collar.ofAxis`: a family of surfaces with an axis that separates two sides, as a
  collar.

## Main results

* `FurtherTheory.Collar.isMap_ofAxis`: the maps between such collars.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S : CSManifold.{0}}

namespace Collar

/-- A family of surfaces with an axis that separates two sides, as a collar. -/
def ofAxis (Y : EuclideanFamily S) {C : Set Y.total.space} (h : Y.IsAxis C)
    (hC : IsProperMap fun y : C => Y.proj y) (plus minus : Opens Y.total.space)
    (hd : Disjoint (plus : Set Y.total.space) minus) (hc : Cᶜ = (plus : Set Y.total.space) ∪ minus)
    (hC' : C ⊆ closure (plus : Set Y.total.space) ∩ closure minus) : Collar S where
  toEuclideanFamily := Y
  core := h.core
  incl := h.incl
  isEmbedding_incl := h.isEmbedding_incl
  evenDim_core := rfl
  oddDim_core := rfl
  z_eq_zbar c hc := sub_eq_zero.1
    ((map_sub (h.incl.pullback c.domain).toAlgHom _ _).symm.trans (h.isAxial_incl c hc))
  isProperMap_core := hC
  plus := plus
  minus := minus
  disjoint_sides := hd
  compl_core := (congrArg compl h.range_incl).trans hc
  core_subset_closure := h.range_incl.subset.trans hC'

/-- An isometry that is defined near the core of a collar and maps the core to an axis and the sides
to the two sides of the axis is a map of collars. -/
theorem isMap_ofAxis {S' : CSManifold.{0}} {f : Hom S' S} {Y' : Collar S'} {Y : EuclideanFamily S}
    {C : Set Y.total.space} {h : Y.IsAxis C} {plus minus : Opens Y.total.space} {hC hd hc hC'}
    {φ : LocalHom Y'.total Y.total} (hφ : EuclideanFamily.IsIsometry f Y'.toEuclideanFamily Y φ)
    (hφ₀ : ∀ y, Y'.incl y ∈ φ.domain) (hφC : ∀ y, φ.map ⟨Y'.incl y, hφ₀ y⟩ ∈ C)
    (h0 : Y.IsAxial (φ.map.comp (Y'.incl.lift hφ₀))) (hp : φ.image Y'.plus ⊆ plus)
    (hm : φ.image Y'.minus ⊆ minus) : IsMap f Y' (ofAxis Y h hC plus minus hd hc hC') φ :=
  have ⟨g, hg, _⟩ := h.existsUnique_comp_eq hφC h0
  ⟨hφ, ⟨hφ₀, g, hg.symm⟩, hp, hm⟩

end Collar

end FurtherTheory

end
