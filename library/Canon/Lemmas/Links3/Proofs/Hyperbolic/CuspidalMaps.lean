import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Published3.Hyperbolic.CuspidalMaps

/-!
# Maps between hyperbolic manifolds with their cusp points

The proofs have three maps between hyperbolic spaces or manifolds with cusp points: the map that a
Möbius transformation induces from the space of a group to that of a conjugate group, the
translation by an element of the group, and the map of a manifold to its cusp compactification.
They are the official `Published3.cuspidalMap`, twice, and `Published3.toCuspCompactification`.

## Main results

* `Published3.Links.CuspidalMaps.map_eq_cuspidalMap`, and `Published3.Links.CuspidalMaps.conj_mem`:
  if the group preserves the orientation, the official map is defined whenever that of the proofs is
* `Published3.Links.CuspidalMaps.translate_eq_cuspidalMap`
* `Published3.Links.CuspidalMaps.toCompactification_eq`
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published3.Links.CuspidalMaps

variable {Γ Γ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- If a Möbius transformation `g` conjugates the Möbius transformations in `Γ` to those in `Γ'`
and `Γ` preserves the orientation, then `g Γ g⁻¹` is contained in `Γ'`. -/
theorem conj_mem (hΓ : Γ ≤ moebius.range) {g : SL(2, ℂ)}
    (hg : ∀ h, moebius h ∈ Γ ↔ moebius (g * h * g⁻¹) ∈ Γ') (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hγ : γ ∈ Γ) : moebius g * γ * (moebius g)⁻¹ ∈ Γ' := by
  obtain ⟨h, rfl⟩ := hΓ hγ
  simpa using (hg h).1 hγ

/-- **The map by a Möbius transformation** of the proofs is the official one, whenever both are
defined. -/
theorem map_eq_cuspidalMap (g : SL(2, ℂ))
    (hg : ∀ h, moebius h ∈ Γ ↔ moebius (g * h * g⁻¹) ∈ Γ')
    (h : ∀ γ ∈ Γ, moebius g * γ * (moebius g)⁻¹ ∈ Γ') :
    CuspidalHalfSpace.map g hg = cuspidalMap g h := by
  ext (x | p) <;> rfl

/-- **The translation** by an element of the group is the official map by this element. -/
theorem translate_eq_cuspidalMap (g : SL(2, ℂ)) (hg : moebius g ∈ Γ) :
    CuspidalHalfSpace.translate g hg =
      cuspidalMap g fun _ hγ => Γ.mul_mem (Γ.mul_mem hg hγ) (Γ.inv_mem hg) :=
  map_eq_cuspidalMap g _ _

/-- **The map of a complete hyperbolic manifold to its cusp compactification** is the official
one. -/
theorem toCompactification_eq {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    S.toCompactification = toCuspCompactification S :=
  rfl

end Published3.Links.CuspidalMaps
