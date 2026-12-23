import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation
import Canon.Published2.HyperbolicDeformation.PeripheralPair

/-!
# Meridians and longitudes as isometries of hyperbolic space

In the proofs the meridian and the longitude of a torus at the end of a hyperbolic manifold are
elements of the group of isometries that uniformizes the manifold.  They are the official peripheral
pair for hyperbolic space as the universal covering of the manifold.  The proofs take the first
circle of the torus as the longitude and the second as the meridian.

## Main definition

* `Published2.Links.HyperbolicStructures.hyperbolicCovering`: hyperbolic space as the universal
  covering.

## Main result

* `Published2.Links.HyperbolicStructures.isPeripheralPair_iff`: the pairs agree.
-/

open Canon Published2.HyperbolicDeformation

namespace Published2.Links.HyperbolicStructures

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- Hyperbolic space as the universal covering of a space that is uniformized by a group of
isometries. -/
@[reducible] noncomputable def hyperbolicCovering {X : Type*} [TopologicalSpace X]
    (hΓ : IsUniformizingGroup Γ X) (φ : X ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :
    Hyperbolic.UniversalCovering X where
  E := UpperHalfSpace3
  Γ := Γ
  homeomorph := φ
  isQuotientCoveringMap :=
    have := hΓ.properlyDiscontinuous
    have := isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  simplyConnectedSpace := inferInstance
  base := φ.symm (Quotient.mk _ default)
  basePoint := default
  homeomorph_base := φ.apply_symm_apply _

/-- **The meridians and longitudes agree**, up to the order of the circles of the torus. -/
theorem isPeripheralPair_iff {ι M : Type*} [TopologicalSpace M] {U : Set M}
    (hΓ : IsUniformizingGroup Γ U) {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    {e : ι → Torus → M} {i : ι} {m l : Γ} :
    Canon.IsPeripheralPair e φ i m l ↔
      IsPeripheralPair (hyperbolicCovering hΓ φ) Subtype.val (fun z => e i z.swap) m l := by
  constructor
  · rintro ⟨H, w, h0, hw, h1⟩
    exact ⟨w.comp ⟨Prod.swap, continuous_swap⟩,
      H.comp ⟨fun z => (z.1.swap, z.2), by fun_prop⟩, fun x y => ⟨(hw y x).2, (hw y x).1⟩,
      fun z => h0 z.swap, fun x y => h1 y x⟩
  · rintro ⟨F, H, hF, h0, h1⟩
    exact ⟨H.comp ⟨fun z => (z.1.swap, z.2), by fun_prop⟩, F.comp ⟨Prod.swap, continuous_swap⟩,
      fun z => h0 z.swap, fun s t => ⟨(hF t s).2, (hF t s).1⟩, fun s t => h1 t s⟩

end Published2.Links.HyperbolicStructures
