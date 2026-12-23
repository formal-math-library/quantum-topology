/-
Principal open subsets of affine open subschemes.
-/
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Principal open subsets

The subsets `f ≠ 0` of affine open subschemes, for functions `f`. We show that two affine open
subschemes have small common subsets of this kind.

## Main results

* `isLocalization_away_of_range`: the functions on an affine open subscheme of the form `f ≠ 0`.
* `exists_basicOpen_eq_le`: common principal open subsets of two affine open subschemes.
* `exists_preimage_basicOpen`: principal open subsets in terms of a chart.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The functions on an affine open subscheme of the form `h ≠ 0`. -/
theorem isLocalization_away_of_range {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {h : A}
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A R)))]
    (hr : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A R))) =
      {x : PrimeSpectrum A | h ∉ x.asIdeal}) : IsLocalization.Away h R := by
  let S := Localization.Away h
  let e := IsOpenImmersion.isoOfRangeEq (Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (Spec.map (CommRingCat.ofHom (algebraMap A S)))
    (hr.trans (PrimeSpectrum.localization_away_comap_range S h).symm)
  let φ : CommRingCat.of S ⟶ .of R := Spec.preimage e.hom
  have hφ : Spec.map φ = e.hom := Spec.map_preimage _
  have hφ' : CommRingCat.ofHom (algebraMap A S) ≫ φ = CommRingCat.ofHom (algebraMap A R) :=
    Spec.map_injective (by rw [Spec.map_comp, hφ, IsOpenImmersion.isoOfRangeEq_hom_fac])
  have hb : Function.Bijective φ.hom := isIso_SpecMap_iff.1 (hφ ▸ inferInstance)
  let ψ : S →ₐ[A] R := ⟨φ.hom, fun a ↦ congr($(hφ').hom a)⟩
  exact IsLocalization.isLocalization_of_algEquiv (.powers h) (AlgEquiv.ofBijective ψ hb)

/-- Principal open subsets of a principal open subset are principal. -/
theorem exists_basicOpen_eq_basicOpen {X : Scheme.{u}} {V W : X.Opens} (hV : IsAffineOpen V)
    {g : Γ(X, V)} (h : W = X.basicOpen g) (a : Γ(X, W)) :
    ∃ g' : Γ(X, V), X.basicOpen g' = X.basicOpen a := by
  subst h
  exact hV.basicOpen_basicOpen_is_basicOpen g a

/-- Two affine open subschemes have a common principal open subset in every neighbourhood of a
common point. -/
theorem exists_basicOpen_eq_le {X : Scheme.{u}} {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {x : X} (hxU : x ∈ U) (hxV : x ∈ V) {W : X.Opens} (hxW : x ∈ W) :
    ∃ (f : Γ(X, U)) (g : Γ(X, V)), X.basicOpen f = X.basicOpen g ∧ x ∈ X.basicOpen f ∧
      X.basicOpen f ≤ W := by
  obtain ⟨f, g, h, hx⟩ := exists_basicOpen_le_affine_inter hU hV x ⟨hxU, hxV⟩
  obtain ⟨a, ha, hxa⟩ := (hU.basicOpen f).exists_basicOpen_le ⟨x, hxW⟩ hx
  obtain ⟨f', hf'⟩ := exists_basicOpen_eq_basicOpen hU rfl a
  obtain ⟨g', hg'⟩ := exists_basicOpen_eq_basicOpen hV h a
  exact ⟨f', g', hf'.trans hg'.symm, hf' ▸ hxa, hf' ▸ ha⟩

/-- Principal open subsets of a chart. -/
theorem exists_preimage_basicOpen {B : Type u} [CommRing B] {X : Scheme.{u}} (t : Spec (.of B) ⟶ X)
    [IsOpenImmersion t] (f : Γ(X, t.opensRange)) :
    ∃ h : B, t ⁻¹' (X.basicOpen f) = {x : PrimeSpectrum B | h ∉ x.asIdeal} := by
  have key (U : (Spec (.of B)).Opens) (hU : U = ⊤) (s : Γ(Spec (.of B), U)) :
      ∃ h : B, (Spec (.of B)).basicOpen s = PrimeSpectrum.basicOpen h := by
    subst hU
    exact ⟨_, basicOpen_eq_of_affine' s⟩
  obtain ⟨h, hh⟩ := key _ t.preimage_opensRange (t.app _ f)
  exact ⟨h, congrArg SetLike.coe ((Scheme.preimage_basicOpen t f).trans hh)⟩

end ComparisonTheorems.GeometricCanonicalBasis
