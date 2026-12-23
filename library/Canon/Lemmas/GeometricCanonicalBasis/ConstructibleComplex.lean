import Canon.Lemmas.GeometricCanonicalBasis.Constructible
import Canon.Lemmas.GeometricCanonicalBasis.ExactFive
import Canon.Lemmas.GeometricCanonicalBasis.Truncation

/-!
# Constructible complexes

On a noetherian scheme the constructible complexes form a triangulated subcategory of the bounded
below derived category of sheaves of `ℚ̄_ℓ`-modules, and inverse images of constructible complexes
are constructible.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- The zero complex is constructible. -/
theorem isConstructible_of_isZero_complex {K : AdicComplex ℓ X} (hK : IsZero K) :
    K.IsConstructible :=
  ⟨⟨0, Plus.TStructure.t.isLE_of_isZero hK 0⟩,
    fun _ ↦ isConstructible_of_isZero (Functor.map_isZero _ hK)⟩

instance :
    ObjectProperty.IsClosedUnderIsomorphisms (AdicComplex.IsConstructible (ℓ := ℓ) (X := X)) :=
  ⟨fun e hK ↦ isConstructible_complex_of_iso e hK⟩

instance :
    ObjectProperty.IsClosedUnderFiniteProducts (AdicComplex.IsConstructible (ℓ := ℓ) (X := X)) :=
  isClosedUnderFiniteProducts_of_homology AdicSheaf.IsConstructible

instance [NoetherianSpace X] :
    ObjectProperty.IsTriangulated (AdicComplex.IsConstructible (ℓ := ℓ) (X := X)) :=
  isTriangulated_of_homology AdicSheaf.IsConstructible

/-- If the inverse images of the cohomology sheaves of a bounded complex lie in a class of sheaves,
then so do the cohomology sheaves of its inverse image. -/
theorem isLE_and_forall_pullback (f : Y ⟶ X) {P : AdicSheaf ℓ X → Prop}
    (Q : ObjectProperty (AdicSheaf ℓ Y)) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ F, P F → Q ((AdicSheaf.pullback ℓ f).obj F)) {K : AdicComplex ℓ X}
    (hK : (∃ n : ℤ, K.IsLE n) ∧ ∀ i, P ((Plus.homologyFunctor _ i).obj K)) :
    (∃ n : ℤ, ((AdicComplex.pullback ℓ f).obj K).IsLE n) ∧
      ∀ i, Q ((Plus.homologyFunctor _ i).obj ((AdicComplex.pullback ℓ f).obj K)) := by
  have e (n : ℤ) := (AdicComplex.pullbackHomologyIso ℓ f n).app K
  obtain ⟨⟨n, hn⟩, hK⟩ := hK
  exact ⟨⟨n, (plus_isLE_iff _ n).2 fun i hi ↦ (Functor.map_isZero _
    ((plus_isLE_iff _ n).1 hn i hi)).of_iso (e i)⟩, fun i ↦ Q.prop_of_iso (e i).symm (h _ (hK i))⟩

/-- Inverse images of constructible complexes are constructible. -/
theorem AdicComplex.IsConstructible.pullback {K : AdicComplex ℓ X} (hK : K.IsConstructible)
    (f : Y ⟶ X) : ((AdicComplex.pullback ℓ f).obj K).IsConstructible :=
  isLE_and_forall_pullback f AdicSheaf.IsConstructible (fun _ hF ↦ hF.pullback f) hK

end ComparisonTheorems.GeometricCanonicalBasis
