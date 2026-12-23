import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriek

/-!
# Direct images with compact support are linear

The extension by zero and the direct image with compact support are linear functors, and so are
their restrictions to constructible complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Y : Scheme.{u}}

instance (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) [KeepsConstructible F]
    [F.Linear (PadicAlgCl ℓ)] : (restrictConstructible F).Linear (PadicAlgCl ℓ) :=
  linear_lift _ _ (ObjectProperty.ι _ ⋙ F) _

instance (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] :
    (AdicComplex.extendByZero ℓ j).Linear (PadicAlgCl ℓ) :=
  linear_of_adjunction _ (AdicComplex.extendByZeroAdjunction ℓ j)

instance (f : X ⟶ Y) [h : IsCompactifiable ℓ k f] :
    (AdicComplex.lowerShriek ℓ k f).Linear (PadicAlgCl ℓ) :=
  inferInstanceAs ((AdicComplex.extendByZero ℓ h.nonempty_compactification.some.ι ⋙
    AdicComplex.pushforward ℓ h.nonempty_compactification.some.π).Linear (PadicAlgCl ℓ))

end ComparisonTheorems.GeometricCanonicalBasis
