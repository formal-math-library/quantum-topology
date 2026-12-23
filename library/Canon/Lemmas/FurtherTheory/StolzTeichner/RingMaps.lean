import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# Maps of ring spectra

A map of orthogonal ring spectra is determined by its components.
-/

open CategoryTheory FurtherNotions

namespace FurtherTheory

/-- Maps of orthogonal ring spectra with the same components are equal. -/
theorem orthogonalRing_hom_ext {A B : OrthogonalRing} {φ ψ : A ⟶ B}
    (h : ∀ n x, φ.f n x = ψ.f n x) : φ = ψ := by
  obtain ⟨⟨f, _⟩⟩ := φ
  obtain ⟨⟨g, _⟩⟩ := ψ
  obtain rfl : f = g := funext fun n => funext (h n)
  rfl

/-- Maps of commutative orthogonal ring spectra with the same components are equal. -/
theorem ringSpectrum_hom_ext {A B : CommutativeRingSpectrum} {φ ψ : A ⟶ B}
    (h : ∀ n x, φ.hom.f n x = ψ.hom.f n x) : φ = ψ :=
  ObjectProperty.hom_ext _ (orthogonalRing_hom_ext h)

end FurtherTheory
