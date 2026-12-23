/-
The modular categories of related field theories.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Comparison
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Proofs.RootedCategory

/-!
# The modular category of a field theory with finite semisimple values

A field theory with values in the Cauchy complete linear categories and a related one with values in
the finite semisimple categories have the same modular categories with roots of the anomaly.

## Main results

* `FurtherTheorems.CauchyTarget.isModularCategoryOf_iff_isRootedCategoryOf`: the modular categories of
  the one are those of the other.
-/

open CategoryTheory Bicategory TensorCat Bordism HandleCalculus.CompletedTensor
open BordismPresentation.Signature

namespace FurtherTheorems.CauchyTarget

/-- The modular categories with roots of a field theory with values in Cauchy complete categories
are those of a related field theory with values in finite semisimple categories. -/
theorem isModularCategoryOf_iff_isRootedCategoryOf {k : Type} [Field k] [IsAlgClosed k]
    (V : CompletedSymMonBicat k) (Q : AnomalyRootedModularCat.{0, 0, 1} k)
    {B : ComponentwiseSignatureBordismBicategory}
    {Z₀ : SymmetricMonoidalHomomorphism B.toSymMonBicat (restriction V).toSymMonBicat}
    {Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat}
    (hZ : (sameCells V).Homomorphism Z₀ Z) {D : ModularObjectData B.toSymMonBicat}
    (hD : D.IsModular) :
    IsModularCategoryOf V Z D Q ↔ IsRootedCategoryOf (restriction V) hD Z₀ Q := by
  refine (isModularCategoryOf_iff V Q hZ hD).trans ⟨?_, ?_⟩
  · rintro ⟨x, E, hx, hE, h⟩
    obtain rfl : x = anomalyIso D hD := Iso.ext hx
    obtain ⟨h₁, h₂, -⟩ := id hE
    exact ⟨E, h₁, h₂, hE, h⟩
  · rintro ⟨E, _, _, h⟩
    exact ⟨anomalyIso D hD, E, rfl, h⟩

end FurtherTheorems.CauchyTarget
