/-
Homomorphisms out of a free symmetric monoidal bicategory are given by models, up to equivalence.
-/
import Canon.Lemmas.BordismPresentation.Universal.Proofs.ModelEquivalence
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel

/-!
# The cofibrancy of free symmetric monoidal bicategories

* `CategoryTheory.Bicategory.SymmetricMonoidalPresentation.IsFree.exists_model_isEquivalentTo`:
  every symmetric monoidal homomorphism out of a free symmetric monoidal bicategory is equivalent to
  a strict one that carries its generating model to a model of the target (Schommer-Pries,
  Proposition 2.77).
-/

universe w v u₁ u

open CategoryTheory Bicategory BordismPresentation BordismPresentation.Universal

namespace CategoryTheory.Bicategory.SymmetricMonoidalPresentation

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}

/-- A symmetric monoidal bicategory `F` free on `P` has a generating model `κ` such that every
symmetric monoidal homomorphism from `F` to a symmetric monoidal bicategory `N` is equivalent to a
strict homomorphism that carries `κ` to a model of `P` in `N`. -/
theorem IsFree.exists_model_isEquivalentTo (h : P.IsFree F) :
    ∃ κ : P.Model F, κ.IsBiequivalence ∧ ∀ (N : SymMonBicat.{w, v, u₁})
      (H : SymmetricMonoidalHomomorphism F N), ∃ (φ : P.Model N)
        (Z : SymmetricMonoidalHomomorphism F N), CarriesTo Z κ φ ∧ H.IsEquivalentTo Z := by
  obtain ⟨κ, j, θ, h₀, h₁, h₂, h₃⟩ := h.exists_values_model
  have hκ := isBiequivalence_of_values κ j θ h₀ h₁ h₂ h₃
  let L := fun x => Classical.indefiniteDescription _ (h₀.2 x)
  let S := fun {x y : F.carrier} (g : x ⟶ y) => Classical.indefiniteDescription _
    (exists_sentence κ.obj j κ.hom h₁ (L x) (L y) g)
  refine ⟨κ, hκ, fun N H => ?_⟩
  have hc := Coordinates.carriesTo_ofModel (N := N) κ j θ h₀ h₁ h₂ (fun p q => (h₃ p q).1) L S
  obtain ⟨φ, hφ⟩ := exists_isEquivalentTo_homomorphism hκ hc H
  exact ⟨φ, _, (hc φ).toCarriesTo, hφ⟩

end CategoryTheory.Bicategory.SymmetricMonoidalPresentation
