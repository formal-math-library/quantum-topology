/-
A bicategory of all bordisms is equivalent to the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Equivalence
import Canon.Lemmas.FurtherNotions.BordismCells

/-!
# A bicategory of all bordisms is the bordism bicategory

`BordismB.MonoidalCells` says that a given symmetric monoidal bicategory is composed by gluing and
multiplied by disjoint union.  When every manifold and every bordism occurs, and every class of
bordisms exactly once, these laws leave no choice: the bicategory is symmetric monoidally equivalent
to the bordism bicategory `BordismB.BordismBicat m`, which is built from gluings.

## Main results

* `FurtherNotions.BordismCells.exists_isEquivalence`: the equivalence.
-/

open CategoryTheory Bicategory BordismB

namespace FurtherNotions.BordismCells

/-- **A bicategory of all bordisms is the bordism bicategory**: if every manifold and every bordism
occurs, and every class of bordisms exactly once, `M` is equivalent to `BordismBicat m` as a
symmetric monoidal bicategory. -/
theorem exists_isEquivalence {m : ℕ} {M : SymMonBicat.{1, 1, 1}}
    {obj : M.carrier → ClosedOrientedManifold m}
    {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
    (K : MonoidalCells m M obj hom hom₂) (h₀ : Function.Surjective obj)
    (h₁ : ∀ a b : M.carrier, Function.Surjective fun f : a ⟶ b => hom f)
    (h₂ : ∀ {a b : M.carrier} (f g : a ⟶ b), Function.Bijective fun η : f ⟶ g => hom₂ η) :
    ∃ H : SymmetricMonoidalHomomorphism M (BordismBicat m), H.IsEquivalence :=
  let ⟨_, _, _, hφ, hψ, _⟩ := exists_presentation K h₀ h₁ h₂
  BordismPresentation.Universal.exists_isEquivalence_of_isBiequivalence hφ hψ

end FurtherNotions.BordismCells
