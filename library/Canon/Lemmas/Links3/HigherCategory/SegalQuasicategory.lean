import Canon.Lemmas.FurtherTheory.GammaClassifyingSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.Links3.HigherCategory.NerveProduct
import Canon.Published3.HigherCategory.Monoidal

/-!
# Symmetric monoidal infinity-categories from functors that satisfy the Segal condition

A functor `D` from Segal's category to quasicategories whose Segal maps are equivalences gives a
symmetric monoidal complete Segal space, if the classifying diagrams of its values are complete
Segal spaces. For nerves of categories the Segal condition is one on functors.

## Main result

* `Published3.isSymmetricMonoidalComplete_of_segal`
-/

universe v u

open CategoryTheory Simplicial Opposite Limits InfinityCat HigherCat

namespace Published3

/-- A functor from Segal's category to simplicial sets whose Segal maps are equivalences and whose
values have complete Segal spaces as classifying diagrams gives a symmetric monoidal complete Segal
space. -/
theorem isSymmetricMonoidalComplete_of_segal (D : SegalGamma ⥤ SSet.{u})
    (hc : ∀ m : SegalGamma, IsCompleteNFoldSegal (classifyingSegalSpace.obj (D.obj m)))
    (hs : ∀ m : ℕ, InfinityCat.IsEquivalence
      (Pi.lift fun β : Fin m => D.map (SegalGamma.segalMorphism m β))) :
    IsSymmetricMonoidalComplete
      ((D ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) ⋙ classifyingSpaces 0) := by
  have hc' (m : SegalGamma) : IsCompleteNFoldSegal
      (((D ⋙ Functor.const _) ⋙ classifyingSpaces 0).obj m) := by
    refine (hc m).of_iso (NatIso.ofComponents (fun k => Iso.refl _) fun f => ?_)
    simp [classifyingSpaces]
  refine ⟨⟨fun m => (hc' m).1, fun m k => ?_⟩, hc'⟩
  exact FurtherTheory.isWeakEquivalence_piLift_classifyingSegalSpace _ (hs m)
    (op fun _ => k.unop 0)

end Published3
