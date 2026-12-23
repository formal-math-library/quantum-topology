/-
A foamation takes formal sums to sums.
-/
import Canon.FoamCategories.Foamation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Foamations are additive

* `FoamCat.IsFoamation.nonempty_map_iso_biproduct`: a foamation sends a formal sum to the sum
  of the images of its summands.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- A foamation sends a formal sum of shifted 1-morphisms to the sum of the images of its
summands. -/
theorem IsFoamation.nonempty_map_iso_biproduct (h : IsFoamation n Φ)
    {a b : CategorifiedGl k m} (F : a ⟶ b) :
    Nonempty (Φ.map F ≅ ⨁ fun p => Φ.map (Shifted.oneSum (F.X p) : a ⟶ b)) := by
  have := h.additive a b
  exact ⟨(Φ.mapFunctor a b).mapIso (Mat_.isoBiproductEmbedding F) ≪≫
    (Φ.mapFunctor a b).mapBiproduct _⟩

end FoamCat
