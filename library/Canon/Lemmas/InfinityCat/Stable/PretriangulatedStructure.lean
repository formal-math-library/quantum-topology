import Canon.Lemmas.CategoryTheory.PretriangulatedOfRotation
import Canon.Lemmas.CategoryTheory.ShiftOfEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.Sign.ActsByNeg
import Canon.Lemmas.InfinityCat.Stable.TriangleAxioms

/-!
# The homotopy category of a stable ∞-category is pretriangulated

For a stable ∞-category and a shift of its homotopy category identified with suspension, the
shifts are additive and the cofibre triangles are the distinguished triangles of a pretriangulated
structure (Lurie, *Higher algebra*, Theorem 1.1.2.14, axioms TR1–TR3).

## Main definitions and results

* `InfinityCat.additive_shiftFunctor_hoFunctor`: the shifts are additive.
* `InfinityCat.cofiberPretriangulated`: the pretriangulated structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]

/-- The shifts of the homotopy category of a stable ∞-category are additive. -/
theorem additive_shiftFunctor_hoFunctor (hC : IsStableCategory C) (n : ℤ) :
    (shiftFunctor (hoFunctor.obj C) n).Additive := by
  have := hC.quasicategory
  have := hasBinaryBiproducts_hoFunctor hC
  have : (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact additive_shiftFunctor_of_one n

variable [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]

/-- **The pretriangulated structure of cofibre triangles.** -/
@[instance_reducible]
def cofiberPretriangulated (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) :
    Pretriangulated (hoFunctor.obj C) :=
  have := hC.quasicategory
  ofRotate {T | IsCofiberTriangle φ T}
    (fun _ ⟨D, hD, ⟨i⟩⟩ _ j => ⟨D, hD, ⟨j ≪≫ i⟩⟩)
    (isCofiberTriangle_contractible hC φ) (exists_cofiberTriangle hC φ)
    (fun _ hT => isCofiberTriangle_rotate hC φ (transposeActsByNeg hC φ) hT)
    fun _ _ h₁ h₂ => exists_map_cofiberTriangles hC φ h₁ h₂

end InfinityCat
