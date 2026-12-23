/-
Sutured Floer homology over the field with two elements.
-/
import Canon.Sutured.Floer.Coefficients

/-!
# Sutured Floer homology over the field with two elements

Over the field with two elements signs do not matter, so the homology with coefficients is that of
the complex that counts disks modulo two.

## Main result

* `FurtherNotions.nonempty_suturedFloerHomology_equiv_homologyModTwo`: the two are isomorphic.
-/

open scoped Manifold ContDiff
open HeegaardFloer Set Sutured

namespace FurtherNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- Where the signed counts reduce to the counts modulo two, the homology over the field with two
elements is that of the complex modulo two. -/
theorem nonempty_suturedFloerHomology_equiv_homologyModTwo (J : T.Path) (or : T.Orientations)
    (h : ∀ x y : D.Generator, ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2) =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) :
    Nonempty (suturedFloerHomology (ZMod 2) J or ≃ₗ[ZMod 2] D.homologyModTwo T J) := by
  rw [suturedFloerHomology, show (fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
      ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2)) = _ from
    funext fun x => finsum_congr fun y => congrArg _ (h x y)]
  exact ⟨LinearEquiv.refl _ _⟩

end FurtherNotions
