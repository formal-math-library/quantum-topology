/-
The distinguished triangle of the vanishing cycles on the zero fibre.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingTriangle

/-!
# The distinguished triangle on the zero fibre

The vanishing cycles of a complex of sheaves, as a functor to the complexes on the zero fibre and on
its subsets, complete the comparison with the nearby cycles to a distinguished triangle.

## Main results

* `FurtherTheory.LagrangianFloer.exists_vanishingCycles_triangle`.
-/

open CategoryTheory Pretriangulated

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- **The distinguished triangle on the zero fibre**: on every subset `X` of the zero fibre of `f`,
with inclusion `i`, the vanishing cycles of `C` complete the comparison of `i^* C` with the nearby
cycles `i^* Rπ_* π^* C` to a distinguished triangle. -/
theorem exists_vanishingCycles_triangle {k U F : Type} [CommRing k] [TopologicalSpace U]
    [FunLike F U ℂ] [ContinuousMapClass F U ℂ] (f : F) {X : Set U} (hX : X ⊆ f ⁻¹' {0})
    {i : TopCat.of X ⟶ TopCat.of U} (hi : ∀ x : X, i x = (x : U))
    {C : SheafComplex k (TopCat.of U)} {I : SheafComplex k (@expCover (TopCat.of U) f)}
    [I.IsKInjective] (r : (inverseImageFunctor k (expProjection _)).obj C ⟶ I) [QuasiIso r] :
    ∃ (a : DerivedCategory.Q.obj ((inverseImageFunctor k i).obj
          ((directImageFunctor k (expProjection _)).obj I)) ⟶
        DerivedCategory.Q.obj (vanishingCycles k f C hX))
      (b : DerivedCategory.Q.obj (vanishingCycles k f C hX) ⟶
        (DerivedCategory.Q.obj ((inverseImageFunctor k i).obj C))⟦(1 : ℤ)⟧),
      Triangle.mk (DerivedCategory.Q.map ((inverseImageFunctor k i).map
        ((imageAdjunction k (expProjection _)).homEquiv _ _ r))) a b ∈ distTriang _ := by
  obtain rfl : i = TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ := TopCat.ext hi
  exact exists_vanishing_triangle _ _ r

end FurtherTheory.LagrangianFloer
