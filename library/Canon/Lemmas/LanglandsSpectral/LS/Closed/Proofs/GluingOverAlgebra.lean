import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationSquares
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.AcyclicModules
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationGluing
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationInverts
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationZero
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspensionComponents

/-!
# Gluing of deformations over an arbitrary algebra

Deformations invert quasi-isomorphisms and are unique over zero modules, over any algebra, so
over the square of paths of a simplicial module a component of the deformations of the point
over the overlap is glued into one of the glued point, when the points glue.

## Main results

* `LanglandsSpectral.isWeakEquivalence_toUnit_deformations_feet`;
* `LanglandsSpectral.exists_isGluedFrom_deformationsSquare`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (overFibreMap π₀)
open scoped ZeroObject

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- **Over the feet of a square of paths deformations are unique**, over any algebra. -/
theorem isWeakEquivalence_toUnit_deformations_feet {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = pointVertex K) (M : SimplicialObject (ModuleCat.{u} K))
    (c : WalkingCospan) (hc : c ≠ WalkingCospan.one) :
    HigherCat.IsWeakEquivalence (toUnit (Limits.pullback (deformationsOver K Y σ).hom
      (SSet.const (X := Δ[0])
        ((moduleDiagram ((moduleSquares K).flip.obj M)).app (op ⦋0⦌) (footVertex c))))) := by
  have hzero : ∀ {N : SimplicialObject (ModuleCat.{u} K)}, IsZero N →
      HigherCat.IsWeakEquivalence (toUnit (moduleFibre (deformationsOver K Y σ) N)) := fun hN =>
    have := isIso_simplicialAugmentation_app hN
    isWeakEquivalence_toUnit_moduleFibre_of_isIso hσ _
  refine (congrArg (fun x => HigherCat.IsWeakEquivalence (toUnit (Limits.pullback
    (deformationsOver K Y σ).hom (SSet.const (X := Δ[0]) x))))
      (moduleDiagram_app_mk₀ ((moduleSquares K).flip.obj M) (WithInitial.incl.obj c))).mpr ?_
  rcases c with _ | _ | _
  · exact absurd rfl hc
  · exact (isWeakEquivalence_toUnit_iff_of_isLocalAlong (leftFibrations_deformationsOver hσ) _
      (isLocalAlong_deformationsOver_of_quasiIso hσ _
        (quasiIso_zero_pathModules ((normalisedChains K).obj M)))).1
          (hzero (Functor.isZero _ fun _ => isZero_zero _))
  · exact hzero ((Functor.isZero_iff _).1 (isZero_zero _) M)

/-- **Over any algebra every component at the apex of a square of paths is glued into one at the
end**, when the points glue. -/
theorem exists_isGluedFrom_deformationsSquare {Y X U W : Prestack k} {σ : Y.points _⦋0⦌}
    {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌} {a : Y.obj ⟶ X.obj}
    {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g)
    (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
    (ha : a.left.app _ σ = σX) (hc : c.left.app _ σ = σU) (hf : f.left.app _ σX = σW)
    (hg : g.left.app _ σU = σW) (hσ : Y.proj.app _ σ = pointVertex K)
    (M : SimplicialObject (ModuleCat.{u} K))
    (x : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces
      (moduleDiagram ((moduleSquares K).flip.obj M))).obj overlapCorner).obj (op apexShape))) :
    ∃ z, IsGluedFrom (deformationsSquare K h ha hc hf hg ⋙ squareSpaces
      (moduleDiagram ((moduleSquares K).flip.obj M))) x z := by
  have hX := proj_app_map ha hσ
  have hU := proj_app_map hc hσ
  have hW := proj_app_map hf hX
  refine exists_isGluedFrom_squareSpaces _ (deformationsMap_square h ha hc hf hg)
    (leftFibrations_deformationsOver hX) (leftFibrations_deformationsOver hU)
    (leftFibrations_deformationsOver hW) (isWeakEquivalence_toUnit_deformations_feet hX M _ nofun)
    (isWeakEquivalence_toUnit_deformations_feet hU M _ nofun)
    (isWeakEquivalence_toUnit_deformations_feet hW M _ nofun)
    (isWeakEquivalence_toUnit_deformations_feet hW M _ nofun) ?_
    (leftFibrations_deformationsOver hσ)
    (isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ
      ((deloopingFunctor K).obj M)) x
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

end LanglandsSpectral

end
