/-
The map of the foam dual to a triangulation, with the points in its 3-strata.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Independence
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.PhiPoints

/-!
# The map of a dual foam

The foam dual to a triangulation has a weight on every disc and on every 3-stratum.  With all of
them it has one map, whatever the triangulation.

## Main results

* `FurtherNotions.DualGraph.map_eq_of_hasPhiPoints`
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface}

/-- **The foams dual to the triangulations of a bordism have one map**, with the points `ψⁿ` of
their discs and the points `φⁿ` of their 3-strata. -/
theorem map_eq_of_hasPhiPoints (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB.ExtendedBordismB S S'} {t t' : BordismTriangulation W.toBordismB τ τ'}
    {R F R' F' : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB}
    (hR : D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) R)
    (hF : HasPhiPoints D t R F)
    (hR' : D.IsRibbonisation t' (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t') (D.pointLabel t') R')
    (hF' : HasPhiPoints D t' R' F') :
    Z.map (graphCobordism W F) = Z.map (graphCobordism W F') :=
  (map_eq_volumeFactor_smul_map hθ hr Z hF W.weight).trans
    ((volumeFactor_smul_map_eq_of_isRibbonisation hθ hr Z hR hR').trans
      (map_eq_volumeFactor_smul_map hθ hr Z hF' W.weight).symm)

end FurtherNotions.DualGraph

end
