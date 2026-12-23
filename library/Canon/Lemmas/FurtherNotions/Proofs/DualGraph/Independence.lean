/-
Dual graphs and dual foams of a triangulated bordism have one map.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Assembly
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Main

/-!
# Dual graphs and dual foams of a triangulated bordism have one map

The ribbon graphs dual to a triangulation of a bordism differ by the place of lines and coupons, by
the choice of the tetrahedron that carries the weights of the disc dual to an edge and, for two
triangulations, by their lines and coupons.  A Reshetikhin–Turaev theory sees none of it, nor the
networks by which a ribbonisation replaces the discs of a dual foam.

## Main results

* `FurtherNotions.DualGraph.volumeFactor_smul_map_eq`: dual graphs of two triangulations of a bordism
  have one value.
* `FurtherNotions.DualGraph.map_eq_of_isDualGraph`: dual graphs of one triangulation have one map.
* `FurtherNotions.DualGraph.map_eq_of_isRibbonisation`: ribbonisations of dual foams have the value of
  every dual graph.
* `FurtherNotions.DualGraph.volumeFactor_smul_map_eq_of_isRibbonisation`: they have one value.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface}

/-- **Dual graphs of a bordism have one value**: with the weights of the vertices their maps do
not depend on the triangulation, nor on the place of the lines and coupons and of the weights. -/
theorem volumeFactor_smul_map_eq (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB.ExtendedBordismB S S'} {t t' : BordismTriangulation W.toBordismB τ τ'}
    {G G' : @CobordismGraph C _ _ _ (D.dualSurface S τ) (D.dualSurface S' τ') W.toBordismB}
    (hG : D.IsDualGraph t G) (hG' : D.IsDualGraph t' G') :
    D.volumeFactor t • Z.map (graphCobordism W G) =
      D.volumeFactor t' • Z.map (graphCobordism W G') := by
  obtain ⟨Θ, hΘ⟩ := exists_readsSystem D Z (Rigidity.hasFigures Z hθ hr)
  have hfree : IsWeightFree D Z := isWeightFree hθ hr Z D
  exact dualGraph_independent hΘ hfree (fun W τ τ' t t' =>
    stateSet_reversed_eq (hθ := hθ) hr hfree (hasWeightedPillow D hθ.1.2)
      (hasWeightedBall_zeroOne D hθ.1.2) (hasWeightedBall_oneFour D hθ.1.2)
      (hasWeightedBall_threeFour D hθ.1.2) W τ τ' t t') W τ τ' t t' G G' hG hG'

/-- **Dual graphs of a triangulation have one map**: neither the place of the lines and coupons
nor that of the weights matters. -/
theorem map_eq_of_isDualGraph (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB.ExtendedBordismB S S'} {t : BordismTriangulation W.toBordismB τ τ'}
    {G G' : @CobordismGraph C _ _ _ (D.dualSurface S τ) (D.dualSurface S' τ') W.toBordismB}
    (hG : D.IsDualGraph t G) (hG' : D.IsDualGraph t G') :
    Z.map (graphCobordism W G) = Z.map (graphCobordism W G') :=
  smul_right_injective _ (Units.ne_zero _) (volumeFactor_smul_map_eq hθ hr Z hG hG')

/-- **Dual foams have the value of dual graphs**: with the weights of the vertices a ribbonisation
of the foam dual to a triangulation has the map of every dual graph of the bordism. -/
theorem map_eq_of_isRibbonisation (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB.ExtendedBordismB S S'} {t t' : BordismTriangulation W.toBordismB τ τ'}
    {R G : @CobordismGraph C _ _ _ (D.dualSurface S τ) (D.dualSurface S' τ') W.toBordismB}
    (hR : D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) R)
    (hG : D.IsDualGraph t' G) :
    D.volumeFactor t • Z.map (graphCobordism W R) =
      D.volumeFactor t' • Z.map (graphCobordism W G) := by
  obtain ⟨s, G', hG', h⟩ := reducesFoams hθ hr Z W τ τ' t R hR
  exact h.trans (volumeFactor_smul_map_eq hθ hr Z hG' hG)

/-- **Dual foams of a bordism have one value**: with the weights of the vertices the maps of their
ribbonisations do not depend on the triangulation, nor on the networks on the discs. -/
theorem volumeFactor_smul_map_eq_of_isRibbonisation (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB.ExtendedBordismB S S'} {t t' : BordismTriangulation W.toBordismB τ τ'}
    {R R' : @CobordismGraph C _ _ _ (D.dualSurface S τ) (D.dualSurface S' τ') W.toBordismB}
    (hR : D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) R)
    (hR' : D.IsRibbonisation t' (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t') (D.pointLabel t')
      R') :
    D.volumeFactor t • Z.map (graphCobordism W R) =
      D.volumeFactor t' • Z.map (graphCobordism W R') := by
  obtain ⟨s, G, hG, h⟩ := reducesFoams hθ hr Z W τ τ' t' R' hR'
  exact (map_eq_of_isRibbonisation hθ hr Z hR hG).trans h.symm

end FurtherNotions.DualGraph

end
