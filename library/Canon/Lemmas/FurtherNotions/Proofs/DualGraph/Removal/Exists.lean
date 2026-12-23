/-
The foam dual to a triangulated bordism has ribbonisations.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Networks
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Exists

/-!
# The foam dual to a triangulation has ribbonisations

The lines and points of the foam dual to a triangulated bordism form a ribbon graph, and networks on
its discs can be added to it.

## Main results

* `FurtherNotions.DualGraph.exists_isRibbonisation`: the foam with the labels of a special orbifold
  datum has ribbonisations.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- **The foam dual to a triangulation has ribbonisations**, with the labels of the special orbifold
datum. -/
theorem exists_isRibbonisation (t : BordismTriangulation W τ τ') :
    ∃ G : CobordismGraph (S := surfaceWithDualPoints D S τ)
        (S' := surfaceWithDualPoints D S' τ') W,
      D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) G := by
  obtain ⟨G₀, line, point, h, hm, ha⟩ := exists_isAlongDual D t
  exact SphereDual.exists_isRibbonisation_of_isAlongDual D _ h hm ha

end FurtherNotions.DualGraph

end
