/-
The maps of foams are chain maps.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ConicalFoam
import Canon.Lemmas.FurtherProofs.WebHomology.FiniteClasses
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible
import Canon.Lemmas.FurtherProofs.Webs.ConicalChainLaw

/-!
# The chain law for the maps of foams

## Main result

* `FurtherProofs.FoamMaps.FoamCobordism.IsGood.chainMap_comp_differential`: good data on the
  cobordism of a foam give a chain map.
-/

open InstantonWeb FoamBifolds

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}

/-- **The map of a foam** commutes with the differentials. -/
theorem FoamCobordism.IsGood.chainMap_comp_differential {X : FoamCobordism F a b ρ}
    (hX : X.IsGood) (hρ : IsBallPath F a.radius b.radius ρ) :
    (∀ x y, Finite (X.ModuliSpace x y)) ∧
      X.chainMap ∘ₗ a.data.differential = b.data.differential ∘ₗ X.chainMap := by
  have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
  have := WebHomology.finite_criticalClass a
  have := WebHomology.finite_criticalClass b
  have := (StandardPosition.finite_tetrahedralPoints F).to_subtype
  obtain ⟨c, r, O, h⟩ := FoamCobordism.exists_isConical X hρ hX.convex hX.isFoamMetric
    isClosed_empty (Set.empty_disjoint _)
  exact h.chainMap_comp_differential (WebHomology.isFree_data a) (WebHomology.isFree_data b)
    isSlight_tetrahedralLink hX.isGoodUpTo a.data.convex_domain b.data.convex_domain

end FurtherProofs.FoamMaps
