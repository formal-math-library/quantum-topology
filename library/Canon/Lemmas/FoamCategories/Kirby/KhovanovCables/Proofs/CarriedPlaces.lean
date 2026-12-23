/-
Chain maps of towers keep a part of the plane.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CarriedStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.KeptPlaces

/-!
# Crossings and points of complexes over the plane

Complexes of closed smoothings are compared with the labelled states of drawn links.  A chain map of
the complexes keeps a point of the plane if it keeps the crossings and the dots on the arcs there.
If the arcs there have the same winding colours, then the map of labelled states keeps these points.

## Main definitions

* `FoamCat.carriedPlaces`: the points of the plane that a chain map keeps.

## Main results

* `FoamCat.keepsOver_carryStates`.
-/

open BarNatan
open Canon.LinkHomology
open KhRTwo (IsOver)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {K K' : TangleKom k 0} {Z W : Canon.DrawnDiagram} {d d' : ℤ}
  {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram}
  {φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k W.diagram} {F : K.1 ⟶ K'.1}

/-- **The points of the plane that a chain map keeps**: the crossings over such a point are kept,
and so are the dots on the arcs over it. -/
def carriedPlaces (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram)
    (φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k W.diagram) (F : K.1 ⟶ K'.1) : Set (ℝ × ℝ) :=
  {y | (∀ x x', Z.drawing.crossingPoint x = y → W.drawing.crossingPoint x' = y →
      ∃ t t', KeepsState F t t' ∧ IsCrossingAt φ t x ∧ IsCrossingAt φ' t' x') ∧
    ∀ q q', IsOver Z q y → IsOver W q' y →
      ∃ A A', CarriesDot F A A' ∧ IsPointUnder φ A q ∧ IsPointUnder φ' A' q'}

/-- **The map of labelled states keeps what the chain map keeps**, if the colours agree. -/
theorem keepsOver_carryStates {S : Set (ℝ × ℝ)} (h : IsStateComparison K Z.diagram d φ)
    (h' : IsStateComparison K' W.diagram d' φ') (hS : S ⊆ carriedPlaces φ φ' F)
    (hc : ∀ y ∈ S, ∀ q q', IsOver Z q y → IsOver W q' y → windingColour W q' = windingColour Z q) :
    KeepsOver Z W S (d' - d) (carryStates h φ' F.f) where
  comm := khovanovDifferential_comp_carryStates h h' F
  degree _ _ hg := degree_of_carryStates_ne_zero h h' F hg
  state g g' hg x x' hx hx' := by
    obtain ⟨t, t', hF, ht, ht'⟩ := (hS hx).1 x x' rfl hx'
    exact mem_state_iff_of_carryStates_ne_zero h hF ht ht' hg
  dot y hy q q' hq hq' := by
    obtain ⟨A, A', hF, hA, hA'⟩ := (hS hy).2 q q' hq hq'
    rw [signedDot, signedDot, hc y hy q q' hq hq', LinearMap.smul_comp,
      LinearMap.comp_smul, pointDot_comp_carryStates h hF hA hA']

end FoamCat

end
