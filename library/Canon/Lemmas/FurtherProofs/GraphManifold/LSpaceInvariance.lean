/-
L-spaces in different universes, and the manifolds of a closed tree of pieces.
-/
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherProofs.GraphManifold.NoLSpace
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# L-spaces in different universes

The order of the first homology of a path-connected space is that of the abelianised fundamental
group, so it does not depend on the universe, and L-spaces are carried along homeomorphisms.
Whether the manifolds of a closed tree of pieces are L-spaces can be seen at one of them.

## Main results

* `GraphManifold.isLSpace_of_homeomorph`
* `GraphManifold.ClosedCode.Realises.noLSpace_iff`
-/

open HeegaardFloer Manifold3

universe u v

namespace FurtherProofs.GraphManifold

/-- The first homology of a path-connected space is the abelianised fundamental group. -/
theorem firstHomologyOrder_eq_card (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) : firstHomologyOrder X = Nat.card (Abelianization (FundamentalGroup X x)) :=
  (Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv).symm.trans
    (Nat.card_congr Additive.toMul)

/-- L-spaces are carried along homeomorphisms, in any universes. -/
theorem isLSpace_of_homeomorph {Y : Type u} {Z : Type v} [TopologicalSpace Y] [T2Space Y]
    [PathConnectedSpace Y] [TopologicalSpace Z] [T2Space Z] (e : Y ≃ₜ Z) (h : IsLSpace Y) :
    IsLSpace Z := by
  have := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  have horder : firstHomologyOrder Y = firstHomologyOrder Z := by
    rw [firstHomologyOrder_eq_card Y x, firstHomologyOrder_eq_card Z (e x)]
    exact Nat.card_congr (MulEquiv.ofBijective (FundamentalGroup.map (e : C(Y, Z)) x)
      (FundamentalGroup.map_homeomorph_bijective e x)).abelianizationCongr.toEquiv
  obtain ⟨hpos, V, _, _, hV, hdim⟩ := h
  exact ⟨horder ▸ hpos, V, inferInstance, inferInstance,
    FloerAnalysis.BDC.isHatHomology_of_homeomorph e hV, horder ▸ hdim⟩

/-- Whether the manifolds of a closed tree are L-spaces can be seen at one of them. -/
theorem ClosedCode.Realises.noLSpace_iff {c : ClosedCode} {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] [PathConnectedSpace Y] (hY : c.Realises Y) : c.NoLSpace ↔ ¬ IsLSpace Y := by
  constructor
  · intro h hL
    obtain ⟨Z, _, hZ⟩ := c.exists_realises
    have := hZ.t2Space_and_compactSpace.1
    obtain ⟨e⟩ := hY.nonempty_homeomorph hZ
    exact h Z hZ (isLSpace_of_homeomorph e hL)
  · intro h Z _ _ hZ hL
    obtain ⟨e⟩ := hY.nonempty_homeomorph hZ
    have := e.surjective.pathConnectedSpace e.continuous
    exact h (isLSpace_of_homeomorph e.symm hL)

end FurtherProofs.GraphManifold
