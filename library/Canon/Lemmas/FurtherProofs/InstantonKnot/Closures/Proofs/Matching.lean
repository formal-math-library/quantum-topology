/-
Matchings of two closures of a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedTrace
import Canon.Sutured.KnotClosure

/-!
# Matchings of two closures of a knot

Two closures of a knot with capped Seifert surfaces are matched piece by piece: the exteriors with
their sutures, and the auxiliary surfaces with the arcs over which the Seifert surfaces are capped
off. The maps dual to the capped surfaces have one class on the pieces.

## Main definitions

* `InstantonKnot.IsMatching G G' a μ e c τ l m`: a matching of the closures `G` and `G'`.
-/

open Set Topology Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

/-- The closures `G` and `G'` of a knot are matched by the smooth homeomorphism `μ` of the
exteriors, which turns the annuli by `c`, and by the homeomorphism `τ` of the auxiliary surfaces. It
carries the arc `a` of the first capped surface to an arc of the second one. The functions `l` and
`m` are the logarithms of the quotient of the maps dual to the capped surfaces on the two pieces. -/
structure IsMatching {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
    (G G' : KnotClosure K oZ) (a : C(unitInterval, G.closure.T)) (μ : G.M ≃ₜ G'.M)
    (e : Fin G.sutures.numAnnuli ≃ Fin G'.sutures.numAnnuli) (c : Fin G.sutures.numAnnuli → Circle)
    (τ : G.closure.T ≃ₜ G'.closure.T) (l : C(G.M, ℝ))
    (m : C(Icc (-1 : ℝ) 1 × G.closure.T, ℝ)) : Prop where
  exists_ends : ∃ i k z w, i ≠ k ∧ a 0 = G.closure.edge i z ∧ a 1 = G.closure.edge k w
  exists_isCappedFibre : ∃ T : Knot.Tube K,
    IsCappedFibre G.closure T G.inclusion G.seifertSurface a G.cappedDual
  exists_isCappedFibre' : ∃ T : Knot.Tube K, IsCappedFibre G'.closure T G'.inclusion
    G'.seifertSurface ((τ : C(G.closure.T, G'.closure.T)).comp a) G'.cappedDual
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ
  preserves : G.orientationM.Preserves G'.orientationM μ
  isSuturedHomeomorph : IsSuturedHomeomorph G.sutures G'.sutures μ e fun i => .mulLeft (c i)
  apply_edge : ∀ i z, τ (G.closure.edge i z) = G'.closure.edge (e i) (c i * z)
  apply_inclM : ∀ x, G'.cappedDual (G'.closure.inclM (μ x)) =
    G.cappedDual (G.closure.inclM x) * Complex.exp (l x * .I)
  apply_inclT : ∀ t y, G'.cappedDual (G'.closure.inclT (t, τ y)) =
    G.cappedDual (G.closure.inclT (t, y)) * Complex.exp (m (t, y) * .I)
  apply_arc : ∀ t s, m (t, a s) = 0
  apply_collar : ∀ i z (t : Icc (-1 : ℝ) 1),
    l (G.sutures.collar i (z, (t : ℝ))) = m (t, G.closure.edge i z)

end FurtherProofs.InstantonKnot
