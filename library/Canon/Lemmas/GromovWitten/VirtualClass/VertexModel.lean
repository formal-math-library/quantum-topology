/-
Polar maps that belong to the vectors of the charts at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPoints
import Canon.Lemmas.GromovWitten.VirtualClass.PointChart
import Canon.Lemmas.GromovWitten.VirtualClass.PolarMapRelabel
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexMap
import Canon.Lemmas.GromovWitten.VirtualClass.StableVertex

/-!
# The polar maps of a chart

The vectors of the chart at a vertex of a fixed map stand for polar maps with root vectors.  At a
stable vertex they are functions on stable curves joined with spheres, at the end of one cover
polynomials, and at a node between two covers sums of two polynomials on the curve `z w = b`.

## Main definitions

* `GromovWitten.VertexModel`: a chart with the polar maps of its vectors.
* `GromovWitten.VertexModel.stable`, `GromovWitten.VertexModel.cover`,
  `GromovWitten.VertexModel.node`: the three kinds of vertices.
* `GromovWitten.VertexModel.IsComplete`: the vectors correspond to the polar maps.
-/

open Set OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A chart at a vertex **with the polar maps of its vectors**, where the orders of the poles are
the numbers `μ i`. -/
structure VertexModel (g n m r : ℕ) {k : ℕ} (μ : Fin k → ℕ) extends VertexChart g n m r where
  /-- The polar map `P` with the root vectors `t` belongs to the vector. -/
  IsMap : bundle.Total → ∀ (_P : PolarMap μ) (_t : Fin k → ℂ), Prop

namespace VertexModel

variable {g n m r N k : ℕ}

/-- The chart with other labels of the poles. -/
def reindex {k' : ℕ} {μ : Fin k → ℕ} {μ' : Fin k' → ℕ} (X : VertexModel g n m r μ)
    (σ : Fin k' ≃ Fin k) (hμ : ∀ i, μ (σ i) = μ' i) : VertexModel g n m r μ' where
  toVertexChart := X.toVertexChart
  IsMap x P t := X.IsMap x (P.relabel hμ) fun i => t (σ.symm i)

/-- **A stable vertex**: the polar maps are functions on stable curves joined with spheres. -/
def stable {μ k : Fin n → ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
    (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i)
    (hm : 0 < m) (hk : ∀ i, k i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i) :
    VertexModel g n m r μ where
  toVertexChart := stableVertex hg hz hN hμ hm hk hr
  IsMap X P t := ∃ (C : StableNodalCurve g n)
    (x : (stableVertex hg hz hN hμ hm hk hr).bundle.fibre C) (f : C.carrier → ℂ) (i : _) (j : _),
      X = .mk x ∧ IsVertexFunction C (z C) x.1 (x.2 ()) f ∧ IsPolarJoin C x.1 f P t i j

/-- **The end of one cover**: the polar maps are polynomials. -/
def cover {μ : Fin 1 → ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * μ 0 = m)
    (hr : r = μ 0 - 1) : VertexModel g n m r μ where
  toVertexChart := .ofCover hg hn hm hk hr
  IsMap X P t := ∃ j, IsPointMap (centredPolynomial (μ 0) (VertexChart.trivialCoord X)) P t j

/-- **A node between two covers**: the polar maps are sums of polynomials on the curves
`z w = b`. -/
def node {μ : Fin 2 → ℕ} {l : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * μ 0 = m)
    (hl : l * μ 1 = m) (hr : r = μ 0 + μ 1) : VertexModel g n m r μ where
  toVertexChart := .ofNode hg hn hm hk hl hr
  IsMap X P t := ∃ j, IsNodeMap (polarPolynomial (μ 0) fun i => VertexChart.trivialCoord X (.inl i))
    (polarPolynomial (μ 1) fun i => VertexChart.trivialCoord X (.inr (.inl i)))
    (VertexChart.trivialCoord X (.inr (.inr (.inl ()))))
    (VertexChart.trivialCoord X (.inr (.inr (.inr ())))) P t j

open scoped Classical in
/-- The vectors of the chart that are zeros of the residues **correspond to the stable polar maps
with root vectors**, up to isomorphism, and have their branch points. -/
structure IsComplete {μ : Fin k → ℕ} (X : VertexModel g n m r μ) : Prop where
  exists_isMap : ∀ x ∈ X.zeros, ∃ P t, X.IsMap x P t
  mem_zeros : ∀ {x P t}, X.IsMap x P t → x ∈ X.zeros
  isStable : ∀ {x P t}, X.IsMap x P t → P.IsStable g
  isRootVector : ∀ {x P t}, X.IsMap x P t → ∀ i, P.IsRootVector i (t i)
  exists_of_isStable : ∀ {P : PolarMap μ} {t}, P.IsStable g → (∀ i, P.IsRootVector i (t i)) →
    ∃ x, X.IsMap x P t
  eq_iff : ∀ {x P t y Q u}, X.IsMap x P t → X.IsMap y Q u → (x = y ↔ ∃ e, P.IsIso Q e ∧
    ∀ i, curveDeriv e.toEquiv (P.curve.mark i) (t i) = u i)
  branchPoints_eq : ∀ {x P t}, X.IsMap x P t →
    (FixedMaps.branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      (X.branch x).map ((↑) : ℂ → OnePoint ℂ)

end VertexModel

end GromovWitten
