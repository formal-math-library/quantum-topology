/-
Ribbon graphs as unions of arcs and coupons with a field of tangent directions.
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framed graphs of arcs and coupons

A ribbon graph in a compact oriented 3-manifold with pointed boundary is a union of embedded arcs
and coupons with a framing, a continuous field of tangent directions that is transversal to the
strata.  The thickened graphs `FurtherTheory.GraphHQFT.RibbonGraph` are the framed graphs in a
standard position, into which every framed graph can be brought by an isotopy.

## Main definitions

* `FurtherTheory.GraphHQFT.FramedGraph`: framed graphs.
* `FurtherTheory.GraphHQFT.FramedGraph.IsIsotopy`, `FramedGraph.Isotopic`: isotopies.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The unit square, with its bottom base at the height `0` and its top base at the height `1`. -/
def couponSquare : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 1

variable {W : HQFT.Cobordism.{0} 2}

/-- The derivative of an arc. -/
def arcDeriv (a : ℝ → W.W) (τ : ℝ) : TangentSpace (𝓡∂ (2 + 1)) (a τ) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) a (Icc 0 1) τ (1 : ℝ)

/-- The derivative of a coupon in the direction `v`. -/
def couponVelocity (c : ℝ × ℝ → W.W) (q v : ℝ × ℝ) : TangentSpace (𝓡∂ (2 + 1)) (c q) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) c couponSquare q v

/-- The coordinates of a tangent vector in the chart at its point; the first one vanishes on the
vectors tangent to the boundary. -/
def chartCoords {x : W.W} (v : TangentSpace (𝓡∂ (2 + 1)) x) : EuclideanSpace ℝ (Fin (2 + 1)) := v

/-- The frame of three tangent vectors is positive in `W`. -/
def IsPositiveFrame {x : W.W} (v : Fin (2 + 1) → TangentSpace (𝓡∂ (2 + 1)) x) : Prop :=
  0 < ((W.orientation.sign x : ℤ) : ℝ) * (Matrix.of fun i j => chartCoords (v i) j).det

variable (W) in
/-- A **ribbon graph** in the compact oriented 3-manifold `W` with pointed boundary, as a union of
arcs and coupons embedded in `W`, indexed by `ι` and `κ`, with a framing.  They are disjoint except
that ends of arcs may lie on the bases of coupons; all other ends lie in the boundary, away from its
base points, and the graph meets the boundary in these alone.  The framing is a continuous field of
tangent directions on the graph, transversal to all strata and tangent to the boundary where the
graph meets it.  An arc runs from `0` to `1`; a coupon is the image of the unit square, whose
coordinates, followed by the framing, are positive in `W`.

See more: turaev-virelizier-3-dimensional-homotopy p.10
Convention: strata are smooth and parametrised; the square has its bottom base at the height 0 and is turned so that upwards, then to the right, then the framing is opposite to `W`, as the source orients coupons; a direction is given by a nonzero vector. -/
structure FramedGraph (ι κ : Type) where
  /-- The arcs. -/
  arc : ι → ℝ → W.W
  /-- The coupons. -/
  coupon : κ → ℝ × ℝ → W.W
  /-- The framing. -/
  framing : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x
  contMDiffOn_arc : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (arc r) (Icc 0 1)
  contMDiffOn_coupon : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (coupon c) couponSquare
  arc_injective : ∀ r r', ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, arc r τ = arc r' τ' →
    r = r' ∧ τ = τ'
  coupon_injective : ∀ c c', ∀ q ∈ couponSquare, ∀ q' ∈ couponSquare, coupon c q = coupon c' q' →
    c = c' ∧ q = q'
  /-- An arc meets a coupon only in an end that lies on a base. -/
  arc_coupon : ∀ r c, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ couponSquare, arc r τ = coupon c q →
    (τ = 0 ∨ τ = 1) ∧ (q.2 = 0 ∨ q.2 = 1)
  /-- The graph meets the boundary in the ends that are on no coupon. -/
  arc_mem_boundary_iff : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, arc r τ ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
    (τ = 0 ∨ τ = 1) ∧ ∀ c, arc r τ ∉ coupon c '' couponSquare
  coupon_notMem_boundary : ∀ c, ∀ q ∈ couponSquare, coupon c q ∉ (𝓡∂ (2 + 1)).boundary W.W
  arc_notMem_boundaryPoints : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, arc r τ ∉ boundaryPoints W
  continuousOn_framing : ContinuousOn
    (fun x => (⟨x, framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    ((⋃ r, arc r '' Icc 0 1) ∪ ⋃ c, coupon c '' couponSquare)
  /-- The framing is transversal to the arcs, which are immersed. -/
  linearIndependent_arc : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcDeriv (arc r) τ, framing (arc r τ)]
  /-- The framing is transversal to the coupons, which are immersed and turned to the right. -/
  isPositiveFrame_coupon : ∀ c, ∀ q ∈ couponSquare,
    IsPositiveFrame ![couponVelocity (coupon c) q (1, 0), couponVelocity (coupon c) q (0, 1),
      framing (coupon c q)]
  /-- The framing is tangent to the boundary. -/
  framing_tangent : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, arc r τ ∈ (𝓡∂ (2 + 1)).boundary W.W →
    chartCoords (framing (arc r τ)) 0 = 0

namespace FramedGraph

variable {ι κ ι' κ' : Type}

/-- The points of a framed graph. -/
def support (Ω : FramedGraph W ι κ) : Set W.W :=
  (⋃ r, Ω.arc r '' Icc 0 1) ∪ ⋃ c, Ω.coupon c '' couponSquare

/-- The graphs `G u` with `u ∈ [0, 1]` are an isotopy: the strata move smoothly and the framing
continuously. -/
def IsIsotopy (G : ℝ → FramedGraph W ι κ) : Prop :=
  (∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ => (G p.1).arc r p.2)
      (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × ℝ × ℝ => (G p.1).coupon c p.2) (Icc 0 1 ×ˢ couponSquare)) ∧
    ContinuousOn (fun p : ℝ × W.W => (⟨p.2, (G p.1).framing p.2⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
      {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ (G p.1).support}

/-- The graphs have the same strata and the same framing. -/
def Agree (Ω Ω' : FramedGraph W ι κ) : Prop :=
  (∀ r, EqOn (Ω.arc r) (Ω'.arc r) (Icc 0 1)) ∧
    (∀ c, EqOn (Ω.coupon c) (Ω'.coupon c) couponSquare) ∧
    ∀ x ∈ Ω.support, Ω.framing x = Ω'.framing x

/-- Isotopy of framed graphs: a finite chain of isotopies. -/
def Isotopic : FramedGraph W ι κ → FramedGraph W ι κ → Prop :=
  Relation.ReflTransGen fun Ω Ω' => ∃ G, IsIsotopy G ∧ Agree Ω (G 0) ∧ Agree (G 1) Ω'

end FramedGraph

end FurtherTheory.GraphHQFT
