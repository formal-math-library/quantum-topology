/-
Framed graphs of arcs and coupons in a standard position.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Framed graphs in a standard position

In a framed graph in standard position the framing is a smooth field, the coupons are squares in
coordinates whose last one runs along the framing, the arcs leave the coupons straight at equally
spaced places, and the other ends of the arcs are transversal to the boundary.

## Main definitions

* `FurtherTheory.GraphHQFT.IsTangentField`: smooth fields tangent to the boundary.
* `FurtherTheory.GraphHQFT.FramedGraph.HasBoxes`: coordinates around the coupons.
* `FurtherTheory.GraphHQFT.FramedGraph.IsNormal`: framed graphs in standard position.
-/

open Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- The field `V` is smooth and tangent to the boundary. -/
structure IsTangentField (V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x) : Prop where
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
    (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
  apply_zero : ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.W, chartCoords (V x) 0 = 0

namespace FramedGraph

/-- The maps `F c` are coordinates around the coupons: the coupon is the unit square at the height
`0`, and the framing is the derivative along the third coordinate. -/
structure HasBoxes (Ω : FramedGraph W ι κ) (F : κ → ℝ × ℝ × ℝ → W.W) : Prop where
  contMDiff : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (F c)
  isMIntegralCurve : ∀ c s t, IsMIntegralCurve (fun z => F c (s, t, z)) Ω.framing
  apply_zero : ∀ c, ∀ q ∈ couponSquare, F c (q.1, q.2, 0) = Ω.coupon c q

/-- The framed graph `Ω` is in **standard position**.  The list `legs c top` holds the ends of arcs
on a base of the coupon `c`, from left to right; the end `e` of an arc is at the time
`1 - level e`. -/
structure IsNormal (Ω : FramedGraph W ι κ) (F : κ → ℝ × ℝ × ℝ → W.W)
    (legs : κ → Bool → List (ι × Bool)) : Prop where
  isTangentField : IsTangentField Ω.framing
  hasBoxes : Ω.HasBoxes F
  /-- Attached arcs are straight near the coupon. -/
  arc_eq : ∀ c top (i : Fin (legs c top).length), ∀ᶠ t in 𝓝 (0 : ℝ),
    level ((legs c top).get i).2 + t ∈ Icc (0 : ℝ) 1 →
      Ω.arc ((legs c top).get i).1 (1 - (level ((legs c top).get i).2 + t)) =
        F c (joint (legs c top).length i ((legs c top).get i).2 top (1 / 2) t 0)
  /-- The other ends are on the boundary and transversal to it. -/
  transversal : ∀ r e, (∀ c top, (r, e) ∉ legs c top) →
    Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W ∧
      chartCoords (arcDeriv (Ω.arc r) (1 - level e)) 0 ≠ 0

end FramedGraph

end FurtherTheory.GraphHQFT
