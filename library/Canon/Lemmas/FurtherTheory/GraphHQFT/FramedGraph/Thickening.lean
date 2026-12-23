/-
Framed graphs and their thickenings.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.OfBoxes

/-!
# Thickening framed graphs

A thickened ribbon graph is a framed graph of arcs and coupons with thickened strata.

## Main definition and result

* `FurtherTheory.GraphHQFT.RibbonGraph.Thickens`: the strata and the framing are those of the
  thickened graph.
* `FurtherTheory.GraphHQFT.RibbonGraph.exists_thickens`: every thickened graph thickens one.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- The thickened graph `Γ` thickens the framed graph `Ω`: up to their numbering the arcs and
coupons are the middle lines, run downwards, and the squares at height `0` of the boxes of `Γ`, and
the framing points along the third coordinate of the boxes. -/
def Thickens (Γ : RibbonGraph W) (Ω : FramedGraph W ι κ) : Prop :=
  ∃ (e : Fin Γ.arcs ≃ ι) (e' : Fin Γ.coupons ≃ κ),
    (∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc (e r) τ = Γ.arc r (1 / 2, 1 - τ, 0) ∧
      chartCoords (Ω.framing (Ω.arc (e r) τ)) = chartCoords
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ => Γ.arc r (1 / 2, 1 - τ, z)) 0 (1 : ℝ))) ∧
    ∀ c, ∀ q ∈ couponSquare, Ω.coupon (e' c) q = Γ.coupon c (q.1, q.2, 0) ∧
      chartCoords (Ω.framing (Ω.coupon (e' c) q)) = chartCoords
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ => Γ.coupon c (q.1, q.2, z)) 0 (1 : ℝ))

/-- **Every thickened ribbon graph** thickens a framed graph of arcs and coupons. -/
theorem exists_thickens (Γ : RibbonGraph W) :
    ∃ Ω : FramedGraph W (Fin Γ.arcs) (Fin Γ.coupons), Γ.Thickens Ω :=
  ⟨Γ.toFramedGraph, Equiv.refl _, Equiv.refl _,
    fun r _ hτ => ⟨rfl, framing_thick (line_mem_plate r hτ)⟩,
    fun c _ hq => ⟨rfl, framing_thick (square_mem_plate c hq)⟩⟩

end FurtherTheory.GraphHQFT.RibbonGraph
