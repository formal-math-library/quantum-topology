/-
The value of a diagram made of one upright coupon with straight ribbons on its top base.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.StraightCoupon
import Canon.Lemmas.RibbonGraph.Eval.Centred

/-!
# Upright coupons

A diagram without bottom points made of one coupon in the plane of the centres, whose sides are
horizontal and vertical, and of vertical ribbons from its top base up to the points of the top,
all framed towards the viewer, has as value the colour of its coupon: it is a coupon with
straight legs all of which lie on the top base.

## Main results

* `LatticeConjectures.Skein.arrow_presentedVal_of_uprightCoupon`: the value is the colour of the
  coupon, as an arrow.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB
open RibbonGraphB.Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V} {B : Boundary V}

/-- **The value of an upright coupon is the colour of its coupon.** The diagram has one coupon in
the plane of the centres with horizontal and vertical sides; every ribbon leaves its top base
and rises straight, framed towards the viewer. -/
theorem arrow_presentedVal_of_uprightCoupon (hθ : TensorCat.IsRibbon θ) (hB : B.IsCentred)
    (D : Diagram (Boundary.empty : Boundary V) B) {c : Fin D.graph.coupons}
    (hc : ∀ c', c' = c) (hleg : ∀ r, (r, false) ∈ D.graph.legs c true)
    {y : Fin D.graph.ribbons → ℝ} {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
    (hh : ∀ r, StrictMonoOn (h r) (Icc 0 1))
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s))
    (hframing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0))
    (hρ : StrictMonoOn ρ (Icc 0 1))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) :
    Arrow.mk (D.presentedVal hθ Boundary.isCentred_empty hB) =
      Arrow.mk (D.colouring.coupon c) :=
  arrow_presentedVal_of_straightCoupon hθ Boundary.isCentred_empty hB D hc
    (fun r => Or.inl (hleg r)) hh hstrand hframing hρ hplaque

end LatticeConjectures.Skein

end
