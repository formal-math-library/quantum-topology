/-
Moving the coupons of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph

/-!
# Moving the coupons of a framed graph

The coupons of a framed graph may be replaced by other squares that meet the arcs in the same way.
If the framing is a continuous field on the whole manifold, a smooth family of such squares is an
isotopy of framed graphs.

## Main definitions and results

* `FurtherTheory.GraphHQFT.FramedGraph.CouponsFit`: squares that can take the place of the coupons.
* `FurtherTheory.GraphHQFT.FramedGraph.isotopic_replaceCoupons`: the isotopy.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ} {b : κ → ℝ × ℝ → W.W}

variable (Ω b) in
/-- The squares `b` can take the place of the coupons of the framed graph `Ω`. -/
structure CouponsFit : Prop where
  contMDiffOn : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (b c) couponSquare
  injective : ∀ c c', ∀ q ∈ couponSquare, ∀ q' ∈ couponSquare, b c q = b c' q' → c = c' ∧ q = q'
  /-- The arcs meet the squares in the same points as the coupons, and on the bases. -/
  arc_eq : ∀ r c, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ couponSquare, Ω.arc r τ = b c q →
    Ω.arc r τ ∈ Ω.coupon c '' couponSquare ∧ (q.2 = 0 ∨ q.2 = 1)
  image_subset : ∀ c, Ω.coupon c '' couponSquare ⊆ b c '' couponSquare
  notMem_boundary : ∀ c, ∀ q ∈ couponSquare, b c q ∉ (𝓡∂ (2 + 1)).boundary W.W
  isPositiveFrame : ∀ c, ∀ q ∈ couponSquare,
    IsPositiveFrame ![couponVelocity (b c) q (1, 0), couponVelocity (b c) q (0, 1),
      Ω.framing (b c q)]

/-- The framed graph with the squares `b` in the place of the coupons. -/
def replaceCoupons (hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hb : Ω.CouponsFit b) : FramedGraph W ι κ where
  arc := Ω.arc
  coupon := b
  framing := Ω.framing
  contMDiffOn_arc := Ω.contMDiffOn_arc
  contMDiffOn_coupon := hb.contMDiffOn
  arc_injective := Ω.arc_injective
  coupon_injective := hb.injective
  arc_coupon r c τ hτ q hq h := by
    obtain ⟨⟨q', hq', h'⟩, h1⟩ := hb.arc_eq r c τ hτ q hq h
    exact ⟨(Ω.arc_coupon r c τ hτ q' hq' h'.symm).1, h1⟩
  arc_mem_boundary_iff r τ hτ := (Ω.arc_mem_boundary_iff r τ hτ).trans <| and_congr_right fun _ =>
    forall_congr' fun c => not_congr ⟨fun h => hb.image_subset c h, fun ⟨q, hq, h⟩ =>
      (hb.arc_eq r c τ hτ q hq h.symm).1⟩
  coupon_notMem_boundary := hb.notMem_boundary
  arc_notMem_boundaryPoints := Ω.arc_notMem_boundaryPoints
  continuousOn_framing := hV.continuousOn
  linearIndependent_arc := Ω.linearIndependent_arc
  isPositiveFrame_coupon := hb.isPositiveFrame
  framing_tangent := Ω.framing_tangent

/-- **Moving the coupons.**  A smooth family of squares that can take the place of the coupons,
starting with the coupons themselves, is an isotopy of framed graphs. -/
theorem isotopic_replaceCoupons
    (hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    {a : ℝ → κ → ℝ × ℝ → W.W}
    (ha : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ × ℝ => a p.1 c p.2)
      (Icc 0 1 ×ˢ couponSquare))
    (h₀ : ∀ c, EqOn (a 0 c) (Ω.coupon c) couponSquare)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, Ω.CouponsFit (a u)) :
    Ω.Isotopic (replaceCoupons hV (h 1 (right_mem_Icc.2 zero_le_one))) := by
  refine .single ⟨fun u => replaceCoupons hV (h (projIcc 0 1 zero_le_one u) (Subtype.property _)),
    ⟨fun r => ?_, fun c => ?_, (hV.comp continuous_snd).continuousOn⟩,
    ⟨fun r τ _ => rfl, fun c q hq => ?_, fun x _ => rfl⟩,
    ⟨fun r τ _ => rfl, fun c q _ => ?_, fun x _ => rfl⟩⟩
  · exact (Ω.contMDiffOn_arc r).comp (t := Icc 0 1) (f := fun p : ℝ × ℝ => p.2)
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · refine (ha c).congr fun p hp => ?_
    simp only [replaceCoupons, projIcc_of_mem _ hp.1]
  · simp only [replaceCoupons, projIcc_left]
    exact (h₀ c hq).symm
  · simp only [replaceCoupons, projIcc_right]

end FurtherTheory.GraphHQFT.FramedGraph
