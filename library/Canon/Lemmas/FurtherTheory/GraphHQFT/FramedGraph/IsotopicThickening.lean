/-
Every framed graph is isotopic to one with thickened strata.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ArcNeighbourhoods
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Places
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.SmoothFraming
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.StraightEnds
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.TransversalEnds

/-!
# Thickening a framed graph after an isotopy

An isotopy makes the framing of a framed graph smooth, its arcs straight where they leave a coupon
and transversal to the boundary, and brings them to equally spaced places on the coupons.  Then its
strata can be thickened.

## Main result

* `FurtherTheory.GraphHQFT.FramedGraph.exists_isotopic_thickens`
-/

open Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- **Every framed graph of arcs and coupons is isotopic to one with thickened strata.** -/
theorem exists_isotopic_thickens [Finite ι] [Finite κ] (Ω : FramedGraph W ι κ) :
    ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧ ∃ Γ : RibbonGraph W, Γ.Thickens Ω' := by
  obtain ⟨Ω₁, h1, -, -, hV₁⟩ := Ω.exists_isotopic_smooth
  obtain ⟨F, hF⟩ := Ω₁.exists_hasBoxes hV₁
  obtain ⟨Ω₂, h2, hf₂, hc₂, he₂, hs₂⟩ := exists_isotopic_isStraight hV₁ hF
  obtain ⟨Ω₃, h3, hf₃, hc₃, he₃, hs₃, ht₃⟩ := exists_isotopic_transversal (hf₂.symm ▸ hV₁)
  have hf := hf₃.trans hf₂
  have hc := hc₃.trans hc₂
  have hs (r : ι) (e : Bool) (c : κ) (h : Ω₃.arc r (1 - level e) ∈ Ω₃.coupon c '' couponSquare) :
      ∃ top, ∃ x ∈ Icc (0 : ℝ) 1, Ω₃.LeavesStraight F r e c top x := by
    have hl : 1 - level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    obtain ⟨⟨x, y⟩, hq, h⟩ := h
    obtain ⟨top, rfl⟩ : ∃ top, y = level top := by
      rcases (Ω₃.arc_coupon r c _ hl _ hq h.symm).2 with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    have h5 := hs₂ r e c top x hq.1 (by rw [← he₂, ← he₃, ← h, hc])
    have h6 : Tendsto (fun t => 1 - (level e + t)) (𝓝 0) (𝓝 (1 - level e)) :=
      (by fun_prop : Continuous fun t => 1 - (level e + t)).tendsto' _ _ (by simp)
    refine ⟨top, x, hq.1, ?_⟩
    filter_upwards [h5, h6.eventually (hs₃ r e fun h7 =>
      ((Ω₂.arc_mem_boundary_iff r _ hl).1 h7).2 c ⟨_, hq, by rw [← hc₃, h, he₃]⟩)] with t h7 h8 h9
    rw [h8 ⟨by linarith [h9.2], by linarith [h9.1]⟩, h7 h9]
  obtain ⟨Ω₄, F', legs, h4, hN⟩ := exists_isNormal (hf.symm ▸ hV₁)
    ⟨hF.contMDiff, fun c s t => hf.symm ▸ hF.isMIntegralCurve c s t,
      fun c q hq => hc.symm ▸ hF.apply_zero c q hq⟩ hs fun r e h => ht₃ r e (he₃ r e ▸ h)
  obtain ⟨Ω₅, F'', h5, hT⟩ := hN.exists_isThickNormal
  exact ⟨Ω₅, h1.trans (h2.trans (h3.trans (h4.trans h5))), hT.exists_thickens⟩

end FurtherTheory.GraphHQFT.FramedGraph
