/-
Complex spin structures and lifts of boundary classes on a 2-handlebody.
-/
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.Invariance
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Proofs.Handlebody
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.ConnectingLift
import Canon.Lemmas.FurtherNotions.SpinSurface.SimplyConnected
import Canon.FurtherNotions.QuadraticCorrection

/-!
# The structures of a 2-handlebody

Complex spin structures of the boundary extend over a 2-handlebody, and so do coboundaries of
classes with values in `ℂ/aℤ`, as complex relative classes.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_structures`
-/

open Metric AlgebraicTopology FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

/-- **The structures of a 2-handlebody**: a fundamental cycle, an extension of a complex spin
structure of the boundary with a cocycle of its first Chern class, and a lift of the coboundary of a
class of the boundary. -/
theorem exists_structures {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
    {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin n → ℂ × ℂ → W} (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {j : C(M, W)} (hj : o.IsBoundary j oW)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (σ : SmoothEulerStructure (𝓡 3) M) {a : ℂ}
    (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1) :
    ∃ (z : singularChain W (2 + 2)) (S : AlmostComplexPair oW)
      (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
      (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
      Manifold.IsFundamentalCycle oW z ∧ RestrictsTo (-o) j S.spinC σ ∧
        S.IsChernClass (Submodule.Quotient.mk c) ∧ IsConnectingLift j u x := by
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  have : T2Space W := φ.t2Space
  have : CompactSpace W := φ.compactSpace
  have := SpinSurface.simplyConnectedSpace hW
  obtain ⟨S, hS⟩ := exists_restrictsTo (L := ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩)
    ⟨inferInstance, T, fun _ => rfl, φ, b, η, hW⟩ hj hjs σ
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨x, hx⟩ := exists_connectingLift oW hj.2.1 hj.2.2.1 u
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace oW
  exact ⟨z, S, c, x, hz, hS, hc, hx⟩

end FurtherNotions.QuadraticCorrection

end
