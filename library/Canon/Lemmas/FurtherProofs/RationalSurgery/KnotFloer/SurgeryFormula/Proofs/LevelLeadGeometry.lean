/-
The inputs of the degrees at a level on the geometry of a surgery.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FrameAngle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedNextWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductArcs

/-!
# The inputs of the degrees at a level

On the geometry of a surgery the cores and the lower circles span the surface, as they present the
three-sphere, and the factors at the meridian of one window and of neighbouring windows give the
reference triangles of the products of the corners, hence their arcs.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_degree_eq_sum_cores`: the circles span.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_corner_arcs`: the arcs of the products.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n) {c : ℝ} {m a : ℕ}
  (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
    G.φ G.γ (G.δ c m a))

include D

/-- **The lower circles and the cores span the surface.** -/
theorem exists_degree_eq_sum_cores (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (ℓ : C(Circle, G.S)) :
    ∃ i j : Fin (G.t + 1) → ℤ, ∀ f : C(G.S, Circle),
      Circle.degree (f.comp ℓ) =
        ∑ k, i k * Circle.degree (f.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (f.comp ⟨G.F.core k, G.F.isCurveFamily_core.continuous k⟩) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact PointedDiagram.IsDiagramOf.degree_eq_sum (D.isDiagramOf_cores G.isCollar ho G.isTunnel
    G.isHandlebody G.oS_eq G.preserves (D.base_notMem G.picture G.gap)) ℓ

/-- **The arcs of the products of the corners.** -/
theorem exists_corner_arcs
    (Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)))
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ} (hM : IsBandLifts G.F M)
    (hγ : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hγ)
    (hδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hδ) (w v : ℤ)
    (hv : v = w ∨ v = w - 1) :
    ∃ Δa Δb Δc, HasArcs (shiftedFamily G.F G.φ G.γ) (fractionalFamily G.F (G.δ c m a)) G.F.core
        G.p (D.firstCorner (n * w)).1 (D.secondCorner (D.windowResidue v)).1
        (D.thirdCorner (D.windowResidue v)).1 Δa Δb Δc 0 ∧
      Δb G.F.μ = cornerAngles G.F G.a₀ G.δ₀ q m a c G.φ w G.F.μ -
        secondAngles G.F G.a₀ q v G.F.μ ∧
      Δc G.F.μ = coreAngles G.F q n m a G.ε (G.b + c) v G.F.μ -
        (G.b + slotLevel q G.ε (n * v)) - (m * (w - 1) : ℤ) * (2 * π) := by
  obtain ⟨hk, -⟩ := D.strandParam_windowResidue v
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, D.IsMeridianFactor G.p (D.windowResidue v) w v Ψ := by
    rcases hv with rfl | hv
    · exact D.exists_meridianFactor_self G.picture _ _ hk
    · obtain rfl : w = v + 1 := by omega
      exact D.exists_meridianFactor_next G.picture G.gap
        (fun r hr => G.frame.fderiv_angle_pos G.isCollar hr) _ _ hk
  obtain ⟨ψ₀, f₀, h₀, -⟩ := hΨ.exists_oddCount G.picture G.gap Δ
  exact D.exists_product_arcs G.picture G.gap G.le_half G.isEmbedding hM hγ hδ hv h₀

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
