/-
The products of the corners of a level on the geometry of a surgery.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FrameAngle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductFamilies

/-!
# The products of a level

On the geometry of a surgery the frame lies on the surface of the tube, so its angle has positive
derivative across the band and generic families near the complex structure have the products of
the corners of every twisted system zero: the hypothesis of the twisted triangle of a level.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_nhds_meetsGeneric_product`: the families.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The products of the corners of a level are zero** for generic families near the complex
structure, at all bounds up to the turns. -/
theorem exists_nhds_meetsGeneric_product {c : ℝ} {m a : ℕ}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
      G.φ G.γ (G.δ c m a))
    (Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap))) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin (G.t + 1) → ℂ) (SymmetricProductSpace G.S (G.t + 1))),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))) ∧
      ∀ N : ℕ, 0 < N → N ≤ a → N + a + 1 ≤ m →
        Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
          (L' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) => ∀ k v,
          ∑ i : Fin q, triangleSum (twistedValue N m) (shiftedFamily G.F G.φ G.γ)
            (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) L'
            (D.firstCorner ((i : ℕ) : ℤ)) (D.secondCorner k) v = 0 :=
  IsTwistedSystem.exists_nhds_meetsGeneric_product_zero G.picture G.gap Δ G.le_half G.isEmbedding
    (fun _ hr => G.frame.fderiv_angle_pos G.isCollar hr) D.secondCorner fun _ => rfl

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
