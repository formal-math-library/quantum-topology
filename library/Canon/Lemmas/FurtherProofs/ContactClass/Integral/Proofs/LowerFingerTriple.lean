/-
Lemmas only: signed triples of small guarded fingers of the first system on stages.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.LowerMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.BirthTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerLabels
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts

/-!
# Signed triples of small fingers of the first system

On the surface of a stage let bands avoid a finite guard of their cores and the second system.  Then
the two waves of every small finger at a tangency make with the second system, which comes first, a
signed triple for the generators of one `Spinᶜ` structure.

## Main results

* `FurtherProofs.ContactClass.eventually_isSignedTriple_finger_lower`: the triples.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerTheory
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Signs (IsTangencyAt)
open FurtherProofs.FloerNaturality (swapGenerator)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Small guarded fingers of the first system make signed triples.** -/
theorem eventually_isSignedTriple_finger_lower [Fact (1 ≤ (3 : ℝ≥0∞))]
    {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
    {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {b : Fin A.diagram.d → Circle → A.diagram.Surface}
    {G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface} {Q : Set A.diagram.Surface} {r : ℝ}
    {i₀ : Fin A.diagram.d} {u₀ : ℝ} {q : ℝ → ℝ} {ρ : ℝ} (hA : IsSide A.side) (hQf : Q.Finite)
    (hQ : IsGuard o .hat s A (bandCurve G 0) b Q) (hG : IsBandFamily (range A.diagram.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => r * Real.sin u) (fun i => b i ∘ Circle.exp) i₀ u₀ q ρ)
    (m : Fin A.diagram.k) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (g₁ : A.IsSystemPair (bandCurve G (-(c * r), 0)) b)
      (g₂ : A.IsSystemPair (bandCurve G (c * r, 0)) b),
      ∃ (hbc : Crosses (bandCurve G (-(c * r), 0)) (bandCurve G (c * r, 0)))
        (h3 : circleSet b ∩ circleSet (bandCurve G (-(c * r), 0)) ∩
          circleSet (bandCurve G (c * r, 0)) = ∅) (Q' : Set A.diagram.Surface), Q ⊆ Q' ∧
        ∀ Δ : MultiAnalyticData (lowerStageTriple g₁ g₂ hbc h3),
          IsSignedTriple Δ m (swapGenerator ⁻¹' g₁.stage.spinSet s)
            (swapGenerator ⁻¹' g₂.stage.spinSet s) Q' := by
  by_cases hsys : IsSystem (range A.diagram.w) b
  swap
  · exact Eventually.of_forall fun c g₁ => absurd g₁.upper hsys
  have hb := isDiagramFamily_of_isSystem hsys
  filter_upwards [eventually_isSignedTriple_waves A.k_eq_one m hb hQf
    (disjoint_union_right.1 hQ.1).2 hG W, nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop :
      Continuous fun c : ℝ => |c * r|) 0 0 (by simp)).eventually_lt_const one_pos)]
    with c hc hc1 g₁ g₂
  have hguard : ∀ {u : ℝ}, |u| < 1 → IsGuard o .hat s A (bandCurve G (u, 0)) b Q := fun hu =>
    hQ.moveLower hQf hsys (hG.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hu))
  obtain ⟨hbc, h3, Q', hQ', h⟩ := hc (isDiagramFamily_of_isSystem g₁.lower)
    (isDiagramFamily_of_isSystem g₂.lower) (crosses_symm g₁.crosses) (crosses_symm g₂.crosses) _ _
    (Stage.respectsSteps_spinTuples_swap hA hb (isDiagramFamily_of_isSystem g₁.lower)
      (isDiagramFamily_of_isSystem g₂.lower) (crosses_symm g₁.crosses) (crosses_symm g₂.crosses))
    (isClassClosed_spinTuples_dual hA g₁) (isClassClosed_spinTuples_dual hA g₂)
    (hasLoopGuard_spinTuples_dual hA g₁ (hguard (by rwa [abs_neg])))
    (hasLoopGuard_spinTuples_dual hA g₂ (hguard hc1))
  exact ⟨hbc, h3, Q', hQ', fun Δ => (congrArg₂ (IsSignedTriple Δ m · · Q')
    (preimage_spinTuples_dual g₁) (preimage_spinTuples_dual g₂)).mp (h Δ)⟩

end FurtherProofs.ContactClass

end
