/-
Lemmas only: signed triples of small guarded fingers on stages.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.ThinExit
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.BirthTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageSteps

/-!
# Signed triples of small fingers on stages

On the surface of a stage let a finite guard of the first system and the cores of bands avoid the
bands.  Then the two waves of every small finger at a tangency make with the first system a signed
triple for the generators of one `Spinᶜ` structure.

## Main results

* `FurtherProofs.ContactClass.eventually_isSignedTriple_finger`: the triples.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerTheory FloerTheory.Differences
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsBandFamily IsDiagramFamily bandCurve)
open FarFloer.Signs (IsTangencyAt)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a : Fin A.diagram.d → Circle → A.diagram.Surface}
  {G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- **Small guarded fingers make signed triples.** -/
theorem eventually_isSignedTriple_finger [Fact (1 ≤ (3 : ℝ≥0∞))] {r : ℝ} {i₀ : Fin A.diagram.d}
    {u₀ : ℝ} {q : ℝ → ℝ} {ρ : ℝ} (hA : IsSide A.side) (hQf : Q.Finite)
    (hQ : IsGuard o .hat s A a (bandCurve G 0) Q) (hG : IsBandFamily (range A.diagram.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => r * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ)
    (m : Fin A.diagram.k) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (g₁ : A.IsSystemPair a (bandCurve G (-(c * r), 0)))
      (g₂ : A.IsSystemPair a (bandCurve G (c * r, 0))),
      ∃ (hc : IsDiagramFamily g₁.diagram (bandCurve G (c * r, 0)))
        (hbc : Crosses (bandCurve G (-(c * r), 0)) (bandCurve G (c * r, 0)))
        (h3 : circleSet a ∩ circleSet (bandCurve G (-(c * r), 0)) ∩
          circleSet (bandCurve G (c * r, 0)) = ∅) (Q' : Set A.diagram.Surface), Q ⊆ Q' ∧
        ∀ Δ : MultiAnalyticData (upperTriple (D := g₁.diagram) hc hbc g₂.crosses h3),
          IsSignedTriple Δ m (g₁.stage.spinSet s) (g₂.stage.spinSet s) Q' := by
  by_cases hsys : IsSystem (range A.diagram.w) a
  swap
  · exact Eventually.of_forall fun c g₁ => absurd g₁.lower hsys
  have ha := isDiagramFamily_of_isSystem hsys
  filter_upwards [eventually_isSignedTriple_waves A.k_eq_one m ha hQf
    (disjoint_union_right.1 hQ.1).1 hG W, nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop :
      Continuous fun c : ℝ => |c * r|) 0 0 (by simp)).eventually_lt_const one_pos)]
    with c hc hc1 g₁ g₂
  have hguard : ∀ {u : ℝ} (g : A.IsSystemPair a (bandCurve G (u, 0))), |u| < 1 →
      HasLoopGuard g.diagram (range A.diagram.w) Q (Subtype.val ⁻¹' A.spinTuples s a _) :=
    fun g hu => (hQ.move hQf (hG.isSmoothCircleIsotopy_bandCurve (by simp)
      (by simpa using hu))).hasLoopGuard_spinTuples g hA
  have hclosed : ∀ {b} (g : A.IsSystemPair a b),
      IsClassClosed g.diagram (Subtype.val ⁻¹' A.spinTuples s a b) := fun g =>
    (preimage_spinTuples_eq_spinSet g).symm ▸ Stage.isClassClosed_spinSet (A := g.stage) hA s
  have hb := isDiagramFamily_of_isSystem g₁.upper
  have hb' := isDiagramFamily_of_isSystem g₂.upper
  obtain ⟨hbc, h3, Q', hQ', h⟩ := hc hb hb' g₁.crosses g₂.crosses
    (A.spinTuples s a _) (A.spinTuples s a _)
    (by
      first
      | exact DInvariant.FloerAnalysis.MOV.Stage.respectsSteps_spinTuples hA ha hb hb'
          g₁.crosses g₂.crosses
      | exact DInvariant.MOV.Stage.respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses
      | exact DInvariant.FloerAnalysis.Stage.respectsSteps_spinTuples hA ha hb hb'
          g₁.crosses g₂.crosses
      | exact DInvariant.FloerAnalysis.MOV.respectsSteps_spinTuples hA ha hb hb'
          g₁.crosses g₂.crosses
      | exact DInvariant.FloerAnalysis.SpinClass.respectsSteps_spinTuples hA ha hb hb'
          g₁.crosses g₂.crosses
      | exact DInvariant.FloerAnalysis.respectsSteps_spinTuples hA ha hb hb'
          g₁.crosses g₂.crosses
      | exact DInvariant.SpinClass.respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses
      | exact DInvariant.respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses
      | exact FloerAnalysis.MOV.Stage.respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses
      | exact SpinClass.respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses
      | exact respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses
      | exact DInvariant.Stage.respectsSteps_spinTuples hA ha hb hb' g₁.crosses g₂.crosses)
    (hclosed g₁) (hclosed g₂)
    (hguard g₁ (by rwa [abs_neg])) (hguard g₂ hc1)
  refine ⟨⟨hb'.1, hb'.2, hb'.3, hb'.4⟩, hbc, h3, Q', hQ', fun Δ => ?_⟩
  rw [← preimage_spinTuples_eq_spinSet g₁, ← preimage_spinTuples_eq_spinSet g₂]
  exact h Δ

end FurtherProofs.ContactClass

end
