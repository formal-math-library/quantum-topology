/-
Lemmas only: an upper step between waves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.LeftBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedStep
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.WaveMaps

/-!
# A step between waves

From a wave to a wave through a middle one, which may be a wave of other bands on each side, there
is a step as soon as the counts of the two halves on the capped pieces give an equivalence.  The
slope of the left circles in the middle is chosen last.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveStep`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.isStep_of_waves`: the step.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **An upper step between waves.** -/
theorem isStep_of_waves (hadm : L.IsAdmissible) (hN : IsNiceBordered L) {A : Type} [Fintype A]
    [DecidableEq A] {eL : A → L.Generator} (heL : Injective eL) (hsh : IsShielded L eL)
    {dA : Matrix A A (ZMod 2)} {Qw : Set (GluedSurface L H)} (hQ : Qw.Finite)
    {G₁ G₂ : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hG₁ : IsBandFamily (fixedSide L H ∪ Qw) G₁) (hG₂ : IsBandFamily (fixedSide L H ∪ Qw) G₂)
    {s₀ s₁ r₁ r₂ : ℝ} (hs : |s₀| + 4 * |s₁ - s₀| < 1 / 2) (hr : |r₁| + 4 * |r₂ - r₁| < 1 / 2)
    (hne : s₀ ≠ s₁) (hne' : r₁ ≠ r₂) {c : Fin H.genus → Circle → GluedSurface L H}
    (hc : c = bandCurve G₁ (s₁, 0)) (hc' : c = bandCurve G₂ (r₁, 0))
    (h₀ : IsRightNode L H Qw (bandCurve G₁ (s₀, 0))) (h₁ : IsRightNode L H Qw c)
    (h₂ : IsRightNode L H Qw (bandCurve G₂ (r₂, 0)))
    {hxx₁ : CurveFamily.Crosses (S := (gluedBased L H).Surface) (bandCurve G₁ (s₀, 0)) c}
    {h3₁ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve G₁ (s₀, 0)) ∩
      circleSet c = ∅}
    {hxx₂ : CurveFamily.Crosses (S := (gluedBased L H).Surface) c (bandCurve G₂ (r₂, 0))}
    {h3₂ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet c ∩
      circleSet (bandCurve G₂ (r₂, 0)) = ∅}
    (hadm₁ : ∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₀ i).1
      (capped_of_node h₁ i).1 (capped_of_node h₀ i).2.1 hxx₁ (capped_of_node h₁ i).2.1
      (h3₁ i)).IsAdmissible)
    (hadm₂ : ∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₁ i).1
      (capped_of_node h₂ i).1 (capped_of_node h₁ i).2.1 hxx₂ (capped_of_node h₂ i).2.1
      (h3₂ i)).IsAdmissible)
    {R₁ R₂ S₀ S₂ : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop}
    (htri₁ : HasTriangleUnits h₀ h₁ hxx₁ h3₁ (topPoint G₁ (s₀, 0) (s₁, 0)) R₁)
    (htri₂ : HasTriangleUnits h₁ h₂ hxx₂ h3₂ (topPoint G₂ (r₁, 0) (r₂, 0)) R₂)
    (hpair₀ : HasPairUnits h₀ S₀) (hpair₂ : HasPairUnits h₂ S₂)
    (hs₀ : HasSplitCounts L h₀.diagram eL dA) (hs₂ : HasSplitCounts L h₂.diagram eL dA)
    (hequiv : ∀ [Fintype (MatchedGenerator L h₀.diagram eL)]
      [DecidableEq (MatchedGenerator L h₀.diagram eL)]
      [Fintype (MatchedGenerator L h₁.diagram eL)]
      [Fintype (MatchedGenerator L h₂.diagram eL)]
      [DecidableEq (MatchedGenerator L h₂.diagram eL)]
      (G : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2))
      (G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2))
      (dR₀ : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₀.diagram eL)
        (ZMod 2))
      (dR₂ : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL)
        (ZMod 2)),
      IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h₁.diagram) G →
      IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G' →
      IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h₀.diagram) dR₀ →
      IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR₂ →
      IsTriangleCount h₀ h₁ (topPoint G₁ (s₀, 0) (s₁, 0)) R₁ eL G →
      IsTriangleCount h₁ h₂ (topPoint G₂ (r₁, 0) (r₂, 0)) R₂ eL G' →
      IsDiscCount h₀ S₀ eL dR₀ → IsDiscCount h₂ S₂ eL dR₂ →
      dR₀ * dR₀ = 0 → dR₂ * dR₂ = 0 → dR₀ * (G * G') = (G * G') * dR₂ →
      IsMatrixEquivalence (matchedIdem L h₀.diagram) dR₀ (matchedIdem L h₂.diagram) dR₂
        (G * G')) :
    IsStep L h₀.diagram h₂.diagram eL dA univ := by
  obtain ⟨B, hB⟩ := exists_leftBands L H
  obtain ⟨U, hU, hUd, hmaps⟩ := exists_waveMaps (H := H) hB hadm hN
  have hab : crossings L ⊆ L.alphaSet ∩ L.betaSet := inter_subset_inter_left _ sdiff_subset
  have hmid' := eventually_middle_node (Qw := Qw) hB hQ hU hUd
  have e₁ : ∀ᶠ v in 𝓝[≠] (0 : ℝ), ∀ hd hx hd' hx' eA eA',
      (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      HasUpperMap h₀ h₁ hxx₁ h3₁ (b := pushedWith L H B 0 (bandCurve G₁ (s₀, 0)))
        (b' := pushedWith L H B v c) hd hx hd' hx' (topPoint G₁ (s₀, 0) (s₁, 0)) eL eA eA' := by
    subst hc
    exact (hmaps hQ hG₁ hs hne h₀ h₁ hxx₁ h3₁ hadm₁ heL hsh).mono fun v h => h.1
  have e₂ : ∀ᶠ v in 𝓝[≠] (0 : ℝ), ∀ hd hx hd' hx' eA eA',
      (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      HasUpperMap h₁ h₂ hxx₂ h3₂ (b := pushedWith L H B v c)
        (b' := pushedWith L H B 0 (bandCurve G₂ (r₂, 0))) hd hx hd' hx'
        (topPoint G₂ (r₁, 0) (r₂, 0)) eL eA eA' := by
    subst hc'
    exact (hmaps hQ hG₂ hr hne' h₁ h₂ hxx₂ h3₂ hadm₂ heL hsh).mono fun v h => h.2
  obtain ⟨v, hm₁, hm₂, hnode⟩ := (e₁.and (e₂.and (nhdsWithin_le_nhds hmid'))).exists
  obtain ⟨hd₀, hx₀, -⟩ := hmid'.self_of_nhds h₀
  obtain ⟨hd₁, hx₁, -, -, -, hnum⟩ := hnode h₁
  obtain ⟨hd₂, hx₂, -⟩ := hmid'.self_of_nhds h₂
  intro _ _ _ _ _ _
  exact isStep_of_pushed h₀ h₁ h₂ hB (fun p hp => (hU p (hab hp)).2) (hUd.mono hab) hxx₁ h3₁ hxx₂
    h3₂ hd₀ hx₀ hd₁ hx₁ hd₂ hx₂ hnum _ _ htri₁ htri₂ hpair₀ hpair₂ eL heL dA hs₀ hs₂
    (hm₁ hd₀ hx₀ hd₁ hx₁) (hm₂ hd₁ hx₁ hd₂ hx₂) hequiv

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
