/-
The linearised equation at a disc of a tamed path is Fredholm.
-/
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Convergence

/-!
# Linearised equations are Fredholm

In every chart family of which a disc of a tamed path is a section, the linearised equation is the
operator of a representative of the disc, so it is Fredholm, with the index of this operator.

## Main results

* `SeidelSmith.IsStraightPair.linearisation_eq`: the linearised equation as the operator of a
  representative.
* `SeidelSmith.IsStraightPair.hasFredholmDiscs`: it is Fredholm.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath lead)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation linOperator)

noncomputable section

namespace SeidelSmith.IsStraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} (hT : IsStraightPair (d := d) Tα Tβ)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ J) {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

include hT hJ

/-- The section of a disc gives a representative of its class, and the linearised equation at the
section is the operator of the representative. -/
theorem linearisation_eq (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) :
    (Transverse.chartRep Φ J (CR.rep ξ)).IsOver
        (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) ∧
      linearisation Φ J ξ = linOperator (lead (Transverse.chartRep Φ J (CR.rep ξ)) J)
        (Transverse.chartRep Φ J (CR.rep ξ)).potential := by
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  have hab := hT.isStripCoeff_const hJ h (EuclideanSpace ℝ (Fin 0))
  exact ⟨Transverse.isOver_chartRep hJ.1 h hab hu.isWhitneyDisk hsm hends hξ,
    Transverse.linearisation_eq_linOperator hp hp' hJ.1 h hab hsm hends hξ⟩

/-- **Discs are Fredholm.**  The linearised equation at every disc of a tamed path is Fredholm. -/
theorem hasFredholmDiscs (hp : 2 < p) (hp' : p ≠ ⊤)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hend : ∀ z ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      StripIndex.IsEndBasis Tα Tβ z B θ) :
    HasFredholmDiscs p Tα Tβ J := by
  intro x y u hu Φ Ψ V W ρ R h ξ hξ
  obtain ⟨hr, hlin⟩ := hT.linearisation_eq hJ hp hp' hu h hξ
  obtain ⟨Bm, θm, hx⟩ := hend x hu.left_mem
  obtain ⟨Bp, θp, hy⟩ := hend y hu.right_mem
  have hI' : IsTamedPath Tα Tβ (complexStructurePath (d := d) X) := ⟨hI, fun z => by
    obtain ⟨β, hβ, -, hα, hβ'⟩ := hJ.2 z
    exact ⟨β, hβ, fun s _ v hv => hβ.pos v hv, hα, hβ'⟩⟩
  obtain ⟨G, B, θ, hG, hB, -⟩ :=
    StripIndex.exists_stripGauge hT.flattened_fst hT.flattened_snd hI' hr hx hy
  rw [hlin]
  exact (hG.isFredholm_index hp hp' hI hJ hr hx hB).1

end SeidelSmith.IsStraightPair
