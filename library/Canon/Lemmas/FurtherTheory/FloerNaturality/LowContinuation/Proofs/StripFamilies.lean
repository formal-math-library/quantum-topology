/-
Families over the strip between two paths join them as paths of the data.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Joining
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.TransverseStrip
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.StripJoining
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.Naturality.ContinuationTransverse

/-!
# Families over the strip as joinings

A family over the strip `[0, 1] × ℝ` may take any values at other arguments.  After a change of
these values it is a joining of the two paths by paths of the data; the moduli spaces and their
transversality do not see the change.  So a family over the strip between two paths that are regular
in low index on a set of generators is regular in low index there when its strips between these
generators are cut out transversally, and two such paths always have a joining of this kind.

## Main results

* `FurtherTheory.FloerNaturality.exists_isLowRegularJoining_of_isStripFamily`: a given family.
* `FurtherTheory.FloerNaturality.exists_isLowRegularJoining`: existence.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis.Continuation (IsPathJoining)

variable {D : PointedDiagram} (A : AnalyticData D)
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

variable {U : Set (EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {S : Set D.Generator}
  (hr : IsLowRegular p S J) (hr' : IsLowRegular p S J')

include hp hp' hr hr'

/-- **A family over the strip** between two paths that are regular in low index on a set of
generators is regular in low index there, when its strips between these generators are cut out
transversally. -/
theorem exists_isLowRegularJoining_of_isStripFamily
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric U J J' T
      K)
    (htr : ∀ x ∈ S, ∀ y ∈ S,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, IsTransverseStrip K φ u) :
    ∃ (N : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (R : ℝ),
      IsLowRegularJoining A p S N J J' R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N t s = K s t := by
  obtain ⟨N, R, hjoin, hN, hNK⟩ := exists_isPathJoining_of_isStripFamily A h
  have hKN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = (fun s t => N t s) s t := fun s hs t =>
    (hNK s hs t).symm
  refine ⟨N, R, ⟨hjoin, hN, hr, hr', fun x hx y hy φ _ _ _ u hu _ => ?_⟩, hNK⟩
  exact IsTransverseStrip.isRegularMember A hp hp' hjoin hN hu
    ((htr x hx y hy φ u ((continuationModuli_congr hKN φ).symm ▸ hu)).congr hKN)

/-- **Existence.**  Two paths of the data that are regular in low index on a set of generators are
joined by a family that is regular in low index there and has transversally cut out moduli
spaces. -/
theorem exists_isLowRegularJoining (hJ : A.IsPath J) (hJ' : A.IsPath J') :
    ∃ N : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      IsLowRegularJoining A p S N J J' 1 ∧
        IsTransverseStripFamily (fun s t => N t s) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) := by
  obtain ⟨N, hjoin, hN, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ hJ'
  exact ⟨N, ⟨hjoin, hN, hr, hr', fun x _ y _ φ _ _ _ => hreg x y φ⟩,
    FloerTheory.ContinuationEdge.isTransverseStripFamily' A hp hp' hjoin hN
      (isStraightJoining_of_isPathJoining A hjoin hN) hreg⟩

end FurtherTheory.FloerNaturality

end
