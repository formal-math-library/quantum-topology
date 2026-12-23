/-
What follows from a property of generic paths holds for generic paths.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.DiagramTransport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# What follows from a property of generic paths holds for generic paths

## Main results

* `FloerTheory.CorrectionTermTests.holdsForGenericPath_mono`: What follows from a property of generic
  paths holds for generic paths.
* `FloerTheory.CorrectionTermTests.isAdmissibleFor_plus_of_infinity`: a diagram admissible for the
  infinity flavour is admissible for the plus flavour.
* `FloerTheory.CorrectionTermTests.isCarriedBy_self`: the identity carries every structure to itself.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTermTests

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}

omit [CompactSpace Y] in
/-- What follows from a property of generic paths holds for generic paths. -/
theorem holdsForGenericPath_mono {D : AnalyticDiagram o} {P Q : D.StructurePath → Prop}
    (h : D.HoldsForGenericPath P) (hPQ : ∀ J, P J → Q J) : D.HoldsForGenericPath Q := by
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := h
  exact ⟨U, hUo, hU, G, hG, hGd, fun J hJ => hPQ _ (hGP J hJ)⟩

/-- A diagram admissible for the infinity flavour is admissible for the plus flavour. -/
theorem isAdmissibleFor_plus_of_infinity {D : AnalyticDiagram o}
    (h : D.IsAdmissibleFor .infinity t) : D.IsAdmissibleFor .plus t := by
  have hs := h.1 (show (-1 : ℤ) ∈ Flavour.infinity.levels from trivial)
  refine ⟨fun hl => absurd hl (show ¬ (0 : ℤ) ≤ -1 by norm_num), fun _ φ hφ hne hk => ?_⟩
  refine ⟨by simpa using hs φ hφ hne 0 (by simpa using hk), ?_⟩
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨q, hq, hq'⟩ := hs (fun y => -φ y) (HeegaardFloer.isPeriodicDomain_neg hφ)
    ⟨y, hy, neg_ne_zero.2 hy'⟩ 0 (by simpa using hk.neg)
  exact ⟨q, hq, by simpa using hq'⟩

omit [CompactSpace Y] [T2Space Y] in
/-- The identity carries every structure to itself. -/
theorem isCarriedBy_self (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    IsCarriedBy (Diffeomorph.refl (𝓡 3) Y ∞) t t := by
  induction t using Quotient.ind with
  | _ u => exact isCarriedBy_mk _ u.2 u.2 (fun q => by simp [mfderiv_id]; rfl) rfl rfl

end FloerTheory.CorrectionTermTests

end
