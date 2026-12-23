/-
Lemmas only: a straight rectangle of the interchanged diagram counts one.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideUnits
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries

/-!
# A rectangle between two lower circles

The entries of the differential of a based diagram are the transposed entries of the interchanged
one for the reversed path.  So a straight rectangle with its horizontals on two lower circles,
off the basepoints and a witness, counts one near the complex structure, from the corners at the
bottom left and the top right to the other two.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.hatMatrix_dual`: the transposed entries.
* `FloerTheory.BorderedUniqueness.Lower.eventually_hatMatrix_eq_one_of_rectangle`: the count.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Signs (IsStraightRectangle revPath swapPoint isNearlySymmetricPathFor_revPath)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram}

/-- **Transposed entries.** -/
theorem hatMatrix_dual
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) :
    hatMatrix D.dual (revPath J) (swapPoint _ _ y) (swapPoint _ _ x) = hatMatrix D J x y :=
  (Finger.hatMatrix_apply (D := D.dual) (revPath J)).trans
    ((Duality.diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
      fun φ => isHatClass_classEquiv_iff φ).trans (Finger.hatMatrix_apply J).symm)

/-- **A rectangle between two lower circles counts one.** -/
theorem eventually_hatMatrix_eq_one_of_rectangle (A : AnalyticData D) {Q : Set D.Surface}
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper) {φ : ℂ → D.Surface} {U : Set ℂ}
    {L : Finset ℝ} {x₀ x₁ : ℝ} {k s : Fin D.d}
    (P : IsStraightRectangle D.upper D.lower φ U L x₀ x₁ k s) {x y : D.Generator}
    {R : Multiset D.Surface}
    (hx : points x.1 = φ x₀ ::ₘ φ (x₁ + Complex.I) ::ₘ R)
    (hy : points y.1 = φ x₁ ::ₘ φ (x₀ + Complex.I) ::ₘ R)
    (hoff : Disjoint (range D.w ∪ Q) (φ '' U)) :
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      hatMatrix D J x y = 1 := by
  obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := FarFloer.Based.exists_rectangleClass_one (D := D.dual) P
    (x := swapPoint _ _ y) (y := swapPoint _ _ x) hy hx
  have hnot : ∀ p ∈ range D.w ∪ Q,
      p ∉ φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1) := fun p hp h =>
    disjoint_left.1 hoff hp (image_mono P.open_subset h)
  have h1 := Finger.eventually_hatMatrix_eq_one (D := D.dual) (dualData A) hwit.symm hψ
    (fun m => indicator_of_notMem (hnot _ (Or.inl ⟨m, rfl⟩)) _)
    (fun q hq => indicator_of_notMem (hnot q (Or.inr hq)) _) hμ
    (FarFloer.Based.hasNoFlatDomainsBelow_rectangle (D := D.dual) P) (Or.inr hpoly)
  have hlim : Tendsto revPath
      (𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (𝓝[{J | (dualData A).IsPath J}]
        complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((Duality.continuous_reversePath 𝓘(ℝ, Fin D.d → ℂ)).tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun J hJ => isNearlySymmetricPathFor_revPath hJ)
  exact (hlim.eventually h1).mono fun J hJ => (hatMatrix_dual J x y).symm.trans hJ

end FloerTheory.BorderedUniqueness.Lower

end
