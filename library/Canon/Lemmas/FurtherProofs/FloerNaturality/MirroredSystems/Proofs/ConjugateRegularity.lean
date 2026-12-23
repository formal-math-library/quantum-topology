/-
Regularity in low index goes to the conjugate paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Joining
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli.Basic
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateMembers

/-!
# Regularity in low index on a conjugate diagram

The discs of the conjugate paths are the conjugates of the discs, with the same index, and they are
regular when the discs are.  So paths and families of paths that are regular in low index on a set
of generators go to such paths and families on the conjugate diagram.

## Main results

* `FurtherProofs.FloerNaturality.isLowRegular_conjStructures`: for a path.
* `FurtherProofs.FloerNaturality.IsLowRegularJoining.conj`: for a family that joins two paths.
-/

open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Continuation (IsPathJoining)
open Set Function Metric
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {J J' : D.target.Path D.d} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {S : Set D.Generator}

/-- **Regularity in low index** goes to the conjugate path. -/
theorem isLowRegular_conjStructures (hJ : A.IsPath J) (h : IsLowRegular p S J) :
    IsLowRegular (D := conjDiagram D) p (conjPoint D.lower D.upper '' S) (conjStructures J :) := by
  have H := isConjugateCurves_conjDiagram D
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ' μ hμ hμ1 u' hu' ⟨z, z', hz⟩
  obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 y.1).surjective φ'
  obtain ⟨u, rfl⟩ := (diskEquiv (symHomeomorph (toConj D.Surface) D.d)).surjective u'
  have hu := (diskEquiv_mem_moduliSpace_iff
    (intertwinesConjugateFamily_conjFamily H.anti (fun s _ => J s) 0) hJ.1
    (isAlmostComplexPath_conjPath H.anti hJ.1) H.image_upper H.image_lower φ u).1 hu'
  exact isRegularDisc_conjPath H.anti (mem_torus_lower_iff D) (mem_torus_upper_iff D)
    (h x hx y hy φ μ ((hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ) hμ1 u hu
      ⟨reflect z, reflect z', fun e => hz (congrArg (symHomeomorph _ _) e)⟩)

variable {K : ℝ → D.target.Path D.d} {T : ℝ}

/-- The conjugates of paths that join two paths join the conjugates. -/
theorem isPathJoining_conjStructures (h : IsPathJoining K J J' T) :
    IsPathJoining (fun t => conjStructures (K t)) (conjStructures J) (conjStructures J') T where
  isPath t := isAlmostComplexPath_conjPath isAntiBiholomorphic_toConj (h.isPath t)
  eq_bot t ht := congrArg _ (h.eq_bot t ht)
  eq_top t ht := congrArg _ (h.eq_top t ht)
  contDiffOn x₀ := by
    have hK := (isAlmostComplexFamily_conjFamily isAntiBiholomorphic_toConj
      h.isAlmostComplexFamily).2
    exact (contDiffOn_coefficients_family (J := fun a : ℝ × ℝ => conjFamily
      isAntiBiholomorphic_toConj (fun s t => K t s) a.1 a.2) hK x₀).comp
      (f := fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => ((a.2.1, a.1), a.2.2)) (by fun_prop)
      fun a ha => ⟨⟨ha.2.1, mem_univ _⟩, ha.2.2⟩

/-- **A family that joins two paths and is regular in low index** goes to such a family on the
conjugate diagram. -/
theorem IsLowRegularJoining.conj (h : IsLowRegularJoining A p S K J J' T) :
    IsLowRegularJoining (conjData A) p (conjPoint D.lower D.upper '' S)
      (fun t => (conjStructures (K t) :)) (conjStructures J :) (conjStructures J' :) T where
  joins := isPathJoining_conjStructures h.joins
  isPath t := (isPath_conjStructures_iff A).2 (h.isPath t)
  bot := isLowRegular_conjStructures h.isPath_bot h.bot
  top := isLowRegular_conjStructures h.isPath_top h.top
  members := by
    have H := isConjugateCurves_conjDiagram D
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ' μ hμ hμ1 u' hu' ⟨z, z', hz⟩
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 y.1).surjective φ'
    have hK := h.joins.isAlmostComplexFamily
    obtain ⟨u, hu, rfl⟩ := (image_continuationModuli
      (intertwinesConjugateFamily_conjFamily H.anti fun s t => K t s) hK
      (isAlmostComplexFamily_conjFamily H.anti hK) H.image_upper H.image_lower φ).ge hu'
    exact isRegularMember_conjPath H.anti (mem_torus_lower_iff D) (mem_torus_upper_iff D)
      (h.members x hx y hy φ μ ((hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ) hμ1 u hu
        ⟨reflect z, reflect z', fun e => hz (congrArg (symHomeomorph _ _) e)⟩)

end FurtherProofs.FloerNaturality
