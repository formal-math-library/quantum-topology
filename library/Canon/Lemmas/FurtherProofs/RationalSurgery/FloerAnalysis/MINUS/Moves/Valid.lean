/-
The relation that the moves give between the minus complexes of valid diagrams.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Dual
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.ValidDiagram

/-!
# Valid diagrams under moves

Validity is kept by isotopies and by interchanging the two families.  A move is followed by
saying that the minus complexes of all good paths for all data are equivalent up to shifts.

## Main definitions

* `FloerAnalysis.DoublyPointed.AreEquivalentForGoodPaths`: equivalence for all good paths.

## Main results

* `FloerAnalysis.DoublyPointed.isValid_dual_iff`: validity ignores the order of the families.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {P Q R : DoublyPointed}

/-- A valid diagram is admissible. -/
theorem IsValid.isAdmissible (h : P.IsValid) : P.D.IsAdmissible :=
  h.isRigid.isAdmissible

/-- Isotopic diagrams are valid together. -/
theorem isValid_iff_of_isIsotopic (h : P.D.IsIsotopic {P.z} Q.D {Q.z}) :
    P.IsValid ↔ Q.IsValid :=
  ⟨fun hP => hP.of_isMove (Or.inr (Or.inl h)),
    fun hQ => hQ.of_isMove (Or.inr (Or.inl (MOV.isIsotopic_symm h)))⟩

/-- Validity does not depend on the order of the families. -/
theorem isValid_dual_iff : P.dual.IsValid ↔ P.IsValid := by
  refine ⟨fun h => ⟨⟨(Duality.vanishesOnPeriodic_dual_iff P.D _).1 h.isRigid.vanishes,
    fun f hf h0 y hy => h.isRigid.eq_zero f (isPeriodicDomain_swap hf) h0 y
      (by rwa [union_comm] at hy)⟩, ?_⟩, fun h => ⟨⟨(Duality.vanishesOnPeriodic_dual_iff P.D _).2
    h.isRigid.vanishes, fun f hf h0 y hy => h.isRigid.eq_zero f (isPeriodicDomain_swap hf) h0
      y (by rwa [union_comm] at hy)⟩, ?_⟩⟩
  · show IsSpannedBy _
    rw [union_comm]
    exact h.isSpanned
  · show IsSpannedBy _
    rw [union_comm]
    exact h.isSpanned

variable (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)

/-- The minus complexes of all good paths for all data of two diagrams are equivalent up to
shifts. -/
def AreEquivalentForGoodPaths (P Q : DoublyPointed) : Prop :=
  ∀ (A : AnalyticData P.D) (A' : AnalyticData Q.D) (J : P.Path) (J' : Q.Path),
    Good P A J → Good Q A' J' → P.AreRelativelyEquivalent J Q J'

variable {Good}

/-- The relation is symmetric. -/
theorem AreEquivalentForGoodPaths.symm (h : P.AreEquivalentForGoodPaths Good Q) :
    Q.AreEquivalentForGoodPaths Good P :=
  fun A A' J J' hJ hJ' => (h A' A J' J hJ' hJ).symm

/-- The relation is transitive through a diagram with a good path and relative gradings. -/
theorem AreEquivalentForGoodPaths.trans (h : P.AreEquivalentForGoodPaths Good Q)
    (h' : Q.AreEquivalentForGoodPaths Good R) (hg : ∃ A J, Good Q A J)
    (hgr : ∃ M L, Q.IsRelativeGrading M L) : P.AreEquivalentForGoodPaths Good R := by
  obtain ⟨B, I, hI⟩ := hg
  exact fun A A' J J' hJ hJ' => (h A B J I hJ hI).trans (h' B A' I J' hI hJ') hgr

end FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

end
