/-
Any two good paths for one choice of data give minus complexes equivalent up to shifts.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Complex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Continuation

/-!
# The minus complex does not depend on the path

Two paths of one choice of data on a valid diagram are the ends of a generic joining family.  When
both have finitely many discs of index one, regular discs up to that index and differentials of
square zero, continuation along it is an equivalence up to shifts.  This holds for any two good
paths once the degeneration parities vanish.

## Main results

* `FloerAnalysis.MinusContinuation.areRelativelyEquivalent_of_hasRegularLowDiscs`: two such paths.
* `FloerAnalysis.DoublyPointed.IsGood.areRelativelyEquivalent`: two good paths.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {P : DoublyPointed} {A : AnalyticData P.D} {J₀ J₁ : P.Path}

namespace MinusContinuation

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Continuation between two paths of one choice of data.**  On a valid diagram two paths with
finitely many discs of index one, regular discs up to that index and differentials of square zero
have minus complexes equivalent up to shifts. -/
theorem areRelativelyEquivalent_of_hasRegularLowDiscs (hp : 2 < p) (hp' : p ≠ ⊤)
    (hP : DoublyPointed.IsValid P)
    (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁)
    (hr₀ : HasRegularLowDiscs p J₀) (hr₁ : HasRegularLowDiscs p J₁)
    (hsq₀ : P.differential J₀ ∘ₗ P.differential J₀ = 0)
    (hsq₁ : P.differential J₁ ∘ₗ P.differential J₁ = 0) :
    P.AreRelativelyEquivalent J₀ P J₁ := by
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' h₀ h₁
  exact areRelativelyEquivalent_of_members hp hp' hP hr₀ hr₁ hsq₀ hsq₁ hjoin hK hreg

end MinusContinuation

/-- **Two good paths for one choice of data** give minus complexes equivalent up to shifts, when
the degeneration parities vanish. -/
theorem DoublyPointed.IsGood.areRelativelyEquivalent (h₀ : P.IsGood A J₀) (h₁ : P.IsGood A J₁)
    (hP : DoublyPointed.IsValid P)
    (hparity : ∀ J, P.IsGood A J → ∀ x : P.D.Generator,
      Degeneration.parity P.D.lower P.D.upper J x = 0) :
    P.AreRelativelyEquivalent J₀ P J₁ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨M, L, hM⟩ : ∃ M L, P.IsRelativeGrading M L :=
    MinusLaws.exists_potentials P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses
      P.w_mem_offCurves hP.mem_offCurves
      (PointedDiagram.nonempty_whitneyClass_of_isSpanned hP.isSpanned)
      fun x y φ φ' μ μ' n n' m m' hμ hμ' hn hn' hm hm' => by
        have : Subsingleton (Fin P.D.k) := by rw [P.k_eq_one]; infer_instance
        exact P.D.rigid_of_periodic_null
          (fun f hf => hP.1.2 f hf (by simpa using hP.1.1 f hf)) P.m
          hP.mem_offCurves hμ hμ' hn hn' hm hm'
  exact MinusContinuation.areRelativelyEquivalent_of_hasRegularLowDiscs hp ENNReal.ofNat_ne_top hP
    h₀.1 h₁.1
    (MinusContinuation.hasRegularLowDiscs_of_isMinusRegular hp ENNReal.ofNat_ne_top hP hM h₀.1 h₀.2)
    (MinusContinuation.hasRegularLowDiscs_of_isMinusRegular hp ENNReal.ofNat_ne_top hP hM h₁.1 h₁.2)
    (h₀.differential_comp_self hP (hparity _ h₀)) (h₁.differential_comp_self hP (hparity _ h₁))

end FurtherProofs.RationalSurgery.FloerAnalysis

end
