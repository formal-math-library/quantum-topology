/-
The degeneration parity does not depend on the path or on the data.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.FamilyPoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.GenericGoodPaths

/-!
# The degeneration parity and the path

Two regular paths of one choice of data on a diagram with one basepoint are joined by a generic
family.  Its solutions of index zero are points over the classes, finitely many of each exponent
at the marked points; the broken pairs over a class of index one bound a compact one-manifold,
and the only point of exponent zero from a generator to itself is the constant.  So the two paths
have one parity.  Two choices of data have a common regular path, so the parity does not depend
on the data either.

## Main results

* `FloerAnalysis.Degeneration.parity_eq_of_isPath`: two paths of one choice of data.
* `FloerAnalysis.Degeneration.parity_eq_of_two_data`: two choices of data.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Degeneration

open _root_.FloerAnalysis _root_.FloerAnalysis.Degeneration
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Continuation (IsPathJoining discs)

variable {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The parity does not depend on the path**, among the regular paths of one choice of data on
a diagram with one basepoint. -/
theorem parity_eq_of_isPath (hk : D.k = 1) (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁) (x : D.Generator) :
    parity D.lower D.upper J₀ x = parity D.lower D.upper J₁ x := by
  have := D.finite_generator
  obtain ⟨F, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  have hS₀ := A.squareInputs hp hp' hJ₀ hr₀ hk hw
  exact parity_eq_of_points D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hS₀
    (A.squareInputs hp hp' hJ₁ hr₁ hk hw)
    (finite_familyPoints hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hw)
    (fun _ _ _ hne i _ hn => nonneg_familyPoints A hK hne (hS₀.off i) hn)
    (natCard_familyEnds_eq_zero hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg) (x := x) (y := x) 0
    (by rw [natCard_familyPoints_zero hk A hp hp' hJ₀ hr₀ hjoin hK hw x]; exact one_ne_zero)

/-- **The parity does not depend on the data.** -/
theorem parity_eq_of_two_data [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) (A A' : AnalyticData D)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J)
    (hJ' : A'.IsPath J') (hr' : D.IsMinusRegular 3 J') (x : D.Generator) :
    parity D.lower D.upper J x = parity D.lower D.upper J' x := by
  have hm : (0 : ℕ) < D.k := by omega
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine A.rel_of_two_data A'
    (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => parity D.lower D.upper K x = parity D.lower D.upper K' x)
    (fun _ _ _ h h' => h.trans h')
    (fun K K' hK hK' h h' => parity_eq_of_isPath hk A hp ENNReal.ofNat_ne_top hK h hK' h' x)
    (fun K K' hK hK' h h' => parity_eq_of_isPath hk A' hp ENNReal.ofNat_ne_top hK h hK' h' x)
    (fun B _ => ?_) hJ hr hJ' hr'
  obtain ⟨G, hG, hGd, hGP⟩ := DoublyPointed.holdsForGenericPath_isGood
    ⟨D, ⟨0, hm⟩, hk, D.w ⟨0, hm⟩⟩ B
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Degeneration
