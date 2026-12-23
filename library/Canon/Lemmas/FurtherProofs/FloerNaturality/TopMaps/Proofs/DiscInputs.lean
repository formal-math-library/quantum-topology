/-
The discs of a regular path on the generators of a setting.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts

/-!
# Inputs for the discs of a setting

The discs of a regular path between two families of circles, on a set of generators that is closed
under classes and has antichains of positive classes, have the properties from which the relations
of their counts follow.

## Main results

* `FurtherProofs.FloerNaturality.IsDiscSetting.inputs`
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour}
  {a b : Fin N} {hab : a ≠ b} {S : Set (D.Generator a b)} {P : D.PathOn} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The discs of a regular path on a set of generators. -/
theorem IsDiscSetting.inputs (h : IsDiscSetting (D.pair a b hab) f S) (hk : D.k = 1)
    (hP : Δ.IsRegularPath 3 a b hab P) :
    DiscLevels.Inputs (D.curve a) (D.curve b) (D.w m) P S := by
  obtain ⟨l, w, hw⟩ := (Δ.pairData a b hab).exists_range_eq_marked
  exact (Δ.pairData a b hab).levelInputs (by norm_num) ENNReal.ofNat_ne_top hP.path
    hP.isMinusRegular hk m hw h.antichain (fun x y hx hc => (h.closed x y hc).1 hx) fun x _ =>
      MinusParity.parity_eq_zero MinusParity.systemInputs (D.pair a b hab) hk
        (Δ.pairData a b hab) hP.path hP.isMinusRegular x

end FurtherProofs.FloerNaturality
