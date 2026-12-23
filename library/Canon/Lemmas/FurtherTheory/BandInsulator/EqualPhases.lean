/-
When two pairs of Hamiltonians have one topological phase.
-/
import Canon.Lemmas.BandInsulator.PairSum
import Canon.Lemmas.FurtherTheory.BandInsulator.Flattening
import Canon.Lemmas.KTheory.DifferenceClass

/-!
# Equality of topological phases

Every topological phase is that of one pair of Hamiltonians, and two pairs have one phase exactly if
their Bloch transforms become isomorphic after bundles with two homotopic gradations are added.

## Main results

* `AltlandZirnbauer.TopologicalPhases.exists_mk_eq`: every phase is that of a pair.
* `AltlandZirnbauer.TopologicalPhases.mk_eq_mk_iff`: when two pairs have one phase.
-/

open KTheory

namespace AltlandZirnbauer.TopologicalPhases

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- **Every topological phase is the phase of one pair.** -/
theorem exists_mk_eq (k : TopologicalPhases σ) : ∃ P, mk P = k := by
  induction k using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on with
    | zero => exact ⟨_, InsulatorPair.mk_zero⟩
    | of P => exact ⟨P, rfl⟩
    | neg P _ => exact ⟨⟨P.system, P.isFree, P.second, P.first⟩, eq_neg_of_add_eq_zero_right
        (FurtherTheory.BandInsulator.phases_mk_add_mk_swap P)⟩
    | add a b ha hb =>
      obtain ⟨P, hP⟩ := ha
      obtain ⟨Q, hQ⟩ := hb
      obtain ⟨R, hR⟩ := P.exists_isDirectSum Q
      exact ⟨R, (mk_of_isDirectSum hR).trans (congrArg₂ _ hP hQ)⟩

/-- **Two pairs have one phase** if and only if bundles with two homotopic gradations can be added
to their Bloch transforms so that the sums are isomorphic. -/
theorem mk_eq_mk_iff {P Q : InsulatorPair σ} {T U : GradationTriple σ.twist}
    (hP : P.IsBlochTransform T) (hQ : Q.IsBlochTransform U) : mk P = mk Q ↔
      ∃ R S V : GradationTriple σ.twist,
        S.Homotopic ∧ V.Homotopic ∧ R.IsDirectSum T S ∧ R.IsDirectSum U V := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_karoubiK (σ := σ)
  rw [← Φ.injective.eq_iff, hΦ P T hP, hΦ Q U hQ, KaroubiK.mk_eq_mk_iff]
  constructor
  · rintro ⟨S, V, hS, hV, h⟩
    exact ⟨T.sum S, S, V, hS, hV, GradationTriple.isDirectSum_iff_iso.2 (.refl _),
      GradationTriple.isDirectSum_iff_iso.2 h⟩
  · rintro ⟨R, S, V, hS, hV, h, h'⟩
    exact ⟨S, V, hS, hV, (GradationTriple.isDirectSum_iff_iso.1 h).symm.trans
      (GradationTriple.isDirectSum_iff_iso.1 h')⟩

end AltlandZirnbauer.TopologicalPhases
