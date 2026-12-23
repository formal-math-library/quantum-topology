/-
Chains of labels from two lists of kinds, one after the other.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Decides

/-!
# Several chains

A well-ordered chain of functions is continued by the labels from one list of kinds of pieces, and
these by the labels from a second list.  Each chain may use that all defects of the chains before it
are zero.

## Main results

* `UniversalPairing.decides_of_equiv`: every chain decides equivalent manifolds.
* `UniversalPairing.exists_decides_of_chains`: the long chain.
-/

open BordismB

universe u v

noncomputable section

namespace UniversalPairing

/-- Every chain decides two equivalent manifolds. -/
theorem decides_of_equiv {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S} {ι : Type*}
    [LinearOrder ι] {c : ι → DiffeoClass (m + 1) → ℝ} (h : A.Equiv B) : Decides c A B := by
  have h' : SigmaManifold.Class.mk A = .mk B := Quotient.sound h
  refine ⟨fun i _ => ?_, fun _ => h⟩
  simp only [h', defect]
  linarith

/-- **Three chains, one after the other**: a given chain and the labels from two lists of kinds. -/
theorem exists_decides_of_chains {κ : Type u} [LinearOrder κ] [WellFoundedLT κ]
    {c : κ → DiffeoClass 3 → ℝ} (hc : ∀ i P, c i P.reverse = c i P) {K K' : Type v} {Q : K → Type}
    (L : ∀ k, GroupPieces marks Bool (Q k)) {Q' : K' → Type}
    (L' : ∀ k, GroupPieces marks Bool (Q' k)) :
    ∃ (ι : Type (max 1 u v)) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (c' : ι → DiffeoClass 3 → ℝ),
      (∀ i P, c' i P.reverse = c' i P) ∧ ∀ {S : ClosedOrientedManifold 2} {A B : SigmaManifold S},
        (∀ [LinearOrder (LabelData Q)] [LinearOrder (LabelData Q')],
          (LeadsNegative fun i => defect (c i) (.mk A) (.mk B)) ∧
            ((∀ i, defect (c i) (.mk A) (.mk B) = 0) →
              (LeadsNegative fun p => defect (labelChain L p) (.mk A) (.mk B)) ∧
                ((∀ p, defect (labelChain L p) (.mk A) (.mk B) = 0) →
                  Decides (labelChain L') A B))) → Decides c' A B := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT (LabelData Q)
  obtain ⟨_, _⟩ := exists_wellFoundedLT (LabelData Q')
  refine ⟨κ ⊕ₗ (ℕ ×ₗ LabelData Q) ⊕ₗ (ℕ ×ₗ LabelData Q'), inferInstance,
    ⟨Sum.lex_wf wellFounded_lt (Sum.lex_wf wellFounded_lt wellFounded_lt)⟩,
    fun i => Sum.elim c (fun i => Sum.elim (labelChain L) (labelChain L') (ofLex i)) (ofLex i),
    ?_, fun h => decides_sum h.1 fun h0 => decides_sum (h.2 h0).1 (h.2 h0).2⟩
  rintro (i | i | i) P
  · exact hc i P
  · exact labelChain_reverse L i P
  · exact labelChain_reverse L' i P

end UniversalPairing
