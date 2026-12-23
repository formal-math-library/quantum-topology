/-
The chain of the moments of all labels.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Decides

/-!
# The chain of all labels

The moments of the natural labels of all data, ordered by their degree first, are a chain of
functions of closed three-manifolds.  On two manifolds with the same boundary to which the labels
can be restricted its first defect that is not zero is negative, and if all defects are zero, then
all moments of the labels of the two manifolds agree.  The labels may be formed from any list of
kinds of pieces, and chains from several lists may be put one after the other.

## Main definitions

* `UniversalPairing.labelChain`: the chain.

## Main results

* `UniversalPairing.leadsNegative_labelChain`: its defects on two manifolds.
* `UniversalPairing.decides_sum`: one chain after another one.
-/

open BordismB

noncomputable section

namespace UniversalPairing

variable {K : Type*} {Q : K → Type} (L : ∀ k, GroupPieces marks Bool (Q k))

/-- The moments of the natural labels that belong to all data from a list of kinds of pieces. -/
def labelChain (p : ℕ ×ₗ LabelData Q) : DiffeoClass 3 → ℝ :=
  let _ := (ofLex p).2.group
  ((ofLex p).2.labelling L 3).moment (ofLex p).1

/-- The moments do not depend on the orientation. -/
theorem labelChain_reverse (p : ℕ ×ₗ LabelData Q) (P : DiffeoClass 3) :
    labelChain L p P.reverse = labelChain L p P :=
  let _ := (ofLex p).2.group
  ((ofLex p).2.labelling L 3).moment_reverse _ P

variable {L} {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}

/-- **The chain of all labels** of two manifolds with the same boundary, if the labels can be
restricted to them, and the agreement of the moments over all states gives that over all marks: the
first defect that is not zero is negative, and if all defects are zero, then all moments of the two
manifolds agree. -/
theorem leadsNegative_labelChain [LinearOrder (LabelData Q)] {M T : LabelData Q → Type*}
    {α : let _ := LabelData.group (Q := Q)
      ∀ (l : LabelData Q) x, Labelling l.G (M l) (T l) (A x)}
    {κ : ∀ l, T l → T l → ℝ}
    (hcut : let _ := LabelData.group (Q := Q)
      ∀ l : LabelData Q, (l.labelling L 3).IsCut (α l) (κ l))
    (hstep : let _ := LabelData.group (Q := Q)
      let _ := LabelData.finite_group (Q := Q)
      ∀ d, (∀ k ≤ d, ∀ l τ μ, labelMoment (α l) false τ μ k = labelMoment (α l) true τ μ k) →
        ∀ l τ μ t, markMoment (α l) false τ μ t d = markMoment (α l) true τ μ t d) :
    let _ := LabelData.group (Q := Q)
    let _ := LabelData.finite_group (Q := Q)
    (LeadsNegative fun p => defect (labelChain L p) (.mk (A false)) (.mk (A true))) ∧
      ((∀ p, defect (labelChain L p) (.mk (A false)) (.mk (A true)) = 0) →
        ∀ d l τ μ, labelMoment (α l) false τ μ d = labelMoment (α l) true τ μ d) := by
  let _ := LabelData.group (Q := Q)
  have := LabelData.finite_group (Q := Q)
  have key := leadsNegative_moment hcut hstep
  exact ⟨key.1, fun h => key.2 fun d l => h (toLex (d, l))⟩

/-- **One chain after another one**: the second chain may use that all defects of the first one are
zero. -/
theorem decides_sum {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S} {ι κ : Type*}
    [LinearOrder ι] [LinearOrder κ] {c : ι → DiffeoClass (m + 1) → ℝ}
    {c' : κ → DiffeoClass (m + 1) → ℝ} (h : LeadsNegative fun i => defect (c i) (.mk A) (.mk B))
    (h' : (∀ i, defect (c i) (.mk A) (.mk B) = 0) → Decides c' A B) :
    Decides (fun i : ι ⊕ₗ κ => Sum.elim c c' (ofLex i)) A B := by
  refine ⟨?_, fun h0 => (h' fun i => h0 (toLex (.inl i))).2 fun i => h0 (toLex (.inr i))⟩
  rintro (i | i) hi
  · exact h i fun j hj => hi (toLex (.inl j)) (Sum.Lex.inl_lt_inl_iff.2 hj)
  · exact (h' fun j => hi (toLex (.inl j)) (Sum.Lex.inl_lt_inr j i)).1 i fun j hj =>
      hi (toLex (.inr j)) (Sum.Lex.inr_lt_inr_iff.2 hj)

end UniversalPairing
