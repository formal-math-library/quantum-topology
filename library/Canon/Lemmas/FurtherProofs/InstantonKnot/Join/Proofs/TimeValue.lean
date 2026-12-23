/-
The values of a join which is cut at time zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Cuts

/-!
# Values of the join, cut at time zero

The join of the cylinder over slices leads from these slices to themselves.  It is cut at time zero,
so its values are sums of products of those of the two halves.

## Main results

* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.exists_isPast`: the part with negative times.
* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.exists_value_eq`: the values of the join.
-/

open Set Module

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}
  {J : C.Join}

/-- The incoming ends of the join. -/
private theorem TimeCut.left_early (r : TimeCut J) :
    (fun i p => J.left (C.early i p)) = fun i p => r.incoming (.inl i) p :=
  funext fun i => funext fun p => (r.incoming_apply i p).symm

/-- The part with negative times is a bordism from the old slices to the new ones. -/
theorem TimeCut.exists_isPast [Finite ι] [Finite ι'] (r : TimeCut J) : ∃ W, r.IsPast W := by
  obtain ⟨-, W, -, _, _, _, _, -, a, -, -, S, -, -, -, hW, -⟩ := r.isLineCut.exists_isComposite
  refine ⟨W.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty ι').symm, a, S, ?_⟩
  rw [r.left_early]
  exact hW.reindex _ _

/-- **The values of the join** are sums of products of those of the part `W` with negative times and
of the part `W'` with positive times. -/
theorem TimeCut.exists_value_eq (F : Values) [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (r : TimeCut J) {W : Bordism N N'} (hW : r.IsPast W) :
    ∃ (X : Bordism N N) (a : _) (S : _) (W' : Bordism N' N)
      (σ : (ι → ZMod 2) → (ι → ZMod 2) → (ι' → ZMod 2) → ℂ),
      X.IsLined J.frame J.line univ (fun i p => J.left (C.early i p))
        (fun i p => J.left (C.late i p)) a S ∧ (∀ p q d, σ p q d ≠ 0) ∧
      ∀ {β : ι' → Type} [∀ k, Fintype (β k)] (b : ∀ k, Basis (β k) ℂ (N' k).homology)
        (d : ∀ k, β k → ZMod 2), (∀ k i, b k i ∈ (N' k).part (d k i)) →
        (∀ k i, ∀ v ∈ (N' k).part (d k i + 1), (b k).coord i v = 0) →
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          F.value X x ξ = ∑ i : ∀ k, β k, σ p q (fun k => d k (i k)) *
            F.value W x (fun k => (b k).coord (i k)) * F.value W' (fun k => b k (i k)) ξ := by
  obtain ⟨X₀, -, -, _, _, _, _, a, _, _, S, _, _, -, hX₀, -, -⟩ := r.isLineCut.exists_isComposite
  obtain ⟨-, ⟨W', _, _, hW'⟩, h⟩ := r.isLineCut.exists_value_comp F
  obtain ⟨_, _, hW⟩ := hW
  have hX := hX₀.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty ι).symm
  have h2 : (fun i p => J.left (C.late i p)) = fun i p => r.outgoing (.inr i) p :=
    funext fun i => funext fun p => (r.outgoing_apply i p).symm
  rw [r.left_early] at hW
  obtain ⟨σ, hσ, hσ'⟩ := h hX hW hW'
  refine ⟨_, a, S, W', σ, ?_, hσ, hσ'⟩
  rw [r.left_early, h2]
  exact hX

end FurtherProofs.InstantonKnot.SliceCrossing
