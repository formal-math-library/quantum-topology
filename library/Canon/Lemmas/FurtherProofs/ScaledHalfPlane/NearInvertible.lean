/-
Bordered operators near invertible ones.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Necks
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Operators near invertible ones

A bordered operator that is near an invertible one everywhere is invertible, with a bound for its
inverse.  This is the case of the patching of operators in which nothing is put in.

## Main results

* `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_isNear`: operators near invertible ones.
-/

open MeasureTheory Set
open KnotContact (upperHalf)

namespace ScaledHalfPlane.BorderedOperator

/-- **Operators near invertible ones** are invertible, with a bound. -/
theorem exists_isInvertible_of_isNear {U Q : Type*} [Fintype U] [Fintype Q] (d N : ℕ)
    (C κ M : ℝ) : ∃ η M' : ℝ, 0 < η ∧ ∀ P R : BorderedOperator d U Q, P.IsAdmissible N C →
      R.IsAdmissible N C → P.IsInvertible M → P.IsNear R univ κ η →
        (∀ j, eLpNorm (fun z => scale R.marks z • (R.vector j z - P.vector j z)) 4
          (area R.marks R.weight) ≤ ENNReal.ofReal η) → R.form = P.form → R.IsInvertible M' := by
  obtain ⟨Λ, η, M', hη, h⟩ := exists_isInvertible_of_necks (ι := Empty) (U₀ := U) (Q₀ := Q)
    (U := fun _ => Empty) (Q := fun _ => Empty) d N C κ M
  refine ⟨η, M', hη, fun P R hP hR hPM hPR hv hf => ?_⟩
  let σ : U ⊕ (Σ _ : Empty, Empty) ≃ U := Equiv.sumEmpty _ _
  let τ : Q ⊕ (Σ _ : Empty, Empty) ≃ Q := Equiv.sumEmpty _ _
  have h1 := h P (fun i => i.elim) (R.reindex σ τ) (fun i => i.elim) (fun i => i.elim) hP
    (fun i => i.elim) (hR.reindex σ τ) hPM (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (hPR.mono (subset_univ _) le_rfl) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) ?_ ?_
  · have h2 := h1.reindex σ.symm τ.symm
    simpa only [reindex, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h2
  · rintro (j | ⟨i, -⟩)
    · exact hv j
    · exact i.elim
  · ext1 i
    rcases i with i | ⟨i, -⟩
    · exact congrFun hf i
    · exact i.elim

end ScaledHalfPlane.BorderedOperator
