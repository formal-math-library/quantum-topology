import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.Sink.FrameTransfer
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Locus

/-!
# The sequences that belong to the strata at a vertex

The flags of type `ν` of a representation induce flags of its greatest quotient that lives at the
vertex `i`, and of the kernel. We define the sequences to which these pairs of flags belong.

## Main definitions

* `sinkSequence`: these sequences.

## Main results

* `theta_pow_dvd_dividedMonomial_sinkSequence`: the products of their divided powers lie in
  `θ_i^n f`.
-/

universe u

open CategoryTheory QuantumGroup LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type u} {m : ℕ} {i : I} {a : Fin m → ℕ} {ν : Fin m → I × ℕ}

/-- The sequence `(i, a_1), ..., (i, a_m), (i_1, n_1 - a_1), ..., (i_m, n_m - a_m)`. -/
def sinkSequence (i : I) (a : Fin m → ℕ) (ν : Fin m → I × ℕ) : Fin (m + m) → I × ℕ :=
  Fin.append (fun r ↦ (i, a r)) fun r ↦ ((ν r).1, (ν r).2 - a r)

/-- The type of flags that belongs to the sequence `sinkSequence i a ν`. -/
theorem flagType_sinkSequence (h : ∀ r, a r ≤ flagType ν r i) :
    flagType (sinkSequence i a ν) = sinkType i a (flagType ν) := by
  classical
  rw [sinkSequence, flagType_append, sinkType]
  refine congrArg₂ _ (funext fun r ↦ rfl) (funext fun r ↦ ?_)
  · ext j
    have := h r
    by_cases hi : i = (ν r).1
    · subst hi
      by_cases hj : j = (ν r).1 <;> simp [flagType, hj]
    · have h0 : a r = 0 := by simpa [flagType, Pi.single_apply, hi] using this
      simp [flagType, Pi.single_apply, h0]

/-- The types that belong to the strata at `i` have the same sum. -/
theorem sum_sinkType {w : Fin m → I → ℕ} (h : ∀ r, a r ≤ w r i) :
    ∑ r, sinkType i a w r = ∑ r, w r := by
  classical
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sinkType, Fin.append_left, Fin.append_right]
  ext j
  by_cases hj : j = i
  · subst hj
    simp [h r]
  · simp [hj]

/-- The product of the divided powers of `sinkSequence i a ν` lies in `θ_i^n f` for the sum `n` of
the numbers `a_r`. -/
theorem theta_pow_dvd_dividedMonomial_sinkSequence (C : CartanDatum I) :
    theta C i ^ ∑ r, a r ∣ dividedMonomial C (sinkSequence i a ν) := by
  rw [sinkSequence, dividedMonomial_append]
  refine Dvd.dvd.mul_right ?_ _
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih (a := fun r ↦ a r.succ) (ν := fun r ↦ ν r.succ)
    have h : dividedMonomial C (fun r ↦ (i, a r)) =
        FurtherTheorems.CanonicalBasis.dividedPower C (i, a 0) * dividedMonomial C fun r ↦
          (i, a r.succ) := by
      simp [dividedMonomial, List.ofFn_succ]
    have h' : (FurtherTheorems.CanonicalBasis.dividedPower C (i, a 0) : LusztigAlgebraB C) =
      Ring.inverse (qFactorial _ (a 0)) • theta C i ^ a 0 := rfl
    rw [h, hx, h', Fin.sum_univ_succ, pow_add, smul_mul_assoc]
    exact dvd_smul_of_dvd _ (mul_dvd_mul_left _ (Dvd.intro _ rfl))

end ComparisonTheorems.GeometricCanonicalBasis
