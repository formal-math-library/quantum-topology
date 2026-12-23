/-
The differentials of the matrices of bordisms, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TensorPairing

/-!
# Differentials of matrices over orbifolds

The differentials of the chains at the incoming and outgoing ends act on the matrices of maps
between the tensor products of the chains.  They are differentials, and the two actions commute.

## Main results

* `FurtherProofs.Orbifold.Entries.differentialLeft_differentialRight`: they commute.
* `FurtherProofs.Orbifold.Entries.differentialRight_differentialRight`,
  `FurtherProofs.Orbifold.Entries.differentialLeft_differentialLeft`: their squares are zero.
-/

open Function Finset

noncomputable section

namespace FurtherProofs.Orbifold.Entries

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} (c : Entries N N') {r : ι → ℕ}
  {r' : κ → ℕ}

/-- The differentials at the incoming and at the outgoing ends commute. -/
theorem differentialLeft_differentialRight [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] :
    (c.differentialRight r).differentialLeft r' = (c.differentialLeft r').differentialRight r := by
  funext x y
  simp only [differentialLeft, differentialRight, signedSum, mul_sum]
  have h (k : κ) (f : (N' k).Generator → ι → ℤ) : ∑ s, ∑ i, f s i = ∑ i, ∑ s, f s i := sum_comm
  have h' (i : ι) (k : κ) (f : (N' k).Generator → (N i).Generator → ℤ) :
      ∑ s, ∑ t, f s t = ∑ t, ∑ s, f s t := sum_comm
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [h' i]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
  ring

/-- **The differential at the incoming ends** is a differential. -/
theorem differentialRight_differentialRight [Fintype ι] [DecidableEq ι] (hr : Injective r)
    (h : ∀ N : FloerSlice, N.differential * N.differential = 0)
    (h' : ∀ {N : FloerSlice} {s t : N.Generator}, N.differential s t ≠ 0 →
      N.degree t = N.degree s + 1) :
    (c.differentialRight r).differentialRight r = 0 :=
  funext₂ fun _ _ => TensorPairing.signedSum_signedSum hr (fun _ => h _) (fun _ _ _ => h') _

/-- **The differential at the outgoing ends** is a differential. -/
theorem differentialLeft_differentialLeft [Fintype κ] [DecidableEq κ] (hr' : Injective r')
    (h : ∀ N : FloerSlice, N.differential * N.differential = 0)
    (h' : ∀ {N : FloerSlice} {s t : N.Generator}, N.differential s t ≠ 0 →
      N.degree t = N.degree s + 1) :
    (c.differentialLeft r').differentialLeft r' = 0 :=
  funext₂ fun _ _ => TensorPairing.signedSum_signedSum hr'
    (fun _ => by rw [← Matrix.transpose_mul, h, Matrix.transpose_zero])
    (fun _ _ _ hst => by rw [h' hst, add_assoc, CharTwo.add_self_eq_zero, add_zero]) _

end FurtherProofs.Orbifold.Entries
