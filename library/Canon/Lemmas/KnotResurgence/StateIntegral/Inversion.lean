/-
The state integral of a triangulation at `b` and `b⁻¹`.
-/
import Canon.KnotResurgence.StateIntegral
import Canon.Lemmas.FurtherTheorems.StateIntegral.Symmetry

/-!
# The state integral of a triangulation at `b` and `b⁻¹`

The state integral of a Neumann–Zagier datum at `b⁻¹` is that at `b` with the integer parameters
exchanged, up to signs.  Therefore the two half-planes of the numbers `b²` carry the same
information on it.

## Main results

* `NeumannZagierDatum.HasStateIntegral.inv`
* `NeumannZagierDatum.HasReducedValue.inv`
-/

open Complex

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b s : ℂ} {l m : ι → ℤ}

/-- **The state integral at `b⁻¹`** with the parameters `-m` and `-l` is that at `b` with the
parameters `l` and `m`. -/
theorem HasStateIntegral.inv (h : D.HasStateIntegral b l m s) :
    D.HasStateIntegral b⁻¹ (-m) (-l) s := by
  obtain ⟨hB, F, hF, hs, h⟩ := h
  refine ⟨hB, F, hF, hs, h.mono fun t ht => ?_⟩
  convert Supplements.StateIntegral.hasStateIntegral_inv ht using 1 <;> funext j <;>
    simp only [Pi.neg_apply, Int.cast_neg] <;> ring

/-- The same holds for the values without the factor that the poles contribute. -/
theorem HasReducedValue.inv (h : D.HasReducedValue b l m s) :
    D.HasReducedValue b⁻¹ (-m) (-l) s := by
  have h1 := HasStateIntegral.inv h
  have e : π * I * (b⁻¹ + b⁻¹⁻¹) * ∑ j, (((-m) j : ℤ) * b⁻¹ - ((-l) j : ℤ) / b⁻¹) =
      π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b) := by
    rw [inv_inv, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg, div_inv_eq_mul]
    ring
  rwa [HasReducedValue, e]

end NeumannZagierDatum
