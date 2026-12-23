/-
The differential of instanton homology over an orbifold changes the degree.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds

/-!
# The differential changes the degree

## Main results

* `FurtherProofs.Orbifold.FloerSlice.degree_of_differential_ne_zero`: the differential changes the
  degree.
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The differential** changes the degree. -/
theorem FloerSlice.degree_of_differential_ne_zero {N : FloerSlice} {s t : N.Generator}
    (h : N.differential s t ≠ 0) : N.degree t = N.degree s + 1 := by
  obtain ⟨S, -, hS⟩ := N.exists_isSmoothTerm_isClock t
  obtain ⟨ρ, hρ⟩ := (N.isCount.outgoing hS.isIndicator).exists
  have hst : s ≠ t := fun hst => h (hst ▸ N.differential_self s)
  obtain ⟨-, h1⟩ := hρ ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t
  rw [indicator_of_mem (s := {t}ᶜ) hst, indicator_of_notMem (s := {t}ᶜ) (not_not.2 rfl),
    Pi.one_apply, sub_zero, one_mul] at h1
  have h2 := N.hasParity_cylinder.eq_of_number_ne_zero (fun _ hz => hz) (h1.trans_ne h)
  change N.degree s + N.degree t = _ at h2
  rw [finrank_zero_of_subsingleton, finrank_self, zero_add, Nat.cast_one] at h2
  linear_combination h2 - CharTwo.add_self_eq_zero (N.degree s)

end FurtherProofs.Orbifold
