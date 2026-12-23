/-
The Chern classes of the dual of a line bundle over the moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.ChernClass.EulerClass
import Canon.Lemmas.GromovWitten.CurveBundle.EulerLaws
import Canon.Lemmas.GromovWitten.CurveBundle.Scalars

/-!
# The dual of a line bundle

## Main results

* `GromovWitten.CurveBundle.isChernClasses_dual_iff`: the Chern classes of the dual of a curve
  bundle of rank one.
-/

open Polynomial StableNodalCurve

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} (T : CurveBundle g n fun _ : Unit => 1) (hg : 2 < 2 * g + n)

/-- **The first Chern class of the dual of a line bundle** is minus the Euler class of the line
bundle. -/
theorem isChernClasses_dual_iff {c : ℕ → ComplexCohomology (Moduli g n)} :
    IsChernClasses (V := T.dual.Total) ⟨_, T.dual.continuous_proj⟩ 1 c ↔
      c 0 = 1 ∧ c 1 = -(T.eulerPolynomial (fun _ => one_pos) hg).coeff 0 ∧ ∀ j, 1 < j → c j = 0 := by
  let P := T.dual.eulerPolynomial (fun _ => one_pos) hg
  have hd : P.natDegree ≤ 1 := T.dual.natDegree_eulerPolynomial_le (fun _ => one_pos) hg
  have h0 : P.coeff 0 = -(T.eulerPolynomial (fun _ => one_pos) hg).coeff 0 := by
    simp [P, coeff_eulerPolynomial_dual]
  have key (c) : IsChernClasses (V := T.dual.Total) ⟨_, T.dual.continuous_proj⟩ 1 c ↔
      c 0 = P.coeff 1 ∧ c 1 = P.coeff 0 ∧ ∀ j, 1 < j → c j = 0 := by
    have h := T.dual.isChernClasses_iff (fun _ => rfl) (fun _ => one_pos) hg (.refl _)
      (fun _ _ => rfl) (p := ⟨_, T.dual.continuous_proj⟩) (fun _ => rfl) (c := c)
    rw [Fintype.card_unit] at h
    rw [h, Polynomial.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, fun k => ?_⟩⟩
    · simpa [Finset.sum_range_succ] using (h2 1).symm
    · simpa [Finset.sum_range_succ] using (h2 0).symm
    · rcases k with _ | _ | k
      · simpa [Finset.sum_range_succ] using h2.symm
      · simpa [Finset.sum_range_succ] using h1.symm
      · refine (coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))).trans ?_
        simp [Finset.sum_range_succ]
  have h1 : P.coeff 1 = 1 := ((key fun j => if j ≤ 1 then P.coeff (1 - j) else 0).2
    ⟨rfl, rfl, fun j hj => if_neg (by omega)⟩).2.1
  rw [key, h0, h1]

end GromovWitten.CurveBundle
