/-
Orbits of lines under a group of lines.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.Lemmas.RelativeModular.Pointed
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Orbits of lines

For `m ≠ 0` every line indexed by the integers is the tensor product of exactly one line of a degree
`m t` and one line of a degree `j` with `0 ≤ j < |m|`.

## Main results

* `FurtherNotions.existsUnique_line_iso`: the representatives.
* `FurtherNotions.finsum_mul_finrank_hom_line`: the fusion of a line with all lines.
-/

open CategoryTheory MonoidalCategory
open FurtherTheory.IntegerLines TensorCat RelativeModular

namespace FurtherNotions

/-- Every integer with a property is `m t + j` for exactly one `j` with `0 ≤ j < |m|`, if the
property depends on the class modulo `m` alone. -/
theorem existsUnique_line_iso {m : ℤ} (hm : m ≠ 0) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ i, P i → P (i % m)) {i : ℤ} (hi : P i) :
    ∃! j, j ∈ (Finset.Ico 0 |m|).filter P ∧ ∃ t : ℤ, Nonempty (line i ≅ line (m * t) ⊗ line j) := by
  have key (j t : ℤ) : Nonempty (line i ≅ line (m * t) ⊗ line j) ↔ i = m * t + j :=
    ⟨fun ⟨e⟩ => Pointed.deg_eq_of_iso e, fun h => ⟨Pointed.isoOfUnit 1 h⟩⟩
  simp only [key, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨i % m, ⟨⟨⟨Int.emod_nonneg i hm, Int.emod_lt_abs i hm⟩, hP i hi⟩, i / m,
    (Int.mul_ediv_add_emod i m).symm⟩, fun j ⟨⟨⟨h0, h1⟩, _⟩, t, ht⟩ => ?_⟩
  rw [ht, Int.mul_add_emod_self_left]
  exact ((Int.emod_abs j m).symm.trans (Int.emod_eq_of_lt h0 h1)).symm

/-- The morphisms from a line to the tensor products of another one with all lines: one of them has
a line of morphisms. -/
theorem finsum_mul_finrank_hom_line (b : ℤ → ℚ) (i j : ℤ) :
    ∑ᶠ j' : {_j' : ℤ | True}, b j * b j' *
      (Module.finrank ℚ (line i ⟶ line j ⊗ line j') : ℚ) = b j * b (i - j) := by
  have h (j' : ℤ) : (Module.finrank ℚ (line i ⟶ line j ⊗ line j') : ℚ) =
      if j' = i - j then 1 else 0 := by
    rw [Pointed.finrank_hom]
    simp [eq_sub_iff_add_eq', eq_comm]
  rw [finsum_eq_single _ ⟨i - j, trivial⟩ fun x hx => by
    rw [h, if_neg fun h => hx (Subtype.ext h), mul_zero], h, if_pos rfl, mul_one]

end FurtherNotions
