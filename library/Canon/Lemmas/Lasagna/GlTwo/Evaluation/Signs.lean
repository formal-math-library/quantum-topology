/-
Koszul signs of lists of graded symbols.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Koszul exponents

For degrees `d` and an injective rank `r` on symbols, `koszulExp d r l` is the sum of `d i * d j`
over the pairs of a list `l` that stand against the ranks.  Its parity gives the sign of sorting
`l`.  Moving a symbol `m` to the front costs `passExp d m l`, and changes the exponent by this
and a term that depends on the set of symbols alone, up to an even number.
-/

namespace Lasagna.GlTwo

variable {ι : Type} [DecidableEq ι] (d : ι → ℤ) (r : ι → ℕ)

/-- The exponent of the sign of sorting a list by rank. -/
def koszulExp : List ι → ℤ
  | [] => 0
  | i :: l => d i * ((l.filter fun j => decide (r j < r i)).map d).sum + koszulExp l

/-- The exponent of the sign of moving a symbol to the front of a list. -/
def passExp (m : ι) : List ι → ℤ
  | [] => 0
  | i :: l => if i = m then 0 else d i * d m + passExp m l

/-- The exponent of the sign of moving a symbol to its rank from the front. -/
def lowExp (m : ι) (J : Finset ι) : ℤ := d m * ∑ j ∈ J with r j < r m, d j

theorem lowExp_toFinset (m : ι) {l : List ι} (hl : l.Nodup) :
    lowExp d r m l.toFinset = d m * ((l.filter fun j => decide (r j < r m)).map d).sum := by
  rw [lowExp, ← List.sum_toFinset d (hl.filter _), List.toFinset_filter]
  simp

theorem sum_map_erase {m : ι} {l : List ι} (hm : m ∈ l) :
    d m + ((l.erase m).map d).sum = (l.map d).sum := by
  rw [((List.perm_cons_erase hm).map d).sum_eq, List.map_cons, List.sum_cons]

/-- **Moving a symbol to the front** changes the exponent by `passExp` and `lowExp`, up to an even
number. -/
theorem koszulExp_erase (hr : Function.Injective r) {m : ι} :
    ∀ {l : List ι}, l.Nodup → m ∈ l → ∃ z : ℤ,
      koszulExp d r l = koszulExp d r (l.erase m) + passExp d m l + lowExp d r m l.toFinset +
        2 * z
  | [], _, h => absurd h List.not_mem_nil
  | i :: l, hl, h => by
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    rw [lowExp_toFinset d r m hl]
    by_cases him : i = m
    · subst him
      refine ⟨0, ?_⟩
      simp [koszulExp, passExp]
      exact add_comm _ _
    · have hm : m ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm him)
      obtain ⟨z, hz⟩ := koszulExp_erase hr hl' hm
      rw [lowExp_toFinset d r m hl'] at hz
      rw [List.erase_cons_tail (by simpa using him)]
      simp only [koszulExp, passExp, if_neg him, List.filter_cons]
      rcases lt_or_gt_of_ne (hr.ne him) with hlt | hgt
      · -- `i` ranks below `m`
        have h' : ((l.erase m).filter fun j => decide (r j < r i)) =
            l.filter fun j => decide (r j < r i) := by
          rw [hl'.erase_eq_filter, List.filter_filter]
          refine List.filter_congr fun j _ => ?_
          by_cases hj : j = m <;> simp [hj, hlt.le.not_gt]
        refine ⟨z - d i * d m, ?_⟩
        simp only [hlt, decide_true, if_true, List.map_cons, List.sum_cons, h', hz]
        ring
      · have h' : ((l.filter fun j => decide (r j < r i)).map d).sum =
            d m + (((l.erase m).filter fun j => decide (r j < r i)).map d).sum := by
          have hp : (m :: (l.erase m).filter fun j => decide (r j < r i)).Perm
              (l.filter fun j => decide (r j < r i)) := by
            simpa [List.filter_cons, hgt] using
              ((List.perm_cons_erase hm).filter fun j => decide (r j < r i)).symm
          rw [← (hp.map d).sum_eq, List.map_cons, List.sum_cons]
        refine ⟨z, ?_⟩
        simp only [hgt.not_gt, decide_false, Bool.false_eq_true, if_false, h', hz]
        ring

/-- The signs of lists related by moving a symbol to the front. -/
theorem neg_one_zpow_koszulExp_erase {k : Type} [Field k] (hr : Function.Injective r) {m : ι}
    {l : List ι} (hl : l.Nodup) (hm : m ∈ l) :
    (-1 : k) ^ koszulExp d r l * (-1 : k) ^ passExp d m l =
      (-1 : k) ^ lowExp d r m l.toFinset * (-1 : k) ^ koszulExp d r (l.erase m) := by
  obtain ⟨z, hz⟩ := koszulExp_erase d r hr hl hm
  have h0 : (-1 : k) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [← zpow_add₀ h0, ← zpow_add₀ h0, show koszulExp d r l + passExp d m l =
    lowExp d r m l.toFinset + koszulExp d r (l.erase m) + 2 * (z + passExp d m l) by rw [hz]; ring,
    zpow_add₀ h0, zpow_mul]
  simp

end Lasagna.GlTwo
