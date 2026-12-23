import Canon.Lemmas.Hecke.Seminormal.SignIdem
import Canon.Lemmas.Links3.Hecke.AntisymmetriserUnique

/-!
# The sign idempotent of the Hecke algebra

The proofs take as sign idempotent of the Hecke algebra on `n` strands the diagonal matrix unit of
the tableau with one column, for a parameter `q` at which the quantum integers `[1], [2], …` are
units.  Over a field this is the official q-antisymmetriser.
-/

open Published3.Hecke HeckeAlgebraB HeckeAlgebraB.ContentRep

namespace Published3.Links.SignIdempotent

variable {k : Type*} [Field k] {q : kˣ}

/-- The quantum factorial does not vanish at an admissible parameter. -/
theorem qFactorial_ne_zero (hq : Admissible q) (n : ℕ) : (qFactorial q⁻¹ n : k) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j _ h0 => (hq j).ne_zero ?_
  have h : ((j : ℤ) + 1).toNat = j + 1 := by omega
  have h' : (-((j : ℤ) + 1)).toNat = 0 := by omega
  rw [qInt, h, h', Finset.sum_range_zero, sub_zero] at h0
  have h1 : (q : k) ^ j * ∑ i ∈ Finset.range (j + 1), ((q⁻¹ ^ i : kˣ) : k) = 0 := by
    rw [h0, mul_zero]
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, qnum_natCast,
    ← Finset.sum_range_reflect, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.add_sub_cancel, pow_sub₀ _ q.ne_zero hi', inv_pow, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val]

/-- **The sign idempotent** of the Hecke algebra over a field is the official q-antisymmetriser. -/
theorem signIdem_eq_antisymmetriser (hq : Admissible q) (n : ℕ) :
    signIdem hq n = antisymmetriser q n := by
  refine eq_antisymmetriser (qFactorial_ne_zero hq n) (isIdempotentElem_signIdem hq n) (fun h => ?_)
    (T_mul_signIdem hq)
  have h2 := congrFun (congrFun (seminormalRep_signIdem hq n) (YoungDiagram.Std.column n))
    (YoungDiagram.Std.column n)
  rw [h, map_zero, Matrix.single_apply_same] at h2
  exact zero_ne_one h2

end Published3.Links.SignIdempotent
