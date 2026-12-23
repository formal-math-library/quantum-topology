import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Torus
import Canon.Other.Proofs.Lemmas.Braid.Traced.FullTwist

/-!
# Band generators and full twists of traced braids

The proofs about traced braids have band generators `Canon.TracedBraid.band` and full twists
`Canon.TracedBraid.twist` of their own, in their own presentation of the braid group.  They are the
official band generators, torus braids and squares of Garside's half twist.

## Main results

* `Published3.Links.TracedBraid.band_eq`: the band generators agree.
* `Published3.Links.TracedBraid.twist_eq`: the full twist of the first `q` strands is the official
  full twist on `q` strands with straight strands added.
-/

namespace Published3.Links.TracedBraid

open Canon.TracedBraid

variable {n : ℕ}

/-- Let `f` be the homomorphism between the two braid groups that matches the generators.  It sends
the descending product `σ_{b-1} ⋯ σ_a` to the path from `a` to `b`. -/
theorem map_descendingSegment (f : Braid.BraidGroup n →* Canon.BraidGroup n)
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) {a b : ℕ} (hb : b < n) :
    f (Braid.descendingSegment n a b) = path n a b := by
  induction b with
  | zero => rw [Braid.descendingSegment_of_le (Nat.zero_le a), map_one, path_of_le (Nat.zero_le a)]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h | h
    · rw [Braid.descendingSegment_of_le h, map_one, path_of_le h]
    · rw [path_succ h, ← ih (by omega), Braid.descendingSegment_eq_prod_range' (by omega),
        Braid.descendingSegment_eq_prod_range' (by omega), Nat.sub_add_comm h, List.range'_concat,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.prod_cons, map_mul, one_mul, Nat.add_sub_cancel' h,
        Braid.BraidGroup.σNat_of_lt (by omega), hf, gen, dif_pos hb]

/-- **Band generators.**  Let `f` be the homomorphism between the two braid groups that matches the
generators.  For strands `a < b` the band generator of the proofs is the official one. -/
theorem band_eq (f : Braid.BraidGroup n →* Canon.BraidGroup n)
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) {s t : Fin n} (h : s < t) :
    band n s t = f (Braid.band t s) := by
  have hst : (s : ℕ) < t := h
  rw [Braid.band, min_eq_left hst.le, max_eq_right hst.le, map_mul, map_inv,
    map_descendingSegment f hf t.isLt, map_descendingSegment f hf t.isLt, band,
    path_succ_left hst]

/-- Straight strands on the right do not change a path among the first `q` strands. -/
theorem inclusion_path {q : ℕ} (h : q ≤ n) (a : ℕ) {b : ℕ} (hb : b < q) :
    Canon.BraidGroup.inclusion h (path q a b) = path n a b := by
  induction b with
  | zero => rw [path_of_le (Nat.zero_le a), path_of_le (Nat.zero_le a), map_one]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hba | hba
    · rw [path_of_le hba, path_of_le hba, map_one]
    · rw [path_succ hba, path_succ hba, map_mul, ih (by omega), gen, gen, dif_pos hb,
        dif_pos (hb.trans_le h), Canon.BraidGroup.inclusion_σ]

/-- **Full twists.**  Let `f` be the homomorphism between the two braid groups on `q` strands that
matches the generators.  For `q ≤ n` the full twist of the first `q` among `n` strands is the torus
braid on `q` strands with `q` twists, which is the square of Garside's half twist, with `n - q`
straight strands added on the right. -/
theorem twist_eq {q : ℕ} (f : Braid.BraidGroup q →* Canon.BraidGroup q)
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) (h : q ≤ n) :
    twist n q = Canon.BraidGroup.inclusion h (f (Braid.torusBraid q q)) ∧
      twist n q = Canon.BraidGroup.inclusion h (f (Braid.garside q ^ 2)) := by
  rw [← Braid.torusBraid_self, and_self]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [twist]
  · -- the half twist carries the product of the generators to the product in the other order
    have key : Braid.dualGarside q ^ (q : ℤ) = Braid.torusBraid q q := by
      rw [← mul_left_inj (Braid.garside q), ← Braid.garside_mul_torusBraid, Braid.torusBraid_self,
        ← pow_succ, ← pow_succ']
    rw [← key, zpow_natCast, map_pow, map_pow, Braid.dualGarside,
      map_descendingSegment f hf (Nat.sub_lt hq one_pos),
      inclusion_path h 0 (Nat.sub_lt hq one_pos), twist]

end Published3.Links.TracedBraid
