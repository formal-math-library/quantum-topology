import Canon.Lemmas.GroupTheory.FreeGroup.NielsenReduction

/-!
# The length of a product of three elements of a free group

If the letters of `y` that cancel in `x y` and in `y z` are fewer than all, no more letters cancel in
`x y z`.

## Main results

* `FreeGroup.norm_mul_mul_of_overlap_add_lt`
* `FreeGroup.overlap_add_lt_iff`
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- If some letter of `y` is left in `x y z`, only the letters cancel that cancel in `x y` and in
`y z`. -/
theorem norm_mul_mul_of_overlap_add_lt {x y z : FreeGroup α}
    (h : overlap x y + overlap y z < norm y) :
    norm (x * y * z) + 2 * (overlap x y + overlap y z) = norm x + norm y + norm z := by
  obtain ⟨k1, k1', kx, hx, hxy⟩ := toWord_mul_eq x y
  obtain ⟨k2, k2', kz, hz, hyz⟩ := toWord_mul_eq y z
  set k := overlap x y
  set l := overlap y z
  set m := (y.toWord.drop k).take (norm y - l - k) with hm
  have hml : m.length = norm y - l - k := by
    rw [hm, List.length_take, List.length_drop, ← norm]
    omega
  have hd : y.toWord.drop k = m ++ y.toWord.drop (norm y - l) := by
    conv_lhs => rw [← List.take_append_drop (norm y - l - k) (y.toWord.drop k)]
    rw [List.drop_drop, ← hm]
    congr 2
    omega
  have ht : y.toWord.take (norm y - l) = y.toWord.take k ++ m := by
    conv_lhs => rw [← List.take_append_drop k (y.toWord.take (norm y - l))]
    rw [List.take_take, min_eq_left (by omega), List.drop_take, ← hm]
  have hr1 := isReduced_toWord (x := x * y)
  have hr2 := isReduced_toWord (x := y * z)
  rw [hxy, hd, ← List.append_assoc] at hr1
  rw [hyz, ht, List.append_assoc] at hr2
  replace hr1 := hr1.infix (List.prefix_append _ _).isInfix
  replace hr2 := hr2.infix (List.suffix_append _ _).isInfix
  have hr := hr1.append_overlap hr2 (List.ne_nil_of_length_pos (by omega))
  have heq : x * y * z = mk (x.toWord.take (norm x - k) ++ m ++ z.toWord.drop l) := by
    rw [← mk_toWord (x := x * y), hxy, hd]
    conv_lhs => rw [← mk_toWord (x := z), ← List.take_append_drop l z.toWord, hz]
    simp only [← mul_mk, ← inv_mk, mul_assoc, mul_inv_cancel_left]
  have h1 : x.toWord.length = norm x := rfl
  have h2 : z.toWord.length = norm z := rfl
  rw [heq, norm, toWord_mk, hr.reduce_eq]
  simp only [List.length_append, List.length_take, List.length_drop, h1, h2, hml]
  omega

/-- If at most half of `y` cancels in `x y` and in `y z`, then some letter of `y` is left in `x y z`
exactly when this product is long enough. -/
theorem overlap_add_lt_iff {x y z : FreeGroup α} (hx : 2 * overlap x y ≤ norm y)
    (hz : 2 * overlap y z ≤ norm y) :
    overlap x y + overlap y z < norm y ↔ norm x + norm z < norm (x * y * z) + norm y := by
  constructor
  · intro h
    have := norm_mul_mul_of_overlap_add_lt h
    omega
  · intro h
    by_contra! hk
    obtain ⟨k1, k1', kx, hx', hxy⟩ := toWord_mul_eq x y
    obtain ⟨k2, k2', kz, hz', hyz⟩ := toWord_mul_eq y z
    set k := overlap x y
    set l := overlap y z
    have heq : x * y * z = mk (x.toWord.take (norm x - k) ++ z.toWord.drop l) := by
      rw [← mk_toWord (x := x * y), hxy, show k = norm y - l by omega]
      conv_lhs => rw [← mk_toWord (x := z), ← List.take_append_drop l z.toWord, hz']
      simp only [← mul_mk, ← inv_mk, mul_assoc, mul_inv_cancel_left]
    have hle := norm_mk_le (L₁ := x.toWord.take (norm x - k) ++ z.toWord.drop l)
    rw [← heq, List.length_append, List.length_take, List.length_drop, ← norm, ← norm] at hle
    omega

end FreeGroup
