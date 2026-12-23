import Canon.Lemmas.GroupTheory.FreeGroup.NielsenReduction
import Canon.Published3.GroupTheory.NielsenOrder
import Mathlib.Data.List.Shortlex

/-!
# Nielsen's order and the cancellation in products

An element and its inverse have the same place in Nielsen's order.  If a product is as long as one of
its factors and not shorter than the other, only the half of a word that the cancellation changes
decides which of the two comes first.  So if `x y` does not come before `x` and `y`, and `y z` does
not come before `y` and `z`, then some letter of `y` is left in `x y z`.

## Main results

* `Published3.NielsenLT.wellFounded`
* `Published3.nielsenLT_mul_left_iff`, `Published3.nielsenLT_mul_right_iff`
* `Published3.overlap_add_lt_of_not_nielsenLT`
-/

open FreeGroup

namespace Published3

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {e : α × Bool → β}

omit [LinearOrder β] in
/-- The initial half of a word consists of the places of the letters of its first half. -/
theorem initialHalf_eq (w : FreeGroup α) : initialHalf e w = (firstHalf w).map e :=
  rfl

/-- An element and its inverse come before the same elements. -/
@[simp]
theorem nielsenLT_inv_left {v w : FreeGroup α} : NielsenLT e v⁻¹ w ↔ NielsenLT e v w := by
  rw [NielsenLT, NielsenLT, norm_inv_eq, inv_inv, min_comm, max_comm]

/-- The same elements come before an element and its inverse. -/
@[simp]
theorem nielsenLT_inv_right {v w : FreeGroup α} : NielsenLT e v w⁻¹ ↔ NielsenLT e v w := by
  rw [NielsenLT, NielsenLT, norm_inv_eq, inv_inv, min_comm (initialHalf e w⁻¹),
    max_comm (initialHalf e w⁻¹)]

omit [LinearOrder β] in
/-- The initial halves of elements of one length have one length. -/
theorem length_initialHalf (w : FreeGroup α) : (initialHalf e w).length = (w.norm + 1) / 2 := by
  rw [initialHalf, List.length_map, List.length_take, ← norm, min_eq_left (by omega)]

/-- If the order of the letters is a well-order, there is no infinite descent in Nielsen's order. -/
theorem NielsenLT.wellFounded [WellFoundedLT β] : WellFounded (NielsenLT (α := α) e) := by
  have h := List.Shortlex.wf (wellFounded_lt (α := β))
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (Prod.Lex (List.Shortlex (· < ·))
    (List.Shortlex (· < ·)))) fun w : FreeGroup α => (w.norm,
      min (initialHalf e w) (initialHalf e w⁻¹), max (initialHalf e w) (initialHalf e w⁻¹)))
    (fun {v w} hvw => ?_) (InvImage.wf _ (wellFounded_lt.prod_lex (h.prod_lex h)))
  have hmin (w : FreeGroup α) :
      (min (initialHalf e w) (initialHalf e w⁻¹)).length = (w.norm + 1) / 2 := by
    rcases min_choice (initialHalf e w) (initialHalf e w⁻¹) with h | h <;>
      simp [h, length_initialHalf]
  have hmax (w : FreeGroup α) :
      (max (initialHalf e w) (initialHalf e w⁻¹)).length = (w.norm + 1) / 2 := by
    rcases max_choice (initialHalf e w) (initialHalf e w⁻¹) with h | h <;>
      simp [h, length_initialHalf]
  rcases hvw with hvw | ⟨hn, hvw | ⟨heq, hvw⟩⟩
  · exact Prod.Lex.left _ _ hvw
  · exact Prod.lex_def.2 (Or.inr ⟨hn, Prod.Lex.left _ _ (.of_lex (by rw [hmin, hmin, hn]) hvw)⟩)
  · exact Prod.lex_def.2 (Or.inr ⟨hn, Prod.lex_def.2
      (Or.inr ⟨heq, .of_lex (by rw [hmax, hmax, hn]) hvw⟩)⟩)

/-- Two pairs with a common element are ordered like their other elements. -/
theorem min_lt_min_or_iff (a x y : β) :
    min a x < min a y ∨ min a x = min a y ∧ max a x < max a y ↔ x < y := by
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2 <;>
    simp only [h1, h2, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;> grind

/-- If a product is as long as the first factor and the second is not longer, its first half is that
of the first factor. -/
theorem firstHalf_mul {u w : FreeGroup α} (h : norm (u * w) = norm u) (hw : norm w ≤ norm u) :
    firstHalf (u * w) = firstHalf u := by
  obtain ⟨-, -, h1, -, h2⟩ := toWord_mul_eq u w
  rw [firstHalf, firstHalf, h, h2, List.take_append_of_le_length, List.take_take, min_eq_left]
  · omega
  · rw [List.length_take]
    simp only [norm] at *
    omega

/-- A product that is not shorter than the second factor comes before the first factor only if it is
shorter, or as long and with a smaller initial half of the inverse. -/
theorem nielsenLT_mul_left_iff {u w : FreeGroup α} (hw : norm w ≤ norm (u * w)) :
    NielsenLT e (u * w) u ↔ norm (u * w) < norm u ∨
      norm (u * w) = norm u ∧ initialHalf e (u * w)⁻¹ < initialHalf e u⁻¹ := by
  rw [NielsenLT]
  refine or_congr_right (and_congr_right fun h => ?_)
  rw [initialHalf_eq (u * w), firstHalf_mul h (h ▸ hw), ← initialHalf_eq, min_lt_min_or_iff]

/-- A product that is not shorter than the first factor comes before the second factor only if it is
shorter, or as long and with a smaller initial half. -/
theorem nielsenLT_mul_right_iff {u w : FreeGroup α} (hu : norm u ≤ norm (u * w)) :
    NielsenLT e (u * w) w ↔ norm (u * w) < norm w ∨
      norm (u * w) = norm w ∧ initialHalf e (u * w) < initialHalf e w := by
  have h := nielsenLT_mul_left_iff (e := e) (u := w⁻¹) (w := u⁻¹)
  simp only [← mul_inv_rev, norm_inv_eq, inv_inv, nielsenLT_inv_left, nielsenLT_inv_right] at h
  exact h hu

/-- Words of one length are compared before anything that follows them. -/
theorem append_lt_append {u v s : List β} (hl : u.length = v.length) (h : u < v) :
    u ++ s < v ++ s := by
  induction u generalizing v with
  | nil => simp_all [List.length_eq_zero_iff.1 hl.symm]
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.1 h).imp_right fun h => ⟨h.1, ih (by simpa using hl) h.2⟩

omit [LinearOrder β] in
/-- The initial half of a word of which a beginning, at most half of the word, is given. -/
theorem initialHalf_of_toWord {w : FreeGroup α} {p d : List (α × Bool)} (h : w.toWord = p ++ d)
    (hp : p.length ≤ d.length) : initialHalf e w =
      p.map e ++ (d.take ((d.length + 1 - p.length) / 2)).map e := by
  rw [initialHalf, norm, h, List.take_append, List.take_of_length_le, List.map_append]
  · congr 3
    simp
    omega
  · simp
    omega

/-- If `x y` does not come before `x` and `y`, nor `y z` before `y` and `z`, then some letter of `y` is
left in the product `x y z`. -/
theorem overlap_add_lt_of_not_nielsenLT (he : Function.Injective e) {x y z : FreeGroup α} (hy : y ≠ 1)
    (h1 : ¬ NielsenLT e (x * y) x) (h2 : ¬ NielsenLT e (x * y) y) (h3 : ¬ NielsenLT e (y * z) y)
    (h4 : ¬ NielsenLT e (y * z) z) : overlap x y + overlap y z < norm y := by
  have le {v w : FreeGroup α} (h : ¬ NielsenLT e v w) : norm w ≤ norm v :=
    not_lt.1 fun hlt => h (Or.inl hlt)
  rw [nielsenLT_mul_left_iff (le h2)] at h1
  rw [nielsenLT_mul_right_iff (le h3)] at h4
  have n2 := le h2
  have n3 := le h3
  obtain ⟨k1, k1', kx, hx, hxy⟩ := toWord_mul_eq x y
  obtain ⟨k2, k2', kz, hz, hyz⟩ := toWord_mul_eq y z
  by_contra! hk
  have h5 : norm (x * y) = norm x := by omega
  have h6 : norm (y * z) = norm z := by omega
  have h7 : overlap x y = overlap y z := by omega
  have h8 : norm y - overlap y z = overlap y z := by omega
  simp only [h5, h6, lt_irrefl, true_and, false_or, not_lt] at h1 h4
  rw [h7] at hx hxy
  rw [h8] at hz hyz
  set k := overlap y z
  set p := y.toWord.take k with hp
  set c := y.toWord.drop k with hc
  have hy' : y.toWord = p ++ c := (List.take_append_drop _ _).symm
  have hpc : p.length = k ∧ c.length = k := by
    simp only [hp, hc, List.length_take, List.length_drop]
    simp only [norm] at h8 k1'
    omega
  have hx' : x.toWord = x.toWord.take (norm x - k) ++ invRev p := by
    rw [hx, invRev_invRev, List.take_append_drop]
  have hz' : z.toWord = invRev c ++ z.toWord.drop k := by
    rw [← hz, List.take_append_drop]
  set a := x.toWord.take (norm x - k) with ha
  set d := z.toWord.drop k with hd
  have hal : a.length = norm x - k := by
    rw [ha, List.length_take, ← norm, min_eq_left (Nat.sub_le _ _)]
  have hdl : d.length = norm z - k := by rw [hd, List.length_drop, ← norm]
  have hle {p q b : List (α × Bool)} {v w : FreeGroup α} (hv : v.toWord = p ++ b)
      (hw : w.toWord = q ++ b) (hpq : p.length = q.length) (hpb : p.length ≤ b.length)
      (h : initialHalf e v ≤ initialHalf e w) : p.map e ≤ q.map e := by
    rw [initialHalf_of_toWord hv hpb, initialHalf_of_toWord hw (hpq ▸ hpb), hpq] at h
    exact not_lt.1 fun hlt => h.not_gt (append_lt_append (by simp [hpq]) hlt)
  have h9 := hle (p := p) (q := invRev c) (b := invRev a)
    (by rw [toWord_inv, hx', invRev_append, invRev_invRev]) (by rw [toWord_inv, hxy, invRev_append])
    (by rw [invRev_length, hpc.1, hpc.2]) (by rw [invRev_length]; omega) h1
  have h10 := hle (p := invRev c) (q := p) hz' hyz (by rw [invRev_length, hpc.1, hpc.2])
    (by rw [invRev_length]; omega) h4
  have h11 := List.map_injective_iff.2 he (h9.antisymm h10)
  exact hy (by rw [← mk_toWord (x := y), hy', h11, ← mul_mk, ← inv_mk, inv_mul_cancel])

end Published3
