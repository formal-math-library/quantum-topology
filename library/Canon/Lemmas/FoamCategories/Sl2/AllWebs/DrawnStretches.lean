/-
Repeated levels of a web that is seen in a closed web.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.RowSlides

/-!
# Repeated levels in closed webs

A web that is read level by level is seen in a closed web, the last level being repeated.  If one of
its levels is repeated, the rows below it move down, the last one first; if it no longer is, they
move up again.  All this is done by membranes, which act on the colourings of the closed web by the
bijection that moves the levels.

* `FoamCat.Sl2.AllWebs.height_stretch`: the heights of a web with a repeated level.
* `FoamCat.Sl2.AllWebs.exists_stretchEquiv`: **a level is repeated, or no longer is.**
-/

open GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H H' : ℤ × ℤ →₀ ℤ}
  {R : Set (ℤ × ℤ)} {a b j : ℤ} {g : ℤ → ℤ} {v : List Row}

/-- Some rows move down past a repeated level.  In the columns from `a` to `b` the web of `H` shows
the rows `v` below the bricks `(i, j)`, over a repeated level `g`; in that of `H'` they have moved
down by one. -/
theorem exists_rowsEquiv (hφ : φ (X 0) ≠ φ (X 1))
    (hv : ∀ r ∈ v, ∀ i ∈ r.support, (r i).natAbs ≤ 2 ∧ a < i ∧ i < b)
    (hH : ∀ i, a ≤ i → i ≤ b → ∀ k : ℕ, k ≤ v.length + 1 → H (i, j + k) = g i + (v.drop k).sum i)
    (hH' : ∀ p, H' p = H p + if j < p.2 then v.getD (p.2 - j - 1).toNat 0 p.1 else 0)
    (hR : ∀ i k, a ≤ i → i ≤ b → j < k → k ≤ j + v.length → (i, k) ∈ R) :
    ∃ e : HeightFamily H 2 ≃ HeightFamily H' 2,
      (∀ c x p, (e c).1 x p = if (a ≤ p.1 ∧ p.1 ≤ b) ∧ j < p.2 ∧ p.2 ≤ j + v.length then
        c.1 x (p.1, p.2 - 1) else c.1 x p) ∧
      IsDrawnEquiv φ R (rowsDown v (j + 1)) (rowsUp v (j + 1)) e := by
  induction v generalizing j H' with
  | nil =>
    obtain rfl : H' = H := Finsupp.ext fun p => by simpa using hH' p
    refine ⟨.refl _, fun c x p => ?_, .refl⟩
    rw [if_neg]
    · rfl
    · simp
  | cons r v ih =>
    rw [List.forall_mem_cons] at hv
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ × ℤ →₀ ℤ, ∀ p, ρ p = if p.2 = j + 1 then r p.1 else 0 := by
      refine ⟨Finsupp.embDomain ⟨fun i => (i, j + 1), fun _ _ h => (Prod.ext_iff.1 h).1⟩ r,
        fun p => ?_⟩
      split_ifs with hp
      · rw [show p = (p.1, j + 1) from Prod.ext rfl hp]
        exact Finsupp.embDomain_apply_self _ _ _
      · refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
        rintro ⟨i, rfl⟩
        exact hp rfl
    have h₁ : ∀ p, (H' - ρ) p = H p + if j + 1 < p.2 then
        v.getD (p.2 - (j + 1) - 1).toNat 0 p.1 else 0 := fun p => by
      rw [Finsupp.sub_apply, hH', hρ]
      rcases lt_trichotomy p.2 (j + 1) with hp | hp | hp
      · rw [if_neg (by omega), if_neg hp.ne, if_neg (by omega)]
        ring
      · rw [if_pos (by omega), if_pos hp, if_neg (by omega), hp]
        simp
      · rw [if_pos (by omega), if_neg hp.ne', if_pos hp,
          show (p.2 - j - 1).toNat = (p.2 - (j + 1) - 1).toNat + 1 by omega, List.getD_cons_succ]
        ring
    have hlevel : ∀ i, a ≤ i → i ≤ b → (H' - ρ) (i, j + 2) = (H' - ρ) (i, j + 1) ∧
        (H' - ρ) (i, j) = (H' - ρ) (i, j + 1) + r i := fun i hi hi' => by
      have e₀ := hH i hi hi' 0 (by simp)
      have e₁ := hH i hi hi' 1 (by simp)
      have e₂ := hH i hi hi' 2 (by simp)
      rw [h₁, h₁, h₁, if_pos (by simp), if_neg (by simp), if_neg (by simp),
        show (j + 2 - (j + 1) - 1).toNat = 0 by omega]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, List.drop_zero,
        List.drop_succ_cons, List.sum_cons, Finsupp.add_apply] at e₀ e₁ e₂ ⊢
      refine ⟨?_, by omega⟩
      rcases v with - | ⟨s, v⟩
      · simp_all
      · simp at e₁ e₂ ⊢
        omega
    obtain ⟨e, he, h⟩ := ih hv.2 (fun i hi hi' k hk => by
      have := hH i hi hi' (k + 1) (by simpa using hk)
      rw [List.drop_succ_cons] at this
      rw [← this]
      push_cast
      rw [add_right_comm, add_assoc j]) h₁
      (fun i k hi hi' hk hk' => hR i k hi hi' (by omega) (by simp; omega))
    obtain ⟨f, hf, h'⟩ := exists_rowEquiv (H := H' - ρ) (H' := H') (r := r) (j := j) (R := R) hφ
      (fun i hi => (hv.1 i hi).1)
      (fun i hi => have := hv.1 i hi
        ⟨(hlevel i (by omega) (by omega)).1, by
          rw [(hlevel (i - 1) (by omega) (by omega)).1]⟩)
      (fun i hi => have := hv.1 i hi
        ⟨(hlevel i (by omega) (by omega)).2, (hlevel (i + 1) (by omega) (by omega)).2⟩)
      (fun p => by rw [Finsupp.sub_apply, hρ]; ring)
      (fun i hi => have := hv.1 i hi
        hR i _ (by omega) (by omega) (by omega) (by simp))
    refine ⟨e.trans f, fun c x p => ?_, h.trans h'⟩
    obtain ⟨i, k⟩ := p
    rw [Equiv.trans_apply, hf, he, he]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases eq_or_ne k (j + 1) with rfl | hk
    · by_cases hi : i ∈ r.support
      · have := hv.1 i hi
        rw [if_pos ⟨rfl, hi⟩, if_neg (by omega), if_pos (by omega), add_sub_cancel_right]
      · rw [if_neg fun h => hi h.2, if_neg (by omega)]
        split_ifs with h'
        · have h₀ : hexNeighbour (i, j + 1) 0 = (i, j) := by simp [hexNeighbour]
          have e₁ := (hlevel i h'.1.1 h'.1.2).2
          rw [h₁, h₁, if_neg (by simp), if_neg (by simp), Finsupp.notMem_support_iff.1 hi] at e₁
          have := apply_hexNeighbour_eq (H := H) (p := (i, j + 1)) (k := 0) (by rw [h₀]; omega) c x
          rw [h₀] at this
          rw [add_sub_cancel_right, this]
        · rfl
    · rw [if_neg fun h => hk h.1]
      exact if_congr (by omega) rfl rfl

/-- The heights of a web whose level between the rows `u` and `v` is repeated. -/
theorem height_stretch (h : Level) (u v : List Row) (p : ℤ × ℤ) :
    height h (u ++ 0 :: v) p = height h (u ++ v) p +
      if u.length < p.2 then v.getD (p.2 - u.length - 1).toNat 0 p.1 else 0 := by
  have key : ∀ (v : List Row) (t : ℕ), (v.drop t).sum = v.getD t 0 + (v.drop (t + 1)).sum := by
    intro v t
    induction v generalizing t with
    | nil => simp
    | cons r v ih =>
      cases t with
      | zero => simp
      | succ t => simpa using ih t
  unfold height
  split_ifs with hp
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, p.2 = u.length + 1 + t := ⟨(p.2 - u.length - 1).toNat, by omega⟩
    rw [ht, show ((u.length : ℤ) + 1 + t).toNat = u.length + (t + 1) by omega,
      show ((u.length : ℤ) + 1 + t - u.length - 1).toNat = t by omega, List.drop_append,
      List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.drop_succ_cons, List.nil_append, List.nil_append, key v t, Finsupp.add_apply]
    ring
  · rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    simp

/-- **A level is repeated, or no longer is.**  The closed web of `H` shows the web with the rows `u`
and `v`, and that of `H'` the one in which the level between `u` and `v` is repeated.  Their
colourings correspond: the levels below `u` move down.  The membranes that move the rows `v` down
act by this bijection, and those that move them up by its inverse. -/
theorem exists_stretchEquiv (hφ : φ (X 0) ≠ φ (X 1)) {u : List Row} {h : Level} {n : ℕ} {c : ℤ}
    (hv : ∀ r ∈ v, ∀ i ∈ r.support, (r i).natAbs ≤ 2 ∧ |i| < n) (hn : (u ++ v).length < n)
    (hH : ∀ p ∈ box n, H p = c + height h (u ++ v) p)
    (hH' : ∀ p, H' p = H p + (height h (u ++ 0 :: v) p - height h (u ++ v) p)) :
    ∃ e : HeightFamily H 2 ≃ HeightFamily H' 2,
      (∀ a x p, (e a).1 x p = if |p.1| ≤ n ∧ u.length < p.2 ∧ p.2 ≤ (u ++ v).length then
        a.1 x (p.1, p.2 - 1) else a.1 x p) ∧
      IsDrawnEquiv φ (box n) (rowsDown v (u.length + 1)) (rowsUp v (u.length + 1)) e := by
  obtain ⟨e, he, h⟩ := exists_rowsEquiv (H := H) (H' := H') (R := box n) (a := -n) (b := n)
    (j := u.length) (g := fun i => c + h i) (v := v) hφ
    (fun r hr i hi => by
      have := hv r hr i hi
      rw [abs_lt] at this
      exact ⟨this.1, this.2⟩)
    (fun i hi hi' k hk => by
      rw [List.length_append] at hn
      rw [hH _ (mem_box.2 ⟨⟨hi, hi'⟩, by simp only; omega, by simp only; omega⟩), height]
      simp only
      rw [show ((u.length : ℤ) + k).toNat = u.length + k by omega, List.drop_append,
        List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, List.nil_append]
      ring)
    (fun p => by rw [hH', height_stretch, add_sub_cancel_left])
    (fun i k hi hi' hk hk' => mem_box.2 ⟨⟨hi, hi'⟩, by simp only; omega, by
      rw [List.length_append] at hn
      simp only
      omega⟩)
  refine ⟨e, fun a x p => (he a x p).trans (if_congr ?_ rfl rfl), h⟩
  rw [abs_le, List.length_append, Nat.cast_add]

end FoamCat.Sl2.AllWebs
