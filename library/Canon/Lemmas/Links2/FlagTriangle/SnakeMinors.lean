/-
The minors of the matrix of a snake, as products of coordinates.
-/
import Canon.Lemmas.Links2.FlagTriangle.SnakeColumns

/-!
# Minors of the matrix of a snake

The minor of the matrix of a snake with the rows `b, …, b + c - 1` and the first `c` columns is a
product of coordinates.

## Main statement

* `Published2.FlagTriangle.rowsDet_snake`.
-/

open HigherTeichmuller Matrix FockGoncharov
open scoped MatrixGroups

namespace Published2.FlagTriangle

variable {K : Type*} [Field K] {m n : ℕ}

/-- One vector of a determinant is replaced by another one, up to multiples of the others. -/
theorem rowsDet_replace (l r : List (Fin m → K)) (hlen : l.length + r.length + 1 ≤ m)
    {v w : Fin m → K} {t : K} (h : v - t • w ∈ Submodule.span K {x | x ∈ l ∨ x ∈ r}) :
    rowsDet (l ++ v :: r) = t * rowsDet (l ++ w :: r) := by
  have hl : l.length < m := by omega
  have h0 : Submodule.span K {x | x ∈ l ∨ x ∈ r} ≤ LinearMap.ker (rowsDetLinear l r hl) := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, rowsDetLinear_apply]
    rcases hx with hx | hx
    · exact rowsDet_eq_zero_of_mem l r hx hl
    · obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hx
      rw [show l ++ x :: (r₁ ++ x :: r₂) = (l ++ x :: r₁) ++ x :: r₂ by simp]
      refine rowsDet_eq_zero_of_mem _ r₂ (by simp) ?_
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
  have h1 := LinearMap.mem_ker.1 (h0 h)
  rwa [map_sub, map_smul, rowsDetLinear_apply, rowsDetLinear_apply, sub_eq_zero] at h1

/-- Vectors are replaced one after the other, up to multiples of earlier vectors. -/
theorem rowsDet_replace_front (l : List (Fin m → K)) (v w : ℕ → Fin m → K) (t : ℕ → K) (c : ℕ)
    (h : ∀ i < c, v i - t i • w i ∈ Submodule.span K {x | x ∈ l ∨ ∃ j < i, x = w j})
    (r : List (Fin m → K)) (hlen : l.length + c + r.length ≤ m) :
    rowsDet (l ++ ((List.range c).map v ++ r)) =
      (∏ i ∈ Finset.range c, t i) * rowsDet (l ++ ((List.range c).map w ++ r)) := by
  induction c generalizing r with
  | zero => simp
  | succ c ih =>
    have h1 := ih (fun i hi => h i (by omega)) (v c :: r) (by simp; omega)
    have h2 := rowsDet_replace (l ++ (List.range c).map w) r (v := v c) (w := w c) (t := t c)
      (by simp; omega) (Submodule.span_mono (fun x hx => ?_) (h c (Nat.lt_succ_self c)))
    · rw [List.range_succ, List.map_append, List.map_append, List.append_assoc, List.append_assoc,
        List.map_singleton, List.map_singleton, List.singleton_append, List.singleton_append, h1,
        Finset.prod_range_succ, mul_assoc, ← List.append_assoc, h2, List.append_assoc]
    · rcases hx with hx | ⟨j, hj, rfl⟩
      · exact Or.inl (List.mem_append_left _ hx)
      · exact Or.inl (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

/-- Vectors are replaced one before the other, up to multiples of later vectors. -/
theorem rowsDet_replace_back (l : List (Fin m → K)) (v w : ℕ → Fin m → K) (t : ℕ → K) (c : ℕ)
    (r : List (Fin m → K)) (h : ∀ i < c, v i - t i • w i ∈
      Submodule.span K {x | x ∈ l ∨ x ∈ r ∨ ∃ j, i < j ∧ j < c ∧ x = w j})
    (hlen : l.length + c + r.length ≤ m) :
    rowsDet (l ++ ((List.range c).map v ++ r)) =
      (∏ i ∈ Finset.range c, t i) * rowsDet (l ++ ((List.range c).map w ++ r)) := by
  induction c generalizing r with
  | zero => simp
  | succ c ih =>
    have h2 := rowsDet_replace (l ++ (List.range c).map v) r (v := v c) (w := w c) (t := t c)
      (by simp; omega) (Submodule.span_mono (fun x hx => ?_) (h c (Nat.lt_succ_self c)))
    · have h1 := ih (w c :: r) (fun i hi => Submodule.span_mono (fun x hx => ?_)
        (h i (by omega))) (by simp; omega)
      · rw [List.range_succ, List.map_append, List.map_append, List.append_assoc,
          List.append_assoc, List.map_singleton, List.map_singleton, List.singleton_append,
          List.singleton_append, Finset.prod_range_succ, ← List.append_assoc, h2,
          List.append_assoc, h1]
        ring
      · rcases hx with hx | hx | ⟨j, h3, h4, rfl⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hx))
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | rfl
          · exact Or.inr (Or.inr ⟨j, h3, h5, rfl⟩)
          · exact Or.inr (Or.inl List.mem_cons_self)
    · rcases hx with hx | hx | ⟨j, h3, h4, rfl⟩
      · exact Or.inl (List.mem_append_left _ hx)
      · exact Or.inr hx
      · omega

/-! ### The determinants of the products of strips -/

/-- The determinant of the list `L`, the first `s` vectors of the standard basis and the images of
`c` further ones under the product of the strips from `r` on. -/
private def stripsDet (X : ℕ → ℕ → ℕ → Kˣ) (L : List (Fin (n + 1) → K)) (s c r : ℕ) : K :=
  rowsDet (L ++ ((List.range s).map (unitVec K n) ++ (List.range c).map fun l =>
    (strips X r (n - r) : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n (r + l)))

private theorem stripsDet_step (X : ℕ → ℕ → ℕ → Kˣ) (L : List (Fin (n + 1) → K)) {s c r : ℕ}
    (hr : r < s) (hn : r < n) (hlen : L.length + s + c ≤ n + 1) :
    stripsDet X L s c r =
      (∏ l ∈ Finset.range c, stripWeight n (stripCoord X n r) (r + l)) *
        stripsDet X L s c (r + 1) := by
  have key := rowsDet_replace_front (L ++ (List.range s).map (unitVec K n))
    (fun l => (strips X r (n - r) : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n (r + l))
    (fun l => (strips X (r + 1) (n - (r + 1)) : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n (r + 1 + l))
    (fun l => stripWeight n (stripCoord X n r) (r + l)) c (fun l _ => ?_) [] (by simp; omega)
  · simpa [stripsDet] using key
  · have h1 := strips_mulVec_sub_mem X (show (r + 1) + (n - (r + 1)) = n by omega) (r + l)
    rw [show n - r = (n - (r + 1)) + 1 by omega, strips_succ, Units.val_mul,
      ← Matrix.mulVec_mulVec, strip_mulVec _ (by omega), if_pos (Nat.le_add_right r l),
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      show r + l + 1 = r + 1 + l by omega, add_sub_cancel_right]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have h2 : Submodule.span K {x | r + 1 ≤ r + 0 ∧ ∃ j > r + 0, x = unitVec K n j} = ⊥ := by
        rw [Submodule.span_eq_bot]
        intro x hx
        exact absurd hx.1 (by omega)
      rw [h2, Submodule.mem_bot, sub_eq_zero] at h1
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (List.mem_append_right _
        (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩))))
    · refine Submodule.subset_span (Or.inr ⟨l - 1, by omega, ?_⟩)
      rw [show r + 1 + (l - 1) = r + l by omega]

private theorem stripsDet_base (X : ℕ → ℕ → ℕ → Kˣ) (L : List (Fin (n + 1) → K)) {s c : ℕ}
    (hs : s ≤ n) (hlen : L.length + s + c ≤ n + 1)
    (hL : ∀ k, s + c ≤ k → k ≤ n → unitVec K n k ∈ Submodule.span K {x | x ∈ L}) :
    stripsDet X L s c s = (∏ l ∈ Finset.range c, stripsWeight X n s (s + l)) *
      rowsDet (L ++ (List.range (s + c)).map (unitVec K n)) := by
  have key := rowsDet_replace_back (L ++ (List.range s).map (unitVec K n))
    (fun l => (strips X s (n - s) : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n (s + l))
    (fun l => unitVec K n (s + l)) (fun l => stripsWeight X n s (s + l)) c [] (fun l _ => ?_)
    (by simp; omega)
  · rw [List.range_add, List.map_append, List.map_map]
    simpa [stripsDet, Function.comp_def] using key
  · refine Submodule.span_le.2 ?_ (strips_mulVec_sub_mem X (show s + (n - s) = n by omega) (s + l))
    rintro x ⟨-, j, hj, rfl⟩
    rcases lt_or_ge n j with h1 | h1
    · rw [unitVec_eq_zero h1]
      exact zero_mem _
    · rcases lt_or_ge j (s + c) with h2 | h2
      · exact Submodule.subset_span (Or.inr (Or.inr ⟨j - s, by omega, by omega, by
          rw [show s + (j - s) = j by omega]⟩))
      · exact Submodule.span_mono (fun x hx => Or.inl (List.mem_append_left _ hx)) (hL j h2 h1)

/-- The minors of the matrix of a snake, as products of its coordinates. -/
def snakeMinor (X : ℕ → ℕ → ℕ → Kˣ) (n b c : ℕ) : K :=
  (∏ r ∈ Finset.range b, ∏ l ∈ Finset.range c, stripWeight n (stripCoord X n r) (r + l)) *
    ∏ l ∈ Finset.range c, stripsWeight X n b (b + l)

theorem rowsDet_snake (X : ℕ → ℕ → ℕ → Kˣ) (L : List (Fin (n + 1) → K)) {b c : ℕ}
    (hlen : L.length + b + c = n + 1)
    (hL : ∀ k, b + c ≤ k → k ≤ n → unitVec K n k ∈ Submodule.span K {x | x ∈ L}) :
    rowsDet (L ++ ((List.range b).map (unitVec K n) ++ (List.range c).map fun l =>
      (snakeTransition X : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n l)) =
        snakeMinor X n b c * rowsDet (L ++ (List.range (b + c)).map (unitVec K n)) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [snakeMinor]
  have h1 : ∀ r ≤ b, stripsDet X L b c 0 =
      (∏ r ∈ Finset.range r, ∏ l ∈ Finset.range c, stripWeight n (stripCoord X n r) (r + l)) *
        stripsDet X L b c r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ih (by omega), Finset.prod_range_succ, mul_assoc,
        stripsDet_step X L (by omega) (by omega) (by omega)]
  have h2 := (h1 b le_rfl).trans (congrArg _ (stripsDet_base X L (by omega) (by omega) hL))
  rw [snakeMinor, mul_assoc, ← h2, stripsDet, snakeTransition_eq_strips]
  simp

end Published2.FlagTriangle
