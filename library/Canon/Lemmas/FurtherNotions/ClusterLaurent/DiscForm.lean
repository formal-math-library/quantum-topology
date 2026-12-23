import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck

/-!
# The form of the `D_n`-quiver between paths and mutable vertices

The mutable vertices of the `D_n`-quiver are those with `0 < x`. The form of an initial piece of a
path with a mutable vertex `m` is `-2` if the piece ends just before `m` or at `m`, and otherwise it
is even and nonnegative; it vanishes for whole paths.

## Main results

* `form_piece_pathVertex`: a vertex of the path.
* `form_piece_vertex_nonneg`: a vertex off the path.
* `discMatrix_even`: the entries in the column of a mutable vertex are even.
-/

open Skein Cluster QuantumGroup.ClusterRealisation

namespace FurtherNotions.ClusterLaurent

variable {n : ℕ}

/-- The form with a vertex of a path is the difference of the forms with two pieces of the path. -/
theorem form_single_pathVertex (a : DiscVertex n → ℤ) (s : Bool) (i : Fin n) {l : ℕ}
    (hl : l < 2 * i + 3) :
    quiverForm (discMatrix n) a (Pi.single (pathVertex s i ⟨l, hl⟩) 1) =
      quiverForm (discMatrix n) a (pathExponent s i (l + 1)) -
        quiverForm (discMatrix n) a (pathExponent s i l) := by
  rw [pathExponent_succ s i hl, map_add, add_sub_cancel_left]

/-- The form between two pieces of one path. -/
theorem form_pieces (s : Bool) (i : Fin n) {J J' : ℕ} (hJ : J ≤ 2 * i + 2) (hJ' : J' ≤ 2 * i + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1)) (pathExponent s i (J' + 1)) =
      if J < J' then -2 else if J' < J then 2 else 0 := by
  split_ifs with h h'
  · exact form_pathExponent_self s i h hJ'
  · rw [form_discMatrix_swap, form_pathExponent_self s i h' hJ, neg_neg]
  · obtain rfl : J = J' := by omega
    have := form_discMatrix_swap (pathExponent s i (J + 1)) (pathExponent s i (J + 1))
    omega

/-- The form of a piece of a path with a vertex in the interior of the path. -/
theorem form_piece_pathVertex (s : Bool) (i : Fin n) {J l : ℕ} (hJ : J ≤ 2 * i + 2) (hl0 : 0 < l)
    (hl : l < 2 * i + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1))
        (Pi.single (pathVertex s i ⟨l, by omega⟩) 1) = if J + 1 = l ∨ J = l then -2 else 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, l = r + 1 := ⟨l - 1, by omega⟩
  rw [form_single_pathVertex, form_pieces s i hJ (by omega), form_pieces s i hJ (by omega)]
  split_ifs <;> omega

/-- The vertex `m` on the path that runs through its triangle. -/
theorem eq_pathVertex (m : DiscVertex n) :
    ∃ (i : Fin n) (h : m.point.x < 2 * i + 3), (i : ℕ) + m.point.y = n ∧
      m = pathVertex m.side i ⟨m.point.x, h⟩ := by
  have := m.point.sum_eq
  have := m.point.y_lt
  have := m.pos
  refine ⟨⟨n - m.point.y, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
  unfold pathVertex
  rw [dif_pos (by dsimp only; omega)]
  ext <;> dsimp only <;> omega

/-- The form of a piece of a path with a mutable vertex off the path is even and nonnegative, and
vanishes for the whole path. -/
theorem form_piece_vertex_nonneg (s : Bool) (i : Fin n) {J : ℕ} (hJ : J ≤ 2 * i + 2)
    {m : DiscVertex n} (hm : 0 < m.point.x) (hoff : ∀ l, pathVertex s i l ≠ m) :
    (∃ c : ℕ, quiverForm (discMatrix n) (pathExponent s i (J + 1)) (Pi.single m 1) = 2 * c) ∧
      (J = 2 * i + 2 →
        quiverForm (discMatrix n) (pathExponent s i (J + 1)) (Pi.single m 1) = 0) := by
  obtain ⟨i', hx, hi', hm'⟩ := eq_pathVertex m
  have hsum := m.point.sum_eq
  generalize hG : quiverForm (discMatrix n) (pathExponent s i (J + 1)) (Pi.single m 1) = G
  suffices h : 0 ≤ G ∧ G % 2 = 0 ∧ (J = 2 * i + 2 → G = 0) from
    ⟨⟨(G / 2).toNat, by omega⟩, h.2.2⟩
  obtain ⟨r, hr⟩ : ∃ r, m.point.x = r + 1 := ⟨m.point.x - 1, by omega⟩
  have hG' := form_single_pathVertex (pathExponent s i (J + 1)) m.side i' hx
  rw [← hm', hG] at hG'
  rw [hr] at hG'
  by_cases hs : m.side = s
  · rw [hs] at hG' hm'
    have hii : i' ≠ i := by
      rintro rfl
      exact hoff _ hm'.symm
    have hii' : (i' : ℕ) ≠ i := fun h => hii (Fin.ext h)
    rcases (show (i : ℕ) = i' + 1 ∨ (i' : ℕ) = i + 1 ∨ (i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i by
      omega) with h | h | h | h
    · rw [form_pathExponent_succ s i' i h (by omega) hJ,
        form_pathExponent_succ s i' i h (by omega) hJ] at hG'
      split_ifs at hG' <;> omega
    · rw [form_discMatrix_swap, form_discMatrix_swap (pathExponent s i' (r + 1)),
        form_pathExponent_succ s i i' h hJ (by omega),
        form_pathExponent_succ s i i' h hJ (by omega)] at hG'
      split_ifs at hG' <;> omega
    · rw [form_pathExponent_far s i i' (Or.inl h) hJ (by omega),
        form_pathExponent_far s i i' (Or.inl h) hJ (by omega)] at hG'
      omega
    · rw [form_pathExponent_far s i i' (Or.inr h) hJ (by omega),
        form_pathExponent_far s i i' (Or.inr h) hJ (by omega)] at hG'
      omega
  · have hs' : m.side = !s := Bool.eq_not_iff.2 hs
    rw [hs', form_pathExponent_cross s i i' hJ (by omega),
      form_pathExponent_cross s i i' hJ (by omega)] at hG'
    have hoff' : ¬ ((i : ℕ) + i' + 1 = n + m.point.x) := by
      intro h
      refine hoff ⟨n - i' + i + 1, by omega⟩ ?_
      unfold pathVertex
      rw [dif_neg (by dsimp only; omega)]
      ext
      · simp [hs']
      all_goals dsimp only; omega
    clear hoff hs hs' hm' hx
    generalize m.point.y = y at *
    generalize m.point.z = z at *
    generalize m.point.x = x at *
    have := i.isLt
    have := i'.isLt
    rcases (show (i : ℕ) + i' + 2 < n ∨ (i : ℕ) + i' + 2 = n ∨ (i : ℕ) + i' + 1 = n ∨
        (i : ℕ) + i' = n ∨ n < (i : ℕ) + i' by omega) with h | h | h | h | h
    · simp (disch := omega) only [if_neg] at hG'
      omega
    · simp (disch := omega) only [if_pos, if_neg] at hG'
      omega
    · simp (disch := omega) only [if_pos, if_neg] at hG'
      omega
    · simp (disch := omega) only [if_pos, if_neg] at hG'
      omega
    · simp only [show ¬ (i : ℕ) + i' + 2 = n by omega, show ¬ (i : ℕ) + i' + 1 = n by omega,
        show n < (i : ℕ) + i' + 1 by omega, show ¬ (i : ℕ) + i' = n by omega, if_true, if_false,
        false_and, add_zero, sub_zero,
        show ¬ (J + n = (i : ℕ) + i' + 1 ∧ r + i + 1 = i' + 1 + n) by omega,
        show ¬ (r + 1 + n = (i : ℕ) + i' + 1 ∧ J + i' + 1 = i + 1 + n) by omega,
        show ¬ (J + n = (i : ℕ) + i' ∧ r + 1 + i = i' + 1 + n) by omega,
        show ¬ (J + n = (i : ℕ) + i' ∧ r + i = i' + 1 + n) by omega,
        show ¬ (r + n = (i : ℕ) + i' ∧ J + i' = i + 1 + n) by omega] at hG'
      omega

/-- A mutable vertex of a path lies in its interior. -/
theorem pos_of_pathVertex {s : Bool} {i : Fin n} {l : Fin (2 * (i : ℕ) + 3)}
    (h : 0 < (pathVertex s i l).point.x) : 0 < (l : ℕ) ∧ (l : ℕ) < 2 * i + 2 := by
  unfold pathVertex at h
  split_ifs at h <;> dsimp only at h <;> omega

/-- The form of a piece of a path with a mutable vertex is even. -/
theorem form_piece_vertex_even (s : Bool) (i : Fin n) {J : ℕ} (hJ : J ≤ 2 * i + 3)
    {m : DiscVertex n} (hm : 0 < m.point.x) :
    (2 : ℤ) ∣ quiverForm (discMatrix n) (pathExponent s i J) (Pi.single m 1) := by
  rcases J with _ | J
  · rw [pathExponent_zero, map_zero, AddMonoidHom.zero_apply]
    exact dvd_zero _
  by_cases hoff : ∀ l, pathVertex s i l ≠ m
  · obtain ⟨c, hc⟩ := (form_piece_vertex_nonneg s i (J := J) (by omega) hm hoff).1
    exact ⟨c, hc⟩
  · push Not at hoff
    obtain ⟨l, rfl⟩ := hoff
    rw [form_piece_pathVertex s i (J := J) (l := l) (by omega) (pos_of_pathVertex hm).1
      (pos_of_pathVertex hm).2]
    split_ifs <;> norm_num

/-- The entries of the doubled exchange matrix in the column of a mutable vertex are even. -/
theorem discMatrix_even (a : DiscVertex n) {m : DiscVertex n} (hm : 0 < m.point.x) :
    (2 : ℤ) ∣ discMatrix n a m := by
  obtain ⟨i, h, -, ha⟩ := eq_pathVertex a
  have hform : quiverForm (discMatrix n) (Pi.single a 1) (Pi.single m 1) = discMatrix n a m := by
    simp [quiverForm_apply, Pi.single_apply]
  have hsub : (Pi.single a 1 : DiscVertex n → ℤ) =
      pathExponent a.side i (a.point.x + 1) - pathExponent a.side i a.point.x := by
    rw [pathExponent_succ a.side i h, add_sub_cancel_left, ← ha]
  rw [← hform, hsub, map_sub, AddMonoidHom.sub_apply]
  exact dvd_sub (form_piece_vertex_even _ i (by omega) hm)
    (form_piece_vertex_even _ i (by omega) hm)

end FurtherNotions.ClusterLaurent
