/-
Annular diagrams of slices put around other slices.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Invariance

/-!
# Gluing lists of slices

A list of slices put into the hole of another one draws the second around the first.

## Main results

* `FurtherNotions.AnnularLink.Drawing.around_around`: the drawing of a list put into a hole.
-/

namespace FurtherNotions.AnnularLink.Drawing

open AnnularTL PlanarAlgebraB

variable {n : ℕ} {X : Drawing n} {w : List HSlice} {N b c t p a i : ℕ}

/-- A curve around slices below the hole moves them by one string. -/
theorem wrap_below (hw : holes w = []) (h : Rows N w b) (hX : N ≤ X.1) :
    wrap (below w X) = below (w.map (Slice.shift 1)) (wrap X) := by
  induction w generalizing N X with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at hw
    obtain ⟨h₁, h₂⟩ := h
    have hs := size_wrap X
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have := size_join (i := X.1 - 2 - q) (X := X) (by omega)
      refine (ih hw.2 h₂ (show N - 2 + 0 ≤ _ by omega)).trans (congrArg (below _) ?_)
      rw [wrap_join (by omega)]
      congr 1
      omega
    · have h₁' : q + 0 ≤ N := h₁
      have := size_add (i := X.1 - q) (X := X) (by omega)
      refine (ih hw.2 h₂ (show N - 0 + 2 ≤ _ by omega)).trans (congrArg (below _) ?_)
      rw [wrap_add (by omega)]
      congr 1
      omega
    · exact absurd hw.1 (by simp [Slice.hole])
    · exact x.elim

/-- A curve on the left of all slices moves them by one string. -/
theorem wrap_around (hX : X.1 = a + a) (hw : holes w = [a]) (h : Rows N w b) :
    wrap (around X N w) = around X (N + 1) (w.map (Slice.shift 1)) := by
  induction w generalizing N with
  | nil => simp [holes] at hw
  | cons g w ih =>
    rw [holes_cons] at hw
    obtain ⟨h₁, h₂⟩ := h
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have hw' : holes w = [a] := by simpa [Slice.hole] using hw
      have hs : (around X (N - 2) w).1 = N - 2 + b := size_around hw' h₂ hX
      have ih' : wrap (around X (N - 2) w) = around X (N - 2 + 1) _ := ih hw' h₂
      show wrap (add q (around X (N - 2) w)) = add (1 + q) (around X (N + 1 - 2) _)
      rw [wrap_add (by omega), ih', Nat.add_comm q 1, show N + 1 - 2 = N - 2 + 1 by omega]
    · have h₁' : q + 0 ≤ N := h₁
      have hw' : holes w = [a] := by simpa [Slice.hole] using hw
      have hs : (around X (N + 2) w).1 = N + 2 + b := size_around hw' h₂ hX
      have ih' : wrap (around X (N + 2) w) = around X (N + 2 + 1) _ := ih hw' h₂
      show wrap (join q (around X (N + 2) w)) = join (1 + q) (around X (N + 1 + 2) _)
      rw [wrap_join (by omega), ih', Nat.add_comm q 1, Nat.add_right_comm]
    · obtain ⟨rfl, hw'⟩ : k = a ∧ holes w = [] := by simpa [Slice.hole] using hw
      have h₁' : q + k ≤ N := h₁
      have hs := size_beside (k := k) (N - q - k) (show k ≤ X.1 by omega)
      have hs' := size_wrap_iterate q (beside k (N - q - k) X)
      show wrap (below w (wrap^[q] (beside k (N - q - k) X))) =
        below _ (wrap^[1 + q] (beside k (N + 1 - (1 + q) - k) X))
      rw [wrap_below hw' h₂ (show N - k + k ≤ _ by omega), Nat.add_comm 1 q,
        Function.iterate_succ_apply', Nat.add_sub_add_right]
    · exact x.elim

/-- A curve on the right of all slices leaves them unchanged. -/
theorem add_around (hX : X.1 = a + a) (hw : holes w = [a]) (h : Rows N w b) :
    add N (around X N w) = around X (N + 1) w := by
  induction w generalizing N with
  | nil => simp [holes] at hw
  | cons g w ih =>
    rw [holes_cons] at hw
    obtain ⟨h₁, h₂⟩ := h
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have hw' : holes w = [a] := by simpa [Slice.hole] using hw
      have hs : (around X (N - 2) w).1 = N - 2 + b := size_around hw' h₂ hX
      have ih' : add (N - 2) (around X (N - 2) w) = around X (N - 2 + 1) w := ih hw' h₂
      show add N (add q (around X (N - 2) w)) = add q (around X (N + 1 - 2) w)
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      rw [Nat.add_sub_cancel] at ih' hs
      rw [Nat.add_sub_cancel, add_add (by omega) (by omega), ih']
      rfl
    · have h₁' : q + 0 ≤ N := h₁
      have hw' : holes w = [a] := by simpa [Slice.hole] using hw
      have hs : (around X (N + 2) w).1 = N + 2 + b := size_around hw' h₂ hX
      have ih' : add (N + 2) (around X (N + 2) w) = around X (N + 2 + 1) w := ih hw' h₂
      show add N (join q (around X (N + 2) w)) = join q (around X (N + 1 + 2) w)
      rw [← join_add_of_ge (by omega) (by omega), ih']
    · obtain ⟨rfl, hw'⟩ : k = a ∧ holes w = [] := by simpa [Slice.hole] using hw
      have h₁' : q + k ≤ N := h₁
      have hs := size_beside (k := k) (N - q - k) (show k ≤ X.1 by omega)
      have hs' := size_wrap_iterate q (beside k (N - q - k) X)
      show add N (below w (wrap^[q] (beside k (N - q - k) X))) =
        below w (wrap^[q] (beside k (N + 1 - q - k) X))
      have h₂' : Rows (N - k + k) w b := h₂
      rw [add_below (t := N) hw' h₂' (by omega) le_rfl,
        show N + 1 - q - k = N - q - k + 1 by omega, beside, wrap_iterate_add q (by omega)]
      congr 2
      omega
    · exact x.elim

/-- More slices below the hole. -/
theorem around_append (hX : X.1 = a + a) (hw : holes w = [a]) (h : Rows N w b) {z : List HSlice}
    (hz : holes z = []) (h' : Rows b z c) :
    around X N (w ++ z) = below z (around X N w) := by
  induction w generalizing N with
  | nil => simp [holes] at hw
  | cons g w ih =>
    rw [holes_cons] at hw
    obtain ⟨h₁, h₂⟩ := h
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have hw' : holes w = [a] := by simpa [Slice.hole] using hw
      have hs : (around X (N - 2) w).1 = N - 2 + b := size_around hw' h₂ hX
      have ih' : around X (N - 2) (w ++ z) = below z (around X (N - 2) w) := ih hw' h₂
      exact (congrArg (add q) ih').trans (add_below hz h' hs (by omega))
    · have h₁' : q + 0 ≤ N := h₁
      have hw' : holes w = [a] := by simpa [Slice.hole] using hw
      have hs : (around X (N + 2) w).1 = N + 2 + b := size_around hw' h₂ hX
      have ih' : around X (N + 2) (w ++ z) = below z (around X (N + 2) w) := ih hw' h₂
      exact (congrArg (join q) ih').trans (join_below hz h' hs (by omega))
    · exact below_append w z _
    · exact x.elim

/-- The slices of a list still fit with more strings on both sides. -/
theorem rows_shift (h : Rows N w b) (i r : ℕ) :
    Rows (N + r + i) (w.map (Slice.shift i)) (b + r + i) := by
  induction w generalizing N with
  | nil =>
    obtain rfl : N = b := h
    rfl
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := h
    rw [List.map_cons]
    refine ⟨by rw [Slice.pos_shift, Slice.top_shift]; omega, ?_⟩
    rw [Slice.top_shift, Slice.bot_shift,
      show N + r + i - g.top + g.bot = N - g.top + g.bot + r + i by omega]
    exact ih h₂

/-- Slices moved twice. -/
theorem map_shift_shift (w : List HSlice) (i j : ℕ) :
    (w.map (Slice.shift i)).map (Slice.shift j) = w.map (Slice.shift (i + j)) := by
  rw [List.map_map]
  refine List.map_congr_left fun g _ => ?_
  obtain ⟨q, κ⟩ := g
  exact Prod.ext (by simp only [Function.comp, Slice.shift]; omega) rfl

/-- Slices moved by no string. -/
theorem map_shift_zero (w : List HSlice) : w.map (Slice.shift 0) = w := by
  refine (List.map_congr_left fun g _ => ?_).trans (List.map_id w)
  obtain ⟨q, κ⟩ := g
  exact Prod.ext (Nat.zero_add q) rfl

/-- Moving slices keeps the holes. -/
theorem holes_map_shift (w : List HSlice) (i : ℕ) : holes (w.map (Slice.shift i)) = holes w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, holes_cons, holes_cons, ih]
    rcases g with ⟨q, e | ⟨k, _ | x⟩⟩ <;> rfl

/-- Curves on the right of all slices. -/
theorem beside_around (hX : X.1 = a + a) (hw : holes w = [a]) (h : Rows b w b) (r : ℕ) :
    beside b r (around X b w) = around X (b + r) w := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [beside, ih]
    exact add_around hX hw (map_shift_zero w ▸ rows_shift h 0 r)

/-- Curves on the left of all slices. -/
theorem wrap_iterate_around (hX : X.1 = a + a) (hw : holes w = [a]) (h : Rows N w b) (i : ℕ) :
    wrap^[i] (around X N w) = around X (N + i) (w.map (Slice.shift i)) := by
  induction i with
  | zero => rw [map_shift_zero]; rfl
  | succ i ih =>
    have h' : Rows (N + i) (w.map (Slice.shift i)) (b + i) := rows_shift h i 0
    rw [Function.iterate_succ_apply', ih, wrap_around hX ((holes_map_shift w i).trans hw) h',
      map_shift_shift]
    rfl

/-- Slices put around slices that are put around a diagram. -/
theorem around_around (hX : X.1 = a + a) (hw : holes w = [a]) (h : Rows b w b) {z : List HSlice}
    (hz : holes z = []) (p : List (ℕ × Bool))
    (h' : Rows N (plainWord p ++ (i, Sum.inr ⟨b, none⟩) :: z) c) :
    around (around X b w) N (plainWord p ++ (i, Sum.inr ⟨b, none⟩) :: z) =
      around X N (plainWord p ++ (w.map (Slice.shift i) ++ z)) := by
  induction p generalizing N with
  | nil =>
    obtain ⟨h₁, h₂⟩ := h'
    have h₁' : i + b ≤ N := h₁
    have h₂' : Rows (N - b + b) z c := h₂
    obtain ⟨r, rfl⟩ : ∃ r, N = b + r + i := ⟨N - i - b, by omega⟩
    rw [Nat.sub_add_cancel (by omega)] at h₂'
    show below z (wrap^[i] (beside b (b + r + i - i - b) (around X b w))) =
      around X (b + r + i) (w.map (Slice.shift i) ++ z)
    have hr : Rows (b + r) w (b + r) := map_shift_zero w ▸ rows_shift h 0 r
    rw [around_append hX ((holes_map_shift w i).trans hw) (rows_shift h i r) hz h₂',
      show b + r + i - i - b = r by omega, beside_around hX hw h, wrap_iterate_around hX hw hr]
  | cons g p ih =>
    obtain ⟨h₁, h₂⟩ := h'
    rcases g with ⟨q, _ | _⟩
    · exact congrArg (add q) (ih h₂)
    · exact congrArg (join q) (ih h₂)

end FurtherNotions.AnnularLink.Drawing
