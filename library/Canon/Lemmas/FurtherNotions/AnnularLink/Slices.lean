/-
The annular diagram that a list of slices with one hole draws.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Drawing
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction

/-!
# Annular diagrams from slices

The slices of an annular Temperley–Lieb tangle, read from the hole outwards, draw an annular
diagram. The outer points are numbered along the upper edge from the left, then along the lower edge
from the right.

## Main definitions

* `FurtherNotions.AnnularLink.Rows N w b`: the slices fit between edges with `N` and `b` points.
* `FurtherNotions.AnnularLink.Drawing.around X N w`: the slices drawn around a diagram in the hole.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB

variable {n : ℕ}

/-- A slice of an annular Temperley–Lieb tangle: a cup, a cap or the hole. -/
abbrev HSlice : Type :=
  Slice (Holed fun _ => Empty)

/-- The slices of a list fit one below the other, whatever the shadings. -/
def Rows : ℕ → List HSlice → ℕ → Prop
  | N, [], b => N = b
  | N, g :: w, b => g.pos + g.top ≤ N ∧ Rows (N - g.top + g.bot) w b

/-- Valid lists of slices fit. -/
theorem rows_of_valid {s : Bool} {N b : ℕ} {w : List HSlice} (h : Valid s N w b) :
    Rows N w b := by
  induction w generalizing N with
  | nil => exact h
  | cons g w ih => exact ⟨h.1.pos_add_top_le, ih h.2⟩

namespace Drawing

/-- Curves beside the outer point numbered `k`, each around the one before. -/
def beside (k : ℕ) : ℕ → Drawing n → Drawing n
  | 0, X => X
  | r + 1, X => add (k + r) (beside k r X)

/-- The slices below the hole drawn around a diagram. The lower edge carries the last outer
points, the leftmost one being the very last. -/
def below : List HSlice → Drawing n → Drawing n
  | [], X => X
  | (p, Sum.inl false) :: w, X => below w (join (X.1 - 2 - p) X)
  | (p, Sum.inl true) :: w, X => below w (add (X.1 - p) X)
  | (_, Sum.inr _) :: w, X => below w X

/-- The slices of an annular tangle drawn around a diagram that is put into the hole. -/
def around (X : Drawing n) : ℕ → List HSlice → Drawing n
  | _, [] => X
  | N, (p, Sum.inl false) :: w => add p (around X (N - 2) w)
  | N, (p, Sum.inl true) :: w => join p (around X (N + 2) w)
  | N, (p, Sum.inr x) :: w => below w (wrap^[p] (beside x.1 (N - p - x.1) X))

variable {X : Drawing n} {w : List HSlice} {N b t p a : ℕ}

/-- Each curve beside the hole adds two points. -/
theorem size_beside {k : ℕ} (r : ℕ) (h : k ≤ X.1) : (beside k r X).1 = X.1 + 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [beside, size_add (by omega), ih]; omega

/-- Each curve across the cut adds two points. -/
theorem size_wrap_iterate (p : ℕ) (X : Drawing n) : (wrap^[p] X).1 = X.1 + 2 * p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', size_wrap, ih]; omega

/-- The number of outer points after the slices below the hole. -/
theorem size_below (hw : holes w = []) (h : Rows N w b) (hX : X.1 = t + N) :
    (below w X).1 = t + b := by
  induction w generalizing N X with
  | nil => exact hX.trans (congrArg _ h)
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at hw
    obtain ⟨h₁, h₂⟩ := h
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      refine ih hw.2 h₂ ?_
      have := size_join (i := X.1 - 2 - q) (X := X) (by omega)
      show _ = t + (N - 2 + 0)
      omega
    · have h₁' : q + 0 ≤ N := h₁
      refine ih hw.2 h₂ ?_
      rw [size_add (by omega)]
      show _ = t + (N - 0 + 2)
      omega
    · exact absurd hw.1 (by simp [Slice.hole])
    · exact x.elim

/-- Curves at the upper edge can be drawn before or after the slices below the hole. -/
theorem add_below (hw : holes w = []) (h : Rows N w b) (hX : X.1 = t + N) (hp : p ≤ t) :
    add p (below w X) = below w (add p X) := by
  induction w generalizing N X with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at hw
    obtain ⟨h₁, h₂⟩ := h
    have hs : (add p X).1 = X.1 + 2 := size_add (by omega)
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have := size_join (i := X.1 - 2 - q) (X := X) (by omega)
      refine (ih hw.2 h₂ (show _ = t + (N - 2 + 0) by omega)).trans ?_
      rw [← join_add_of_le (by omega) (by omega), below, hs]
      congr 2
      omega
    · have h₁' : q + 0 ≤ N := h₁
      have := size_add (i := X.1 - q) (X := X) (by omega)
      refine (ih hw.2 h₂ (show _ = t + (N - 0 + 2) by omega)).trans ?_
      rw [← add_add (by omega) (by omega), below, hs]
      congr 2
      omega
    · exact absurd hw.1 (by simp [Slice.hole])
    · exact x.elim

/-- Points of the upper edge can be joined before or after the slices below the hole. -/
theorem join_below (hw : holes w = []) (h : Rows N w b) (hX : X.1 = t + N) (hp : p + 2 ≤ t) :
    join p (below w X) = below w (join p X) := by
  induction w generalizing N X with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at hw
    obtain ⟨h₁, h₂⟩ := h
    have hs : (join p X).1 + 2 = X.1 := size_join (by omega)
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have := size_join (i := X.1 - 2 - q) (X := X) (by omega)
      refine (ih hw.2 h₂ (show _ = t + (N - 2 + 0) by omega)).trans ?_
      obtain ⟨j, hj⟩ : ∃ j, X.1 - 2 - q = j + 2 := ⟨X.1 - 4 - q, by omega⟩
      rw [hj, join_join (by omega) (by omega), below]
      congr 2
      omega
    · have h₁' : q + 0 ≤ N := h₁
      have := size_add (i := X.1 - q) (X := X) (by omega)
      refine (ih hw.2 h₂ (show _ = t + (N - 0 + 2) by omega)).trans ?_
      obtain ⟨j, hj⟩ : ∃ j, X.1 - q = j + 2 := ⟨X.1 - 2 - q, by omega⟩
      rw [hj, join_add_of_ge (by omega) (by omega), below]
      congr 2
      omega
    · exact absurd hw.1 (by simp [Slice.hole])
    · exact x.elim

/-- The outer points are those of the upper and of the lower edge. -/
theorem size_around (hw : holes w = [a]) (h : Rows N w b) (hX : X.1 = a + a) :
    (around X N w).1 = N + b := by
  induction w generalizing N with
  | nil => simp [holes] at hw
  | cons g w ih =>
    rw [holes_cons] at hw
    obtain ⟨h₁, h₂⟩ := h
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · have h₁' : q + 2 ≤ N := h₁
      have := ih (by simpa [Slice.hole] using hw) h₂
      rw [around, size_add (by simp [Slice.top, Slice.bot] at this; omega)]
      simp [Slice.top, Slice.bot] at this
      omega
    · have h₁' : q + 0 ≤ N := h₁
      have := ih (by simpa [Slice.hole] using hw) h₂
      simp [Slice.top, Slice.bot] at this
      have := size_join (i := q) (X := around X (N + 2) w) (by omega)
      rw [around]
      omega
    · obtain ⟨rfl, hw'⟩ : k = a ∧ holes w = [] := by simpa [Slice.hole] using hw
      have h₁' : q + k ≤ N := h₁
      refine size_below hw' h₂ ?_
      show (wrap^[q] (beside k (N - q - k) X)).1 = N + (N - k + k)
      rw [size_wrap_iterate, size_beside _ (by omega)]
      omega
    · exact x.elim

end Drawing

end FurtherNotions.AnnularLink
