/-
Empty rectangles of a toroidal grid in terms of their initial state and their two columns.
-/
import Canon.Lemmas.Grid.RectPair

/-!
# Empty rectangles by columns

An empty rectangle `r : Grid.EmptyRectB n` is determined by its initial state `r.src` and the
vertical circles `r.rect.left`, `r.rect.right` of its left and right sides: its lower and upper
sides are then on `r.src r.rect.left` and `r.src r.rect.right`, and its final state is
`r.src * Equiv.swap r.rect.left r.rect.right`. Conversely `Grid.EmptyRectB.ofCols` builds the empty
rectangle with a given initial state and given columns.
-/

namespace Grid

variable {n : ℕ}

namespace EmptyRectB

/-- The lower side of an empty rectangle lies on the row of the point of the initial state on its
left side. -/
theorem bottom_eq (r : EmptyRectB n) : r.rect.bottom = r.src r.rect.left :=
  r.src_left.symm

/-- The upper side of an empty rectangle lies on the row of the point of the initial state on its
right side. -/
theorem top_eq (r : EmptyRectB n) : r.rect.top = r.src r.rect.right :=
  r.src_right.symm

/-- The final state of an empty rectangle is its initial state with the two points on its vertical
sides exchanged. -/
theorem tgt_eq (r : EmptyRectB n) : r.tgt = r.src * Equiv.swap r.rect.left r.rect.right := by
  refine Equiv.ext fun i => ?_
  by_cases h1 : i = r.rect.left
  · rw [h1, mul_swap_apply_left, r.tgt_left, r.src_right]
  by_cases h2 : i = r.rect.right
  · rw [h2, mul_swap_apply_right, r.tgt_right, r.src_left]
  · rw [mul_swap_apply_of_ne _ h1 h2, r.agree i h1 h2]

/-- The final state of an empty rectangle differs from its initial state. -/
theorem tgt_ne_src (r : EmptyRectB n) : r.tgt ≠ r.src := by
  intro h
  have h1 := DFunLike.congr_fun h r.rect.left
  rw [r.tgt_left, r.src_left] at h1
  exact r.rect.bottom_ne_top h1.symm

/-- The emptiness of an empty rectangle, by columns. -/
theorem emptyAt (r : EmptyRectB n) : EmptyAt r.src r.rect.left r.rect.right := by
  intro i hi
  rw [r.src_left, r.src_right]
  exact r.empty i hi

/-- The empty rectangle with initial state `x`, left side on the vertical circle `a` and right
side on `b`. -/
def ofCols (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) (h : EmptyAt x a b) :
    EmptyRectB n where
  src := x
  tgt := x * Equiv.swap a b
  rect := ⟨a, b, x a, x b, hab, fun e => hab (x.injective e)⟩
  src_left := rfl
  src_right := rfl
  tgt_left := mul_swap_apply_left x a b
  tgt_right := mul_swap_apply_right x a b
  agree := fun _ h1 h2 => mul_swap_apply_of_ne x h1 h2
  empty := h

/-- Two empty rectangles with the same initial state and the same vertical sides are equal. -/
theorem ext_cols {r r' : EmptyRectB n} (hs : r.src = r'.src) (hl : r.rect.left = r'.rect.left)
    (hr : r.rect.right = r'.rect.right) : r = r' := by
  have ht : r.tgt = r'.tgt := by rw [tgt_eq, tgt_eq, hs, hl, hr]
  have hb : r.rect.bottom = r'.rect.bottom := by rw [bottom_eq, bottom_eq, hs, hl]
  have hp : r.rect.top = r'.rect.top := by rw [top_eq, top_eq, hs, hr]
  obtain ⟨s, t, ⟨l, rr, bo, tp, _, _⟩, _, _, _, _, _, _⟩ := r
  obtain ⟨s', t', ⟨l', rr', bo', tp', _, _⟩, _, _, _, _, _, _⟩ := r'
  simp only at hs hl hr ht hb hp
  subst hs hl hr ht hb hp
  rfl

/-- An empty rectangle is the one built from its initial state and its two columns. -/
theorem ofCols_eq (r : EmptyRectB n) :
    ofCols r.src r.rect.left r.rect.right r.rect.left_ne_right r.emptyAt = r :=
  ext_cols rfl rfl rfl

/-- The 2-chain of the empty rectangle that starts at `x` with columns `a`, `b`. -/
theorem chain_ofCols (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) (h : EmptyAt x a b)
    (p : Fin n × Fin n) :
    (ofCols x a b hab h).rect.chain p =
      if InArc a b p.1 ∧ InArc (x a) (x b) p.2 then 1 else 0 :=
  rfl

end EmptyRectB

end Grid
