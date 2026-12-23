/-
Bridge between the two descriptions of rectangles on the toroidal grid: `Grid.Rectangle`,
`Grid.EmptyRect` of `Canon/Topology/Knot/Grid/Grading.lean` and `Grid.RectB`, `Grid.EmptyRectB`
of `Canon/Grid/Rect.lean`.
-/
import Canon.Topology.Knot.Grid.Grading
import Canon.Grid.Diagram
import Canon.Grid.Rect

/-!
# Rectangles on the toroidal grid: the two descriptions agree

A rectangle is recorded in both files by its four bounding circles.  The first file describes
the squares that it covers through differences in `Fin n`, the second through cyclic intervals.
This file proves that the two descriptions give the same squares, the same interior points, and
that the empty rectangles from a state `x` to a state `y` of the first file correspond one to
one to the empty rectangles of the second file with source `x` and target `y`.
-/

namespace Grid

namespace Legacy

variable {n : ℕ}

/-- The grid diagram of `Canon/Grid/Diagram.lean` with the same decorations. -/
def toDiagram (G : GridDiagram n) : Grid.Diagram n := ⟨G.O, G.X, G.ne⟩

/-- The rectangle of `Canon/Grid/Rect.lean` with the same four bounding circles. -/
def toRectB (r : Grid.Rectangle n) : Grid.RectB n :=
  ⟨r.left, r.right, r.bottom, r.top, r.left_ne_right, r.bottom_ne_top⟩

/-- The rectangle of `Canon/Topology/Knot/Grid/Grading.lean` with the same four bounding
circles. -/
def ofRectB (r : Grid.RectB n) : Grid.Rectangle n :=
  ⟨r.left, r.right, r.bottom, r.top, r.left_ne_right, r.bottom_ne_top⟩

/-- The map `ofRectB` is a left inverse of `toRectB`. -/
@[simp] theorem ofRectB_toRectB (r : Grid.Rectangle n) : ofRectB (toRectB r) = r := rfl

/-- The map `toRectB` is a left inverse of `ofRectB`. -/
@[simp] theorem toRectB_ofRectB (r : Grid.RectB n) : toRectB (ofRectB r) = r := rfl

/-- The index `i` lies on the half-open cyclic interval from `a` to `b` exactly when the cyclic
distance from `a` to `i` is less than the cyclic distance from `a` to `b`. -/
theorem val_sub_lt_iff_inArc (a b i : Fin n) :
    (i - a).val < (b - a).val ↔ InArc a b i := by
  unfold InArc
  rcases le_or_gt a i with hai | hai <;> rcases le_or_gt a b with hab | hab
  · rw [Fin.coe_sub_iff_le.2 hai, Fin.coe_sub_iff_le.2 hab]
    have h1 : (a : ℕ) ≤ i := hai
    have h2 : (a : ℕ) ≤ b := hab
    constructor
    · intro h
      exact Or.inl ⟨hai, Fin.lt_def.2 (by omega)⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · have : (i : ℕ) < b := h
        omega
      · exact absurd hab (not_le.2 h)
  · rw [Fin.coe_sub_iff_le.2 hai, Fin.coe_sub_iff_lt.2 hab]
    have h1 : (a : ℕ) ≤ i := hai
    have h2 : (b : ℕ) < a := hab
    have h3 := i.isLt
    exact ⟨fun _ => Or.inr ⟨hab, Or.inl hai⟩, fun _ => by omega⟩
  · rw [Fin.coe_sub_iff_lt.2 hai, Fin.coe_sub_iff_le.2 hab]
    have h1 : (i : ℕ) < a := hai
    have h2 : (a : ℕ) ≤ b := hab
    have h3 := b.isLt
    constructor
    · intro h
      omega
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd hai (not_lt.2 h)
      · exact absurd hab (not_le.2 h)
  · rw [Fin.coe_sub_iff_lt.2 hai, Fin.coe_sub_iff_lt.2 hab]
    have h1 : (i : ℕ) < a := hai
    have h2 : (b : ℕ) < a := hab
    constructor
    · intro h
      exact Or.inr ⟨hab, Or.inr (Fin.lt_def.2 (by omega))⟩
    · rintro (⟨h, -⟩ | ⟨-, h | h⟩)
      · exact absurd hai (not_lt.2 h)
      · exact absurd hai (not_lt.2 h)
      · have : (i : ℕ) < b := h
        omega

/-- The index `i` lies strictly inside the cyclic interval from `a` to `b` exactly when the
cyclic distance from `a` to `i` is positive and less than the cyclic distance from `a` to `b`. -/
theorem val_sub_pos_lt_iff_inOpenArc (a b i : Fin n) :
    (0 < (i - a).val ∧ (i - a).val < (b - a).val) ↔ InOpenArc a b i := by
  rw [val_sub_lt_iff_inArc]
  have h0 : 0 < (i - a).val ↔ i ≠ a := by
    rcases le_or_gt a i with hai | hai
    · rw [Fin.coe_sub_iff_le.2 hai]
      have h1 : (a : ℕ) ≤ i := hai
      constructor
      · intro h hia
        subst hia
        omega
      · intro h
        have : (i : ℕ) ≠ a := fun h' => h (Fin.ext h')
        omega
    · rw [Fin.coe_sub_iff_lt.2 hai]
      have h1 : (i : ℕ) < a := hai
      have h2 := a.isLt
      exact ⟨fun _ => hai.ne, fun _ => by omega⟩
  rw [h0]
  unfold InArc InOpenArc
  constructor
  · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩⟩
    · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
    · exact Or.inr ⟨h1, Or.inl (lt_of_le_of_ne h2 (Ne.symm hne))⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
    · exact ⟨h1.ne', Or.inl ⟨h1.le, h2⟩⟩
    · exact ⟨h2.ne', Or.inr ⟨h1, Or.inl h2.le⟩⟩
    · exact ⟨(h2.trans h1).ne, Or.inr ⟨h1, Or.inr h2⟩⟩

/-- The squares covered by a rectangle, in terms of cyclic intervals. -/
theorem mem_squares_iff (r : Grid.Rectangle n) (p : Fin n × Fin n) :
    p ∈ r.squares ↔ InArc r.left r.right p.1 ∧ InArc r.bottom r.top p.2 := by
  unfold Rectangle.squares
  rw [Finset.mem_filter, val_sub_lt_iff_inArc, val_sub_lt_iff_inArc]
  simp

/-- The 2-chain of the rectangle with the same bounding circles is the indicator of the squares
covered. -/
theorem chain_toRectB (r : Grid.Rectangle n) (p : Fin n × Fin n) :
    (toRectB r).chain p = if p ∈ r.squares then 1 else 0 := by
  unfold RectB.chain
  simp only [mem_squares_iff]
  rfl

/-- The interior points of a rectangle, in terms of open cyclic intervals. -/
theorem isInterior_iff (r : Grid.Rectangle n) (i j : Fin n) :
    r.IsInterior i j ↔ InOpenArc r.left r.right i ∧ InOpenArc r.bottom r.top j := by
  unfold Rectangle.IsInterior
  rw [← val_sub_pos_lt_iff_inOpenArc, ← val_sub_pos_lt_iff_inOpenArc]
  tauto

/-- The empty rectangle of `Canon/Grid/Rect.lean` given by an empty rectangle from `x` to `y`:
the same bounding circles, with source `x` and target `y`. -/
def toEmptyRectB {x y : Equiv.Perm (Fin n)} (r : Grid.EmptyRect x y) : Grid.EmptyRectB n where
  src := x
  tgt := y
  rect := toRectB r.1
  src_left := r.2.1.1
  src_right := r.2.1.2.1
  tgt_left := r.2.1.2.2.1
  tgt_right := r.2.1.2.2.2.1
  agree := fun i h1 h2 => (r.2.1.2.2.2.2 i h1 h2).symm
  empty := fun i hi hj => r.2.2 i ((isInterior_iff r.1 i (x i)).2 ⟨hi, hj⟩)

/-- The source of the empty rectangle `toEmptyRectB r` is the state `x`. -/
@[simp] theorem toEmptyRectB_src {x y : Equiv.Perm (Fin n)} (r : Grid.EmptyRect x y) :
    (toEmptyRectB r).src = x := rfl

/-- The target of the empty rectangle `toEmptyRectB r` is the state `y`. -/
@[simp] theorem toEmptyRectB_tgt {x y : Equiv.Perm (Fin n)} (r : Grid.EmptyRect x y) :
    (toEmptyRectB r).tgt = y := rfl

/-- The rectangle of `toEmptyRectB r` is the image under `toRectB` of the rectangle of `r`. -/
@[simp] theorem toEmptyRectB_rect {x y : Equiv.Perm (Fin n)} (r : Grid.EmptyRect x y) :
    (toEmptyRectB r).rect = toRectB r.1 := rfl

/-- The empty rectangle from its source to its target, in the sense of
`Canon/Topology/Knot/Grid/Grading.lean`, given by an empty rectangle of `Canon/Grid/Rect.lean`. -/
def ofEmptyRectB (r : Grid.EmptyRectB n) : Grid.EmptyRect r.src r.tgt :=
  ⟨ofRectB r.rect, ⟨r.src_left, r.src_right, r.tgt_left, r.tgt_right,
      fun c h1 h2 => (r.agree c h1 h2).symm⟩,
    fun c hc => r.empty c ((isInterior_iff (ofRectB r.rect) c (r.src c)).1 hc).1
      ((isInterior_iff (ofRectB r.rect) c (r.src c)).1 hc).2⟩

/-- The empty rectangles from `x` to `y` of `Canon/Topology/Knot/Grid/Grading.lean` correspond
one to one to the empty rectangles of `Canon/Grid/Rect.lean` with source `x` and target `y`,
a rectangle going to the rectangle with the same four bounding circles. -/
def emptyRectEquiv (x y : Equiv.Perm (Fin n)) :
    Grid.EmptyRect x y ≃ {r : Grid.EmptyRectB n // r.src = x ∧ r.tgt = y} where
  toFun r := ⟨toEmptyRectB r, rfl, rfl⟩
  invFun r := ⟨ofRectB r.1.rect, by
    have h : (ofRectB r.1.rect).Connects r.1.src r.1.tgt ∧ (ofRectB r.1.rect).IsEmptyFor r.1.src :=
      (ofEmptyRectB r.1).2
    rw [r.2.1, r.2.2] at h
    exact h⟩
  left_inv r := Subtype.ext rfl
  right_inv r := by
    obtain ⟨⟨s, t, rc, h1, h2, h3, h4, h5, h6⟩, hs, ht⟩ := r
    simp only at hs ht
    subst hs
    subst ht
    rfl

/-- The equivalence `emptyRectEquiv x y` sends an empty rectangle `r` to `toEmptyRectB r`. -/
@[simp] theorem emptyRectEquiv_apply_coe (x y : Equiv.Perm (Fin n)) (r : Grid.EmptyRect x y) :
    ((emptyRectEquiv x y r : {r : Grid.EmptyRectB n // r.src = x ∧ r.tgt = y}) :
      Grid.EmptyRectB n) = toEmptyRectB r := rfl

/-- The empty rectangles from `x` to `y` form a finite type. -/
noncomputable instance fintypeEmptyRect (x y : Equiv.Perm (Fin n)) : Fintype (Grid.EmptyRect x y) :=
  Fintype.ofEquiv _ (emptyRectEquiv x y).symm

/-- A sum over the empty rectangles of `Canon/Grid/Rect.lean` starting at `x` is the sum, over
the states `y`, of the sums over the empty rectangles from `x` to `y`. -/
theorem sum_emptyRect {M : Type*} [AddCommMonoid M] (x : Equiv.Perm (Fin n))
    (g : Grid.EmptyRectB n → M) :
    ∑ y : Equiv.Perm (Fin n), ∑ r : Grid.EmptyRect x y, g (toEmptyRectB r) =
      ∑ r ∈ Finset.univ.filter (fun r : Grid.EmptyRectB n => r.src = x), g r := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun r : Grid.EmptyRectB n => r.src = x))
    (fun r => r.tgt) g]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter,
    Finset.sum_subtype (p := fun r : Grid.EmptyRectB n => r.src = x ∧ r.tgt = y) _ (by simp)]
  exact Fintype.sum_equiv (emptyRectEquiv x y) _ _ fun r => rfl

end Legacy

end Grid
