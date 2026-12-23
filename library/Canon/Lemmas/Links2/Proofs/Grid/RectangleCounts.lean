/-
Counts of points and of markings in a rectangle of a grid, by coordinates and on the torus.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.RectangleComponent
import Canon.Published2.Grid.Domain

/-!
# Points and markings in a rectangle of a grid

A component of a grid diagram with two columns `a < b` and two rows `p < q` is drawn as a rectangle
whose corners are the centres of squares.  The proofs count the points of a grid state and the other
markings inside this rectangle by their coordinates.  The official notions count the points inside a
rectangle of the torus whose sides lie on the circles of the grid, and the markings in its domain.

Since a square lies to the upper right of the crossing with the same coordinates, the points inside
are those inside the rectangle of the torus from `a` to `b + 1` and from `p` to `q + 1`, and the
markings inside are those of the rectangle from `a + 1` to `b` and from `p + 1` to `q`.

## Main results

* `Published2.Links.GridRectangle.rectPoints_eq`: the points.
* `Published2.Links.GridRectangle.rectMarks_eq_whiteCount`,
  `Published2.Links.GridRectangle.rectMarks_eq_blackCount`: the markings of the two kinds.
* `Published2.Links.GridRectangle.rectMarks_eq_zero`: the remaining case, where no square is inside.
-/

open FloerLinks.GrigsbyNi Published2.GridDomain

namespace Published2.Links.GridRectangle

variable {n : ℕ}

/-- The circles strictly between `a` and the circle after `b`, for `a ≤ b`, are those from `a + 1`
to `b`. -/
theorem inOpenArc_add_one_iff [NeZero n] {a b : Fin n} (hab : a ≤ b) (h : a ≠ b + 1) (i : Fin n) :
    Grid.InOpenArc a (b + 1) i ↔ a < i ∧ i ≤ b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hb := Fin.val_add_one b
  generalize b + 1 = c at h hb ⊢
  rw [Ne, Fin.ext_iff] at h
  simp only [Grid.InOpenArc, Fin.le_def, Fin.lt_def] at hab ⊢
  have hi := i.2
  split_ifs at hb with hl
  · have : (b : ℕ) = m := congrArg Fin.val hl
    omega
  · omega

/-- The proofs' number of the points of a grid state in the rectangle with the columns `a ≤ b` and
the rows `p ≤ q`, drawn through the centres of squares, is the official number of the points in the
interior of the rectangle of the torus from the circle `a` to the circle after `b` and from `p` to
the circle after `q`, whenever these four circles bound a rectangle. -/
theorem rectPoints_eq [NeZero n] (r : Grid.RectB n) {b q : Fin n} (hb : r.right = b + 1)
    (hq : r.top = q + 1) (hab : r.left ≤ b) (hpq : r.bottom ≤ q) (x : Grid.State n) :
    rectPoints r.left b r.bottom q x = interiorCount r x := by
  rw [interiorCount, Fintype.card_subtype, rectPoints]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [hb, hq, inOpenArc_add_one_iff hab (hb ▸ r.left_ne_right),
    inOpenArc_add_one_iff hpq (hq ▸ r.bottom_ne_top), and_assoc]

/-- The sum of the coefficients of a rectangle at the markings of one kind is the number of these
markings strictly between the coordinates. -/
theorem rectMarks_eq_sum_chain (r : Grid.RectB n) {a p : Fin n} (ha : (a : ℕ) + 1 = r.left)
    (hp : (p : ℕ) + 1 = r.bottom) (hlr : r.left < r.right) (hbt : r.bottom < r.top)
    (σ : Equiv.Perm (Fin n)) :
    (rectMarks a r.right p r.top σ : ℤ) = ∑ i, r.chain (i, σ i) := by
  rw [rectMarks, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  simp only [Grid.InArc, Fin.le_def, Fin.lt_def] at hlr hbt ⊢
  omega

/-- The proofs' number of the `O`-markings strictly inside the rectangle with the columns `a < b`
and the rows `p < q` is the official number of white dots in the domain of the rectangle of the
torus from the circle `a + 1` to `b` and from `p + 1` to `q`, if there is one. -/
theorem rectMarks_eq_whiteCount (G : Grid.Diagram n) (r : Grid.RectB n) {a p : Fin n}
    (ha : (a : ℕ) + 1 = r.left) (hp : (p : ℕ) + 1 = r.bottom) (hlr : r.left < r.right)
    (hbt : r.bottom < r.top) :
    (rectMarks a r.right p r.top G.O : ℤ) = whiteCount G r.chain :=
  rectMarks_eq_sum_chain r ha hp hlr hbt G.O

/-- The proofs' number of the `X`-markings strictly inside the rectangle with the columns `a < b`
and the rows `p < q` is the official number of black dots in the domain of the rectangle of the
torus from the circle `a + 1` to `b` and from `p + 1` to `q`, if there is one. -/
theorem rectMarks_eq_blackCount (G : Grid.Diagram n) (r : Grid.RectB n) {a p : Fin n}
    (ha : (a : ℕ) + 1 = r.left) (hp : (p : ℕ) + 1 = r.bottom) (hlr : r.left < r.right)
    (hbt : r.bottom < r.top) :
    (rectMarks a r.right p r.top G.X : ℤ) = blackCount G r.chain :=
  rectMarks_eq_sum_chain r ha hp hlr hbt G.X

/-- When the two columns or the two rows are neighbours, or not in their order, no square is
strictly inside the rectangle, and the proofs' number of markings is zero. -/
theorem rectMarks_eq_zero {a b p q : Fin n} (h : (b : ℕ) ≤ a + 1 ∨ (q : ℕ) ≤ p + 1)
    (σ : Equiv.Perm (Fin n)) : rectMarks a b p q σ = 0 := by
  rw [rectMarks, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp only [Fin.lt_def]
  omega

end Published2.Links.GridRectangle
