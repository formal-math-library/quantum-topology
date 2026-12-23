/-
The rectangles of two treatments of toroidal grids are the same.
-/
import Canon.Other.Proofs.Floer.Grid.Basic
import Canon.Topology.Knot.Grid.Grading

/-!
# Rectangles on a toroidal grid, twice

`Canon.GridRectangle n` records a rectangle by the state from which it starts and the two vertical
circles of its sides.  The official `Grid.Rect x y` consists of the rectangles, given by four
circles, that connect the grid state `x` to the grid state `y`.  The two carry the same information,
cover the same cells, have the same crossings in their interior and are empty at the same time.

## Main results

* `Published3.Links.gridRectangleEquiv`: the rectangles of the one kind, over all pairs of states,
  correspond to those of the other.
* `Published3.Links.gridRectangle_domain`: the two-chain of a rectangle is the indicator of its
  cells.
* `Published3.Links.emptyRectangleEquiv`: the empty rectangles correspond.
-/

namespace Published3.Links

variable {n : ℕ}

/-- The official rectangle with the sides of `r`. -/
def gridRectangle (r : Canon.GridRectangle n) : Grid.Rectangle n where
  left := r.left
  right := r.right
  bottom := r.src r.left
  top := r.src r.right
  left_ne_right := r.left_ne_right
  bottom_ne_top := r.src.injective.ne r.left_ne_right

/-- The official rectangle connects the state from which `r` starts to the one at which it ends. -/
theorem gridRectangle_connects (r : Canon.GridRectangle n) :
    (gridRectangle r).Connects r.src r.tgt :=
  ⟨rfl, rfl, congrArg r.src (Equiv.swap_apply_left r.left r.right),
    congrArg r.src (Equiv.swap_apply_right r.left r.right),
    fun _ hl hr => congrArg r.src (Equiv.swap_apply_of_ne_of_ne hl hr).symm⟩

/-- The rectangle that starts from the state `x`, with the vertical sides of the official rectangle
`s`. -/
def rectangleFrom (x : Equiv.Perm (Fin n)) (s : Grid.Rectangle n) : Canon.GridRectangle n :=
  ⟨x, s.left, s.right, s.left_ne_right⟩

variable {x y : Equiv.Perm (Fin n)} {s : Grid.Rectangle n}

/-- A rectangle connecting two states ends at the second of them. -/
theorem rectangleFrom_tgt (h : s.Connects x y) : (rectangleFrom x s).tgt = y := by
  obtain ⟨hb, ht, hb', ht', h⟩ := h
  ext c : 1
  change x (Equiv.swap s.left s.right c) = y c
  by_cases hl : c = s.left
  · rw [hl, Equiv.swap_apply_left, ht, hb']
  by_cases hr : c = s.right
  · rw [hr, Equiv.swap_apply_right, hb, ht']
  rw [Equiv.swap_apply_of_ne_of_ne hl hr, h c hl hr]

/-- A rectangle connecting two states is determined by the first of them and its vertical sides. -/
theorem gridRectangle_rectangleFrom (h : s.Connects x y) :
    gridRectangle (rectangleFrom x s) = s := by
  obtain ⟨l, r, b, t, hl, hb⟩ := s
  simp only [gridRectangle, rectangleFrom, Grid.Rectangle.mk.injEq, true_and]
  exact ⟨h.1, h.2.1⟩

/-- **Rectangles on the toroidal grid**: the rectangles `Canon.GridRectangle n`, each with its
initial state, correspond to the official rectangles connecting two grid states.  The states at both
ends and the sides are the same. -/
def gridRectangleEquiv :
    Canon.GridRectangle n ≃ Σ x y : Equiv.Perm (Fin n), Grid.Rect x y where
  toFun r := ⟨r.src, r.tgt, gridRectangle r, gridRectangle_connects r⟩
  invFun s := rectangleFrom s.1 s.2.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, y, s, h⟩
    obtain rfl := rectangleFrom_tgt h
    exact congrArg (Sigma.mk x) (congrArg (Sigma.mk _) (Subtype.ext (gridRectangle_rectangleFrom h)))

/-- **The two-chain of a rectangle** is the indicator function of the cells of the official
rectangle with the same sides. -/
theorem gridRectangle_domain (r : Canon.GridRectangle n) (i j : Fin n) :
    r.domain i j = if (i, j) ∈ (gridRectangle r).squares then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  rw [Grid.Rectangle.squares, Finset.mem_filter_univ]
  rfl

/-- A rectangle is empty if and only if the official rectangle with the same sides is empty for its
initial state. -/
theorem gridRectangle_isEmptyFor_iff (r : Canon.GridRectangle n) :
    (gridRectangle r).IsEmptyFor r.src ↔ r.IsEmpty :=
  forall_congr' fun _ => not_congr and_assoc.symm

/-- **Empty rectangles**: the empty rectangles `Canon.EmptyRectangle n` correspond to the official
empty rectangles connecting two grid states, with the same states at both ends and the same
sides. -/
def emptyRectangleEquiv :
    Canon.EmptyRectangle n ≃ Σ x y : Equiv.Perm (Fin n), Grid.EmptyRect x y where
  toFun r := ⟨r.1.src, r.1.tgt, gridRectangle r.1, gridRectangle_connects r.1,
    (gridRectangle_isEmptyFor_iff r.1).2 r.2⟩
  invFun s := ⟨rectangleFrom s.1 s.2.2.1, (gridRectangle_isEmptyFor_iff _).1
    ((gridRectangle_rectangleFrom s.2.2.2.1).symm ▸ s.2.2.2.2)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, y, s, h, he⟩
    obtain rfl := rectangleFrom_tgt h
    exact congrArg (Sigma.mk x) (congrArg (Sigma.mk _) (Subtype.ext (gridRectangle_rectangleFrom h)))

end Published3.Links
