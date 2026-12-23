/-
Lemmas only: the negative side of an oriented square in terms of the signs of its tile.
-/
import Canon.Lemmas.Grid.CubicalTiles.CubeExactness

/-!
# The negative side of an oriented square

The signed corners of the tile of a square are its boundary times an explicit sign
(`Grid.Cubical.Square.IsTileOf.cornerChain_eq`).  So, for a square taken with the sign `τ` in a
chain and its tile with the sign `-(τ * ε)` of a tiled surface, the side singled out by the
positive tiles in `Grid.Cubical.det_bordered_ne_zero_of_cubes` is the side against the oriented
normal (`Grid.Cubical.Square.corrected_negSide`), and for the complement the other one.
-/

namespace Grid.Cubical

/-- The component of the normal of the oriented boundary of a square in the plane. -/
def Plane.orientation : Plane → ℤ
  | .xy => 1
  | .xz => -1
  | .yz => 1

namespace Square

/-- The sign between the corners of the tile of a square and its boundary. -/
def cornerSign (s : Square) : ℤ := -(s.sideSign * s.plane.orientation)

/-- The circle through the ends of the two diagonals is the boundary times the corner sign. -/
theorem diagonal_circle_eq (s : Square) (u v : Vertex) :
    edgeChain s.colStart s.rowStart u v + edgeChain s.colStop s.rowStop u v -
        edgeChain s.colStart s.rowStop u v - edgeChain s.colStop s.rowStart u v =
      s.cornerSign * s.boundary u v := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.emod_two_eq z with hz | hz <;> rcases Int.emod_two_eq (x + y + z) with hp | hp <;>
    cases p <;>
    simp only [boundary, cornerSign, sideSign, Plane.orientation, colStart, colStop, rowStart,
      rowStop, start, stop, first, second, Wraps, top, middle₁, middle₂, Vertex.level, hz, hp,
      ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, and_false, and_true, ↓reduceIte,
      Int.reduceEq, add_sub_cancel_left, sub_self, sub_add_cancel_left, edgeChain] <;>
    ring

variable {n : ℕ} {cols rows : Fin n → Vertex} {s : Square} {T : RectB n}

/-- The signed corners of the tile of a square are its boundary times the corner sign. -/
theorem IsTileOf.cornerChain_eq (hT : s.IsTileOf cols rows T) (h : IsStraightened cols rows)
    (hp : IsBipartite cols rows) (p : Fin n × Fin n) :
    cornerChain T p = s.cornerSign * s.boundary (cols p.1) (rows p.2) := by
  have ic := injective_of_precedes h.cols_precedes
  have ir := injective_of_precedes h.rows_precedes
  have hd : ∀ i j, cols i ≠ rows j := fun i j e => by
    have h₁ := hp.cols_level i
    have h₂ := hp.rows_level j
    rw [e] at h₁
    omega
  have key : ∀ a b : Fin n,
      ((if (a, b) = p then 1 else 0 : ℤ) = edgeChain (cols a) (rows b) (cols p.1) (rows p.2)) := by
    intro a b
    have h₁ : cols p.1 = cols a ↔ a = p.1 := ic.eq_iff.trans eq_comm
    have h₂ : rows p.2 = rows b ↔ b = p.2 := ir.eq_iff.trans eq_comm
    simp only [edgeChain, h₁, h₂, hd p.1 b, false_and, if_false, sub_zero, Prod.ext_iff]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hT.ends hp
  simp only [cornerChain, cornerSum, key, h₁, h₂, h₃, h₄]
  exact s.diagonal_circle_eq _ _

/-- The side against the oriented normal of a square taken with the sign `τ`. -/
def negSide (s : Square) (τ : ℤˣ) : Bool := decide ((τ : ℤ) * s.plane.orientation = -1)

/-- The sign of the tile of an oriented square is `-(τ * ε)`; when it is positive the negative
side is the uncorrected one. -/
theorem corrected_negSide (τ : ℤˣ) :
    s.corrected (s.negSide τ) = decide (-((τ : ℤ) * s.cornerSign) ≠ 1) := by
  have ho : s.plane.orientation = 1 ∨ s.plane.orientation = -1 := by
    cases s.plane <;> simp [Plane.orientation]
  rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases ho with e | e <;>
    rcases s.sideSign_eq with e' | e' <;>
    simp [negSide, corrected, cornerSign, dirSign, e, e']

end Square

end Grid.Cubical
