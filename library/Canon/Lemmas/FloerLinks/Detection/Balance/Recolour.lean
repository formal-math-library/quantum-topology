/-
Lemmas only: squares redrawn between the colours of cubes in a window.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.MoveVertices
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# Recolouring in a window

Near a set `W` of vertices the squares may be read as those between cubes of three ordered colours
(`FloerLinks.Detection.IsStackNear`).  When some cubes change colour and `W` holds their
corners, only squares with all vertices in `W` change: redrawn between the new colours, they are
of that kind again (`FloerLinks.Detection.IsStackNear.recolour`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The colour that a square between two colours does not touch. -/
def squarePart (colour : Vertex → Fin 3) (s : Square) : Fin 3 :=
  -(colour (s.cubeOn true) + colour (s.cubeOn false))

/-- The squares that meet `W` separate the colours, the smaller on the negative side, at the level
`lv` of the colour that they do not touch. -/
def IsStackNear (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ) (lv : Fin 3 → ℕ)
    (colour : Vertex → Fin 3) (W : Finset Vertex) : Prop :=
  ∀ s, (∃ v ∈ W, v ∈ squareVertices s) →
    (s ∈ X ↔ colour (s.cubeOn true) ≠ colour (s.cubeOn false)) ∧
    (s ∈ X → colour (s.cubeOn (s.negSide (τ s))) < colour (s.cubeOn (!s.negSide (τ s))) ∧
      lev s = lv (squarePart colour s))

/-- The squares with all vertices in `W`. -/
def windowSquares (W : Finset Vertex) : Finset Square :=
  (W.biUnion fun v => {⟨v, .xy⟩, ⟨v, .xz⟩, ⟨v, .yz⟩}).filter fun s => squareVertices s ⊆ W

/-- The squares of `W` redrawn between the colours. -/
def recolouredSquares (X : Finset Square) (colour : Vertex → Fin 3) (W : Finset Vertex) :
    Finset Square :=
  (X.filter fun s => ¬ squareVertices s ⊆ W) ∪
    (windowSquares W).filter fun s => colour (s.cubeOn true) ≠ colour (s.cubeOn false)

/-- The signs after redrawing: the smaller colour is on the negative side. -/
def recolouredSign (τ : Square → ℤˣ) (colour : Vertex → Fin 3) (W : Finset Vertex) (s : Square) :
    ℤˣ :=
  if squareVertices s ⊆ W then
    sideSign (fun d =>
      decide (colour d = max (colour (s.cubeOn true)) (colour (s.cubeOn false)))) s
  else τ s

/-- The levels after redrawing. -/
def recolouredLevel (lev : Square → ℕ) (lv : Fin 3 → ℕ) (colour : Vertex → Fin 3)
    (W : Finset Vertex) (s : Square) : ℕ :=
  if squareVertices s ⊆ W then lv (squarePart colour s) else lev s

variable {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {lv : Fin 3 → ℕ}
  {colour colour' : Vertex → Fin 3} {W : Finset Vertex} {s : Square}

/-- A square with all vertices in `W` is listed. -/
theorem mem_windowSquares : s ∈ windowSquares W ↔ squareVertices s ⊆ W := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨s.base, h (mem_squareVertices.2 (.inl rfl)), ?_⟩, h⟩⟩
  obtain ⟨b, p⟩ := s
  cases p <;> simp

/-- The redrawn squares. -/
theorem mem_recolouredSquares : s ∈ recolouredSquares X colour W ↔
    if squareVertices s ⊆ W then colour (s.cubeOn true) ≠ colour (s.cubeOn false) else s ∈ X := by
  simp only [recolouredSquares, Finset.mem_union, Finset.mem_filter, mem_windowSquares]
  by_cases h : squareVertices s ⊆ W <;> simp [h]

/-- A square with a vertex off `W` keeps both colours if `W` holds all corners of the changed
cubes. -/
theorem colour_cubeOn_eq (hoff : ∀ d, colour' d ≠ colour d → cubeVertices {d} ⊆ W)
    (hsub : ¬ squareVertices s ⊆ W) (up : Bool) :
    colour' (s.cubeOn up) = colour (s.cubeOn up) := by
  by_contra hne
  refine hsub fun v hv => hoff _ hne (Finset.mem_biUnion.2
    ⟨s.cubeOn up, Finset.mem_singleton_self _, ?_⟩)
  obtain ⟨o, -, -, hcube⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) up
  refine Finset.mem_image.2 ⟨(!o.1, !o.2.1, !o.2.2), Finset.mem_univ _, ?_⟩
  rw [← hcube]
  obtain ⟨a, b, c⟩ := o
  cases a <;> cases b <;> cases c <;> simp [cubeCorner, Lattice.octantCube]

/-- **Redrawing gives the new colours** near `W`, if it holds all corners of the changed cubes. -/
theorem IsStackNear.recolour (h : IsStackNear X τ lev lv colour W)
    (hoff : ∀ d, colour' d ≠ colour d → cubeVertices {d} ⊆ W) :
    IsStackNear (recolouredSquares X colour' W) (recolouredSign τ colour' W)
      (recolouredLevel lev lv colour' W) lv colour' W := by
  intro s hs
  by_cases hsub : squareVertices s ⊆ W
  · refine ⟨by rw [mem_recolouredSquares, if_pos hsub], fun hm => ?_⟩
    rw [mem_recolouredSquares, if_pos hsub] at hm
    rw [recolouredSign, if_pos hsub, recolouredLevel, if_pos hsub]
    refine ⟨?_, rfl⟩
    have key : ∀ p q : Fin 3, p ≠ q → decide (p = max p q) ≠ decide (q = max p q) := by decide
    obtain ⟨h₁, h₂⟩ := side_sideSign (s := s) (A := fun d =>
      decide (colour' d = max (colour' (s.cubeOn true)) (colour' (s.cubeOn false)))) (key _ _ hm)
    have hside : ∀ b, colour' (s.cubeOn b) = colour' (s.cubeOn true) ∨
        colour' (s.cubeOn b) = colour' (s.cubeOn false) := fun b => by cases b <;> simp
    rw [decide_eq_false_iff_not] at h₁
    rw [decide_eq_true_iff] at h₂
    rw [h₂]
    refine lt_of_le_of_ne ?_ h₁
    rcases hside (s.negSide (sideSign (fun d =>
      decide (colour' d = max (colour' (s.cubeOn true)) (colour' (s.cubeOn false)))) s)) with e | e
    exacts [e.le.trans (le_max_left _ _), e.le.trans (le_max_right _ _)]
  · have hsame := colour_cubeOn_eq hoff hsub
    simp only [mem_recolouredSquares, recolouredSign, recolouredLevel, if_neg hsub, squarePart,
      hsame]
    exact h s hs

end FloerLinks.Detection
