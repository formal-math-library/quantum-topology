/-
Lemmas only: sampled chains of squares, from which tongues bring every vertex onto the curve.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Acute
import Canon.Lemmas.Grid.CubicalTiles.ExactSides

/-!
# Sampled chains of squares

A *tongue* is a strip of squares pushed into the first level, each entered across an edge of the
curve on which the sheet runs along the curve.  The strip then has the opposite sign.  After such a
push the new curve runs against the sheet on the far edge, so it can go on across this edge into
every square that has the opposite sign there, provided the square left is the only one of its
sign.  On an edge inside a sheet this is both ways.  On a junction it is from the side of the
corner that sees one sign twice to the two other squares.

A *sampled chain* (`FloerLinks.Detection.IsSampledChain`) is what a sampled hierarchy gives to
the tongues: acute sheets of valence two and three, the two first levels on both sides of the
curve, every square within reach of the curve, every vertex off the curve on a square that sees
one sign on each side there, and exactness on both sides.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsAcuteAt)

variable {ι : Type*}

/-- The oriented boundary of the square `t` on the edge from `u` to `v`. -/
def edgeSign (sq : ι → Square) (τ : ι → ℤˣ) (t : ι) (u v : Vertex) : ℤ :=
  (τ t : ℤ) * (sq t).boundary u v

/-- Both ways along an edge the signed boundary has opposite values. -/
theorem edgeSign_swap {sq : ι → Square} {τ : ι → ℤˣ} (t : ι) (u v : Vertex) :
    edgeSign sq τ t v u = -edgeSign sq τ t u v := by
  simp only [edgeSign, Square.boundary, edgeChain, and_comm]
  ring

/-- A tongue passes from `t` to `t'`: they have opposite signs on an edge off the curve, and no
other square has the sign of `t` there. -/
def TonguePasses (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square) (τ : ι → ℤˣ)
    (t t' : ι) : Prop :=
  ∃ u v, curveChain S next u v = 0 ∧ edgeSign sq τ t u v ≠ 0 ∧
    edgeSign sq τ t' u v = -edgeSign sq τ t u v ∧
      ∀ r, edgeSign sq τ r u v = edgeSign sq τ t u v → r = t

/-- The sector of the octant `o` at `v` sees one sign: the squares that it reaches show it their
negative sides, or all their positive ones. -/
def SeesOneSign (sq : ι → Square) (τ : ι → ℤˣ) (v : Vertex) (o : FloerLinks.Lattice.Octant) :
    Prop :=
  ∃ b : Bool, ∀ o' p t, SameSector (Set.range sq) v o o' → sq t = octantFace v o' p →
    (o'.side p == (sq t).negSide (τ t)) = b

/-- A square is free at its vertex `v`: the sectors on both of its sides see one sign. -/
def IsFreeAt (sq : ι → Square) (τ : ι → ℤˣ) (t : ι) (v : Vertex) : Prop :=
  ∃ o p, sq t = octantFace v o p ∧ SeesOneSign sq τ v o ∧ SeesOneSign sq τ v (o.flip p)

/-- A square is the *sole* free one at its vertex `v` up to its sectors: the sectors on both of its
sides see one sign and no other sector at `v` does. -/
def IsSoleFreeAt (sq : ι → Square) (τ : ι → ℤˣ) (t : ι) (v : Vertex) : Prop :=
  ∃ o p, sq t = octantFace v o p ∧ SeesOneSign sq τ v o ∧ SeesOneSign sq τ v (o.flip p) ∧
    ∀ o', SeesOneSign sq τ v o' →
      SameSector (Set.range sq) v o' o ∨ SameSector (Set.range sq) v o' (o.flip p)

/-- A sole free square is free. -/
theorem IsSoleFreeAt.isFreeAt {sq : ι → Square} {τ : ι → ℤˣ} {t : ι} {v : Vertex}
    (h : IsSoleFreeAt sq τ t v) : IsFreeAt sq τ t v :=
  let ⟨o, p, h₁, h₂, h₃, _⟩ := h
  ⟨o, p, h₁, h₂, h₃⟩

/-- The vertices of a square. -/
def squareVertices (s : Square) : Finset Vertex :=
  {s.base, s.middle₁, s.top, s.middle₂}

/-- The vertices of a square. -/
theorem mem_squareVertices {s : Square} {v : Vertex} :
    v ∈ squareVertices s ↔ v = s.base ∨ v = s.top ∨ v = s.middle₁ ∨ v = s.middle₂ := by
  simp only [squareVertices, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A face at a vertex has it among its own. -/
theorem squareVertices_octantFace (v : Vertex) (o : Lattice.Octant) (p : Plane) :
    v ∈ squareVertices (octantFace v o p) := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨i, j, k⟩ := o
  rw [mem_squareVertices]
  cases p <;> cases i <;> cases j <;> cases k <;>
    simp [octantFace, Square.top, Square.middle₁, Square.middle₂, sub_eq_add_neg]

/-- The first end of an edge of a square is one of its vertices. -/
theorem mem_squareVertices_of_boundary_ne_zero {s : Square} {u v : Vertex}
    (h : s.boundary u v ≠ 0) : u ∈ squareVertices s := by
  by_contra hu
  simp only [squareVertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact h (by simp [Square.boundary, edgeChain, hu])

variable [Fintype ι]

open Classical in
/-- A chain of squares ready for tongues. -/
structure IsSampledChain (lo hi : Vertex) (S : Finset Vertex) (next : Equiv.Perm Vertex)
    (sq : ι → Square) (τ : ι → ℤˣ) (lev : ι → ℕ) : Prop where
  /-- The squares are different. -/
  injective : Function.Injective sq
  /-- The squares are inside the box. -/
  inner : ∀ t, (sq t).IsInner lo hi
  /-- The box goes on beyond every vertex of the squares. -/
  margin : ∀ t, ∀ v ∈ squareVertices (sq t), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o)
  /-- The first level is bounded by a curve. -/
  curve : IsCurve S next
  /-- The curve is the boundary of the squares of level `0`. -/
  boundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), edgeSign sq τ t u v =
    curveChain S next u v
  /-- The sheets are acute. -/
  acute : ∀ v, IsAcuteAt (Set.range sq) v
  /-- An edge of the curve has a square of level `0` and one of level `1`, both along it. -/
  knot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
    edgeSign sq τ t₀ u v = curveChain S next u v ∧
    edgeSign sq τ t₁ u v = curveChain S next u v ∧
      ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁
  /-- An edge off the curve has two squares of one level with opposite signs and at most one
  more, of a higher level, at least `2`. -/
  edges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
    ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
      edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
      ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
        max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e
  /-- At a vertex of the squares off the curve just two sectors see one sign, on the two sides of a
  square. -/
  free : ∀ t v, v ∈ squareVertices (sq t) → v ∉ S → ∃ r, IsSoleFreeAt sq τ r v
  /-- Round a vertex of the curve every sector sees both signs. -/
  onCurve : ∀ v ∈ S, ∀ o p, Lattice.IsExposed (Set.range sq) v o p → ¬ SeesOneSign sq τ v o
  /-- Every square is within reach of the curve. -/
  reach : ∀ t, ∃ r u v, curveChain S next u v ≠ 0 ∧ edgeSign sq τ r u v ≠ 0 ∧
    ReflTransGen (TonguePasses S next sq τ) r t
  /-- Exactness on both sides. -/
  exact : ∀ ε : ℤˣ, ∀ neg : Square → Bool, (∀ t, neg (sq t) = (sq t).negSide (ε * τ t)) →
    ∀ A : Square → ℚ,
      (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi (Set.range sq) neg A u fun s => s.IsRowEnd b) →
      ∃ G, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True

open Classical in
/-- The number of vertices of the squares of level `0` less their number and half the number of
vertices of the curve: the Euler characteristic of the first level, kept by tongues. -/
noncomputable def firstLevelCount (S : Finset Vertex) (sq : ι → Square) (lev : ι → ℕ) : ℚ :=
  ((Finset.univ.filter fun t => lev t = 0).biUnion fun t => squareVertices (sq t)).card -
    (Finset.univ.filter fun t => lev t = 0).card - (S.card : ℚ) / 2

end FloerLinks.Detection
