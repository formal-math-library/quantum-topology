/-
Lemmas only: sets of cubes that are monotone along each axis round a vertex.
-/
import Canon.Lemmas.Grid.CubicalTiles.CubeExactness

/-!
# Unate vertices of a set of cubes

A set `P` of cubes is *unate* at a lattice vertex if along each axis the four pairs of neighbouring
cubes there never pass from `P` to its complement in both directions
(`Grid.Cubical.IsUnateAt`).  This is what sampling one regular function gives at almost every
threshold.  The condition is the same for `P` and its complement.
-/

namespace Grid.Cubical

/-- The next cube in the direction of the normal of the plane. -/
def Plane.shift (p : Plane) (c : Vertex) : Vertex := p.normal.translate c

variable {v : Vertex} {P : Set Vertex}

/-- Along each axis the cubes round `v` never pass from `P` to its complement in both
directions. -/
def IsUnateAt (P : Set Vertex) (v : Vertex) : Prop :=
  ∀ (p : Plane) (c d : Vertex), HasCorner c v → HasCorner (p.shift c) v → HasCorner d v →
    HasCorner (p.shift d) v → c ∈ P → p.shift c ∉ P → d ∉ P → p.shift d ∈ P → False

/-- A set and its complement are unate at the same vertices. -/
theorem IsUnateAt.compl (h : IsUnateAt P v) : IsUnateAt Pᶜ v :=
  fun p c d hc hc' hd hd' h₁ h₂ h₃ h₄ =>
    h p d c hd hd' hc hc' (Set.notMem_compl_iff.1 h₃) h₄ h₁ (Set.notMem_compl_iff.1 h₂)

/-- The cube at `v` on the given sides of the three axes. -/
def cubeAround (v : Vertex) (i : Bool × Bool × Bool) : Vertex :=
  cubeCorner ⟨v.x - 1, v.y - 1, v.z - 1⟩ i

/-- The cubes round a vertex have it as a corner. -/
theorem hasCorner_cubeAround (v : Vertex) (i : Bool × Bool × Bool) :
    HasCorner (cubeAround v i) v := by
  obtain ⟨a, b, e⟩ := i
  cases a <;> cases b <;> cases e <;> simp [cubeAround, cubeCorner, HasCorner]

end Grid.Cubical
