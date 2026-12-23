/-
Lemmas only: lattice sheets with levels and their regions.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.Grid.CubicalTiles.ExactSides

/-!
# Lattice sheets

A layout is a finite set of lattice squares, each with a negative side and a level.  It is
regular when it is acute at every vertex and the faces of each sign of a sector are chained there
by edges, and balanced when the boundary of each positive level lies on the lower levels.  A finer
layout extends a layout in a region when it keeps the subdivided squares and adds squares of
higher levels inside the region.

## Main definitions

* `FloerLinks.Lattice.Layout`, `FloerLinks.Lattice.Layout.IsRegular`
* `FloerLinks.Lattice.Layout.IsBalanced`, `FloerLinks.Lattice.Layout.IsExtension`
* `FloerLinks.Lattice.SameRegion`
-/

open Grid.Cubical

namespace FloerLinks.Lattice

/-- Squares with negative sides and levels. -/
structure Layout where
  /-- The squares. -/
  squares : Finset Square
  /-- The negative side of a square. -/
  neg : Square → Bool
  /-- The level of a square. -/
  level : Square → ℕ

/-- Two cubes on the two sides of a square off the sheets. -/
def IsRegionStep (sheets : Set Square) (c c' : Vertex) : Prop :=
  ∃ s : Square, s ∉ sheets ∧ ∃ up, c = s.cubeOn up ∧ c' = s.cubeOn (!up)

/-- Two cubes are in one region between the sheets. -/
def SameRegion (sheets : Set Square) : Vertex → Vertex → Prop :=
  Relation.ReflTransGen (IsRegionStep sheets)

/-- Steps between cubes go both ways. -/
theorem IsRegionStep.symm {sheets : Set Square} {c c' : Vertex} (h : IsRegionStep sheets c c') :
    IsRegionStep sheets c' c := by
  obtain ⟨s, hs, up, hc, hc'⟩ := h
  exact ⟨s, hs, !up, hc', by rw [Bool.not_not]; exact hc⟩

/-- Being in one region is symmetric. -/
theorem SameRegion.symm {sheets : Set Square} {c c' : Vertex} (h : SameRegion sheets c c') :
    SameRegion sheets c' c :=
  Relation.ReflTransGen.mono (fun _ _ h => h.symm) _ _ h.swap

/-- The octants of a sector lie in one region. -/
theorem SameSector.sameRegion {sheets : Set Square} {v : Vertex} {o o' : Octant}
    (h : SameSector sheets v o o') :
    SameRegion sheets (octantCube v o) (octantCube v o') := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨q, hq, rfl⟩ := hab
    refine ih.tail ⟨octantFace v a q, hq, a.side q, (cubeOn_octantFace v a q).symm, ?_⟩
    have := cubeOn_octantFace v (a.flip q) q
    rwa [octantFace_flip, Octant.side_flip_self, eq_comm] at this

/-- The squares into which a square is subdivided when the lattice is refined `M` times. -/
def IsSubsquare (M : ℕ) (s s' : Square) : Prop :=
  s'.plane = s.plane ∧
    match s.plane with
    | .xy => s'.base.x / M = s.base.x ∧ s'.base.y / M = s.base.y ∧ s'.base.z = M * s.base.z
    | .xz => s'.base.x / M = s.base.x ∧ s'.base.z / M = s.base.z ∧ s'.base.y = M * s.base.y
    | .yz => s'.base.y / M = s.base.y ∧ s'.base.z / M = s.base.z ∧ s'.base.x = M * s.base.x

/-- The cube of the coarse lattice in which a cube of the refined one lies. -/
def coarseCube (M : ℕ) (c : Vertex) : Vertex := ⟨c.x / M, c.y / M, c.z / M⟩

namespace Layout

variable (L : Layout)

/-- The squares as a set. -/
def sheets : Set Square := ↑L.squares

/-- Acute everywhere, with one run of each sign round each sector. -/
structure IsRegular : Prop where
  /-- The sheets are acute at every vertex. -/
  acute : ∀ v, IsAcuteAt L.sheets v
  /-- The negative faces of a sector are chained by edges at the vertex. -/
  negFaces : ∀ v, IsNegConnectedAt L.sheets L.neg v
  /-- The positive faces of a sector are chained by edges at the vertex. -/
  posFaces : ∀ v, IsNegConnectedAt L.sheets (fun s => !L.neg s) v

/-- The sign with which a square enters the chain of its level. -/
def orientation (s : Square) : ℤˣ := if s.negSide 1 = L.neg s then 1 else -1

/-- The boundary of every positive level lies on the lower levels. -/
def IsBalanced : Prop :=
  ∀ j, 0 < j → ∀ u v, (∀ s ∈ L.squares, L.level s < j → s.boundary u v = 0) →
    ∑ s ∈ L.squares.filter (fun s => L.level s = j), (L.orientation s : ℤ) * s.boundary u v = 0

/-- A finer layout keeps the subdivided squares, with their sides and levels, and has otherwise
only squares of higher levels inside the region of a cube. -/
structure IsExtension (L' : Layout) (M : ℕ) (c₀ : Vertex) : Prop where
  /-- The lattice is refined. -/
  pos : 0 < M
  /-- The subdivided squares are kept. -/
  keep : ∀ s ∈ L.squares, ∀ s', IsSubsquare M s s' →
    s' ∈ L'.squares ∧ L'.neg s' = L.neg s ∧ L'.level s' = L.level s
  /-- The other squares are inside the region and of higher levels. -/
  new : ∀ s' ∈ L'.squares, (∀ s ∈ L.squares, ¬IsSubsquare M s s') →
    (∀ up, SameRegion L.sheets c₀ (coarseCube M (s'.cubeOn up))) ∧
      ∀ s ∈ L.squares, L.level s < L'.level s'

/-- The chain sign turns the square to its negative side. -/
theorem negSide_orientation (s : Square) : s.negSide (L.orientation s) = L.neg s := by
  obtain ⟨b, p⟩ := s
  unfold orientation
  cases p <;> cases h : L.neg _ <;>
    simp [Square.negSide, Plane.orientation]

/-- Refining once changes no square. -/
theorem isSubsquare_one_iff (s s' : Square) : IsSubsquare 1 s s' ↔ s' = s := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := s'
  cases p <;> cases p' <;> simp [IsSubsquare, Square.ext_iff, Vertex.ext_iff] <;> tauto

/-- A layout extends itself. -/
theorem isExtension_self (c₀ : Vertex) : L.IsExtension L 1 c₀ where
  pos := one_pos
  keep s hs s' h := by
    obtain rfl := (isSubsquare_one_iff s s').1 h
    exact ⟨hs, rfl, rfl⟩
  new s' hs' h := absurd ((isSubsquare_one_iff s' s').2 rfl) (h s' hs')

end Layout

end FloerLinks.Lattice
