/-
Lemmas only: axes and sides place a model patch in the lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.MoveVertices
import Canon.Lemmas.FloerLinks.Detection.Balance.PatchExact

/-!
# Placing a patch

A patch is placed in the lattice by its origin, the planes normal to the images of its first two
axes and the sides towards which the last two run (`FloerLinks.Detection.isPatchMap_frame`);
only the parity of the level matters (`FloerLinks.Detection.IsExactPatch.congr_level`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- An exact patch for one of two levels of equal parity is one for the other. -/
theorem IsExactPatch.congr_level {e e' : ℤ} {size : Vertex} {C : List (Vertex × Vertex)}
    {M : List Vertex} {r : Option Vertex} {old new : Vertex → Vertex → Option Vertex}
    (h : IsExactPatch e size C M r old new) (he : e % 2 = e' % 2) :
    IsExactPatch e' size C M r old new := by
  have hadd : ∀ x : ℤ, (x + e') % 2 = (x + e) % 2 := fun x => by omega
  have h₁ : patchOddVertices e' size = patchOddVertices e size := by
    simp only [patchOddVertices, hadd]
  have h₂ : oddEnds e' = oddEnds e := by
    funext p
    simp only [oddEnds, hadd]
  simpa only [IsExactPatch, windowPairs, patchWindow, h₁, h₂] using h

/-- Two neighbours of a patch have a common corner in its box. -/
theorem exists_common_corner {size x y : Vertex}
    (hsize : 0 ≤ size.x ∧ 0 ≤ size.y ∧ 0 ≤ size.z) (hx : inPatch size x = true)
    (hy : inPatch size y = true) (hxy : y ∈ nextCubes x) : ∃ v : Vertex, HasCorner x v ∧
      HasCorner y v ∧ 0 ≤ v.x ∧ v.x ≤ size.x ∧ 0 ≤ v.y ∧ v.y ≤ size.y ∧ 0 ≤ v.z ∧ v.z ≤ size.z := by
  simp only [inPatch, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  simp only [nextCubes, List.mem_cons, List.not_mem_nil, or_false, Vertex.ext_iff] at hxy
  refine ⟨⟨max y.x 0, max y.y 0, max y.z 0⟩, ?_⟩
  simp only [HasCorner]
  omega

/-- The corners of a cube of a set are vertices of the set. -/
theorem mem_cubeVertices_of_hasCorner {K : Finset Vertex} {c v : Vertex} (hc : c ∈ K)
    (hv : HasCorner c v) : v ∈ cubeVertices K := by
  refine Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2
    ⟨(decide (c.x + 1 = v.x), decide (c.y + 1 = v.y), decide (c.z + 1 = v.z)),
      Finset.mem_univ _, ?_⟩⟩
  obtain ⟨x, y, z⟩ := v
  obtain ⟨h₁ | h₁, h₂ | h₂, h₃ | h₃⟩ := hv <;>
    simp only at h₁ h₂ h₃ <;> subst h₁ h₂ h₃ <;> simp [cubeCorner]

/-- Coordinates along the normals of two planes and of the third one as a vertex. -/
def placeAxes : Plane → Plane → ℤ → ℤ → ℤ → Vertex
  | .xy, .xz, a, b, c => ⟨c, b, a⟩
  | .xy, _, a, b, c => ⟨b, c, a⟩
  | .xz, .xy, a, b, c => ⟨c, a, b⟩
  | .xz, _, a, b, c => ⟨b, a, c⟩
  | .yz, .xy, a, b, c => ⟨a, c, b⟩
  | .yz, _, a, b, c => ⟨a, b, c⟩

/-- A cube of a patch placed at `o`, its first two axes along the normals of `p` and `q`, the last
two running towards the sides `σ` and `ρ`. -/
def frameCube (o : Vertex) (p q : Plane) (σ ρ : Bool) (c : Vertex) : Vertex :=
  o.translate (placeAxes p q c.x (if σ then c.y else -1 - c.y) (if ρ then c.z else -1 - c.z))

/-- A vertex of a patch placed at `o`. -/
def frameVertex (o : Vertex) (p q : Plane) (σ ρ : Bool) (v : Vertex) : Vertex :=
  o.translate (placeAxes p q v.x (if σ then v.y else -v.y) (if ρ then v.z else -v.z))

/-- Neighbours are cubes one step apart on an axis. -/
theorem exists_square_iff {c d : Vertex} :
    (∃ (s : Square) (up : Bool), s.cubeOn up = c ∧ s.cubeOn (!up) = d) ↔
      d ∈ nextCubes c ∨ c ∈ nextCubes d := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨x, y, z⟩ := d
  simp only [nextCubes, List.mem_cons, List.not_mem_nil, or_false, Vertex.ext_iff]
  constructor
  · rintro ⟨⟨⟨i, j, k⟩, p⟩, up, h₁, h₂⟩
    cases p <;> cases up <;>
      simp [Square.cubeOn, Plane.normal] at h₁ h₂ <;> omega
  · rintro ((h | h | h) | (h | h | h))
    · exact ⟨⟨⟨a + 1, b, e⟩, .yz⟩, false, by simp [Square.cubeOn, Plane.normal, h]⟩
    · exact ⟨⟨⟨a, b + 1, e⟩, .xz⟩, false, by simp [Square.cubeOn, Plane.normal, h]⟩
    · exact ⟨⟨⟨a, b, e + 1⟩, .xy⟩, false, by simp [Square.cubeOn, Plane.normal, h]⟩
    · exact ⟨⟨⟨a, b, e⟩, .yz⟩, true, by simp [Square.cubeOn, Plane.normal, h]⟩
    · exact ⟨⟨⟨a, b, e⟩, .xz⟩, true, by simp [Square.cubeOn, Plane.normal, h]⟩
    · exact ⟨⟨⟨a, b, e⟩, .xy⟩, true, by simp [Square.cubeOn, Plane.normal, h]⟩

/-- Neighbours differ by one step in all. -/
theorem mem_nextCubes_iff {c d : Vertex} : (d ∈ nextCubes c ∨ c ∈ nextCubes d) ↔
    (d.x - c.x).natAbs + (d.y - c.y).natAbs + (d.z - c.z).natAbs = 1 := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨x, y, z⟩ := d
  simp only [nextCubes, List.mem_cons, List.not_mem_nil, or_false, Vertex.ext_iff]
  omega

/-- Every vertex has coordinates along the axes of a frame. -/
theorem exists_placeAxes {p q : Plane} (hpq : p ≠ q) (o v : Vertex) :
    ∃ a b c, o.translate (placeAxes p q a b c) = v := by
  obtain ⟨i, j, k⟩ := o
  obtain ⟨x, y, z⟩ := v
  cases p <;> cases q <;> simp [placeAxes, Vertex.translate, Vertex.ext_iff] at hpq ⊢ <;>
    exact ⟨⟨_, sub_add_cancel _ _⟩, ⟨_, sub_add_cancel _ _⟩, ⟨_, sub_add_cancel _ _⟩⟩

/-- The steps between placed coordinates add up as between the coordinates. -/
theorem natAbs_placeAxes {p q : Plane} (hpq : p ≠ q) (o : Vertex) (a b c a' b' c' : ℤ) :
    ((o.translate (placeAxes p q a' b' c')).x - (o.translate (placeAxes p q a b c)).x).natAbs +
      ((o.translate (placeAxes p q a' b' c')).y - (o.translate (placeAxes p q a b c)).y).natAbs +
      ((o.translate (placeAxes p q a' b' c')).z - (o.translate (placeAxes p q a b c)).z).natAbs =
      (a' - a).natAbs + (b' - b).natAbs + (c' - c).natAbs := by
  cases p <;> cases q <;> simp [placeAxes, Vertex.translate] at hpq ⊢ <;> abel

/-- **A frame maps patches into the lattice.** -/
theorem isPatchMap_frame (o : Vertex) {p q : Plane} (hpq : p ≠ q) (σ ρ : Bool) :
    IsPatchMap o.level (frameCube o p q σ ρ) (frameVertex o p q σ ρ) := by
  obtain ⟨a, b, c⟩ := o
  constructor
  · rintro ⟨x, y, z⟩
    cases p <;> cases q <;> first
      | exact absurd rfl hpq
      | (cases σ <;> cases ρ <;>
          simp [frameVertex, placeAxes, Vertex.translate, Vertex.level] <;> omega)
  · rintro ⟨x, y, z⟩ ⟨i, j, k⟩
    cases p <;> cases q <;> first
      | exact absurd rfl hpq
      | (cases σ <;> cases ρ <;>
          simp [frameCube, frameVertex, placeAxes, Vertex.translate, HasCorner] <;> omega)
  · rintro ⟨x, y, z⟩ ⟨i, j, k⟩ h
    cases p <;> cases q <;> first
      | exact absurd rfl hpq
      | (cases σ <;> cases ρ <;>
          simp [frameCube, placeAxes, Vertex.translate, Vertex.ext_iff] at h ⊢ <;> omega)
  · intro t
    obtain ⟨x, y, z, h⟩ := exists_placeAxes hpq ⟨a, b, c⟩ t
    refine ⟨⟨x, if σ then y else -1 - y, if ρ then z else -1 - z⟩, ?_⟩
    rw [← h]
    cases σ <;> cases ρ <;> simp [frameCube]
  · intro t
    obtain ⟨x, y, z, h⟩ := exists_placeAxes hpq ⟨a, b, c⟩ t
    refine ⟨⟨x, if σ then y else -y, if ρ then z else -z⟩, ?_⟩
    rw [← h]
    cases σ <;> cases ρ <;> simp [frameVertex]
  · intro x y
    have flip : ∀ (β : Bool) (u v : ℤ),
        ((if β then v else -1 - v) - if β then u else -1 - u).natAbs = (v - u).natAbs :=
      fun β u v => by cases β <;> simp <;> omega
    rw [exists_square_iff, mem_nextCubes_iff, mem_nextCubes_iff, frameCube, frameCube,
      natAbs_placeAxes hpq, flip, flip]

end FloerLinks.Detection
