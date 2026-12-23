/-
Lemmas only: the odd corners of a lattice cube, its faces and the four octants in it.
-/
import Canon.Lemmas.Grid.CubicalTiles.Star

/-!
# A cube of the lattice

A cube is given by its lowest vertex.  Its six faces join its four odd corners in pairs, and it is
an octant at each of its four even corners; the triangle of that octant joins three of the odd
corners and is seen from the side of the cube.  These facts are invariant under even translations
and are checked at four cubes.
-/

namespace Grid.Cubical

/-- A corner of a cube. -/
def cubeCorner (c : Vertex) (i : Bool × Bool × Bool) : Vertex :=
  ⟨c.x + if i.1 then 1 else 0, c.y + if i.2.1 then 1 else 0, c.z + if i.2.2 then 1 else 0⟩

/-- The unit normal of the plane, as a translation. -/
def Plane.normal : Plane → Vertex
  | .xy => ⟨0, 0, 1⟩
  | .xz => ⟨0, 1, 0⟩
  | .yz => ⟨1, 0, 0⟩

/-- The cube at the upper or at the lower side of a square. -/
def Square.cubeOn (s : Square) (up : Bool) : Vertex :=
  ⟨s.base.x - (if up then 0 else s.plane.normal.x), s.base.y - (if up then 0 else s.plane.normal.y),
    s.base.z - (if up then 0 else s.plane.normal.z)⟩

/-- Whether the cube on the given side of a square is on its corrected side. -/
def Square.corrected (s : Square) (up : Bool) : Bool := decide (dirSign up = s.sideSign)

/-- The four corners of a cube of odd level. -/
def oddCorner (c : Vertex) : Fin 4 → Vertex :=
  if c.level % 2 = 1 then
    ![c, cubeCorner c (true, true, false), cubeCorner c (true, false, true),
      cubeCorner c (false, true, true)]
  else
    ![cubeCorner c (true, false, false), cubeCorner c (false, true, false),
      cubeCorner c (false, false, true), cubeCorner c (true, true, true)]

/-- The faces of a cube with the side on which it lies. -/
def cubeFace (c : Vertex) : Fin 6 → Square × Bool :=
  ![(⟨c, .xy⟩, true), (⟨⟨c.x, c.y, c.z + 1⟩, .xy⟩, false),
    (⟨c, .xz⟩, true), (⟨⟨c.x, c.y + 1, c.z⟩, .xz⟩, false),
    (⟨c, .yz⟩, true), (⟨⟨c.x + 1, c.y, c.z⟩, .yz⟩, false)]

/-- A cube lies on the given side of each of its faces. -/
theorem cubeOn_cubeFace (c : Vertex) (f : Fin 6) :
    (cubeFace c f).1.cubeOn (cubeFace c f).2 = c := by
  fin_cases f <;> simp [cubeFace, Square.cubeOn, Plane.normal]

/-- Every square is a face of the cube on either side of it. -/
theorem exists_cubeFace_eq (s : Square) (up : Bool) :
    ∃ f, cubeFace (s.cubeOn up) f = (s, up) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> cases up
  exacts [⟨1, by simp [cubeFace, Square.cubeOn, Plane.normal]⟩,
    ⟨0, by simp [cubeFace, Square.cubeOn]⟩,
    ⟨3, by simp [cubeFace, Square.cubeOn, Plane.normal]⟩,
    ⟨2, by simp [cubeFace, Square.cubeOn]⟩,
    ⟨5, by simp [cubeFace, Square.cubeOn, Plane.normal]⟩,
    ⟨4, by simp [cubeFace, Square.cubeOn]⟩]

/-- The odd corners move with the cube. -/
theorem oddCorner_translate {d : Vertex} (hl : d.level % 2 = 0) (c : Vertex) (i : Fin 4) :
    oddCorner (d.translate c) i = d.translate (oddCorner c i) := by
  have e : (d.translate c).level % 2 = c.level % 2 := by
    simp only [Vertex.translate, Vertex.level] at *
    omega
  unfold oddCorner
  rw [e]
  split_ifs <;> fin_cases i <;> simp [cubeCorner, Vertex.translate] <;> omega

/-- The faces move with the cube. -/
theorem cubeFace_translate (d c : Vertex) (f : Fin 6) :
    cubeFace (d.translate c) f = ((cubeFace c f).1.translate d, (cubeFace c f).2) := by
  fin_cases f <;> simp [cubeFace, Square.translate, Vertex.translate] <;> omega

/-- Four cubes with all parities. -/
def modelCube (p : Bool × Bool) : Vertex :=
  ⟨if xor p.1 p.2 then 1 else 0, 0, if p.2 then 1 else 0⟩

/-- Every cube is a model cube moved by an even translation. -/
theorem exists_eq_translate_modelCube (c : Vertex) :
    ∃ p, ∃ d : Vertex, d.z % 2 = 0 ∧ d.level % 2 = 0 ∧ c = d.translate (modelCube p) := by
  obtain ⟨x, y, z⟩ := c
  rcases Int.emod_two_eq z with hz | hz <;> rcases Int.emod_two_eq (x + y + z) with hp | hp
  · exact ⟨(false, false), ⟨x, y, z⟩, hz, hp, by simp [modelCube, Vertex.translate]⟩
  · refine ⟨(true, false), ⟨x - 1, y, z⟩, hz, ?_, by simp [modelCube, Vertex.translate]⟩
    show (x - 1 + y + z) % 2 = 0
    omega
  · refine ⟨(false, true), ⟨x - 1, y, z - 1⟩, ?_, ?_, by simp [modelCube, Vertex.translate]⟩
    · show (z - 1) % 2 = 0
      omega
    · show (x - 1 + y + (z - 1)) % 2 = 0
      omega
  · refine ⟨(true, true), ⟨x, y, z - 1⟩, ?_, ?_, by simp [modelCube, Vertex.translate]⟩
    · show (z - 1) % 2 = 0
      omega
    · show (x + y + (z - 1)) % 2 = 0
      omega

/-- The faces of a model cube join its odd corners. -/
theorem cubeFace_rows_model :
    ∀ p : Bool × Bool, ∀ f : Fin 6, ∃ i j : Fin 4, i ≠ j ∧
      (cubeFace (modelCube p) f).1.rowStart = oddCorner (modelCube p) i ∧
      (cubeFace (modelCube p) f).1.rowStop = oddCorner (modelCube p) j := by
  decide +kernel

/-- The faces of a cube join its odd corners. -/
theorem cubeFace_rows (c : Vertex) (f : Fin 6) : ∃ i j : Fin 4, i ≠ j ∧
    (cubeFace c f).1.rowStart = oddCorner c i ∧ (cubeFace c f).1.rowStop = oddCorner c j := by
  obtain ⟨p, d, hd, hl, rfl⟩ := exists_eq_translate_modelCube c
  obtain ⟨i, j, hij, h, h'⟩ := cubeFace_rows_model p f
  obtain ⟨-, -, h₁, h₂⟩ := Square.ends_translate (cubeFace (modelCube p) f).1 hd hl
  exact ⟨i, j, hij, by rw [cubeFace_translate, oddCorner_translate hl, h₁, h],
    by rw [cubeFace_translate, oddCorner_translate hl, h₂, h']⟩

/-- Two odd corners of a model cube bound just one face. -/
theorem exists_cubeFace_model :
    ∀ p : Bool × Bool, ∀ i j : Fin 4, i ≠ j → ∃ f : Fin 6,
      ∀ f', (({(cubeFace (modelCube p) f').1.rowStart, (cubeFace (modelCube p) f').1.rowStop} :
          Finset Vertex) = {oddCorner (modelCube p) i, oddCorner (modelCube p) j}) ↔ f' = f := by
  decide +kernel

/-- Two odd corners of a cube bound just one face. -/
theorem exists_cubeFace (c : Vertex) {i j : Fin 4} (hij : i ≠ j) : ∃ f : Fin 6,
    ∀ f', (({(cubeFace c f').1.rowStart, (cubeFace c f').1.rowStop} : Finset Vertex) =
        {oddCorner c i, oddCorner c j}) ↔ f' = f := by
  obtain ⟨p, d, hd, hl, rfl⟩ := exists_eq_translate_modelCube c
  obtain ⟨f, hf⟩ := exists_cubeFace_model p i j hij
  refine ⟨f, fun f' => ?_⟩
  obtain ⟨-, -, h₁, h₂⟩ := Square.ends_translate (cubeFace (modelCube p) f').1 hd hl
  rw [cubeFace_translate, oddCorner_translate hl, oddCorner_translate hl, h₁, h₂, ← hf f']
  have hpair : ∀ u v : Vertex,
      ({d.translate u, d.translate v} : Finset Vertex) = ({u, v} : Finset Vertex).image d.translate :=
    fun u v => by simp
  rw [hpair, hpair, (Finset.image_injective fun v w => (translate_inj d v w).1).eq_iff]

/-- Three odd corners of a model cube are the rows of the triangle of an octant in it, whose
squares are faces of the cube seen from its side. -/
theorem exists_octant_model :
    ∀ p : Bool × Bool, ∀ k : Fin 4, ∃ o : Octant, ∃ i : Bool × Bool × Bool,
      (cubeCorner (modelCube p) i).level % 2 = 0 ∧
      (∀ m : Fin 3, ∃ f : Fin 6, (cubeFace (modelCube p) f).1 =
          octantSquare (cubeCorner (modelCube p) i) o m ∧
        octantSide (cubeCorner (modelCube p) i) o m =
          (cubeFace (modelCube p) f).1.corrected (cubeFace (modelCube p) f).2) ∧
      ∃ q : Fin 3 → Fin 4, (∀ m, octantRow (cubeCorner (modelCube p) i) o m =
          oddCorner (modelCube p) (q m)) ∧ ∀ m, m ≠ k ↔ ∃ r, q r = m := by
  decide +kernel

/-- Three odd corners of a cube are the rows of the triangle of an octant in it, whose squares
are faces of the cube seen from its side. -/
theorem exists_octant (c : Vertex) (k : Fin 4) :
    ∃ a : Vertex, a.level % 2 = 0 ∧ ∃ o : Octant,
      (∀ m : Fin 3, ∃ f : Fin 6, (cubeFace c f).1 = octantSquare a o m ∧
        octantSide a o m = (cubeFace c f).1.corrected (cubeFace c f).2) ∧
      ∃ q : Fin 3 → Fin 4, (∀ m, octantRow a o m = oddCorner c (q m)) ∧
        ∀ m, m ≠ k ↔ ∃ r, q r = m := by
  obtain ⟨p, d, hd, hl, rfl⟩ := exists_eq_translate_modelCube c
  obtain ⟨o, i, ha, hf, q, hq, hk⟩ := exists_octant_model p k
  refine ⟨d.translate (cubeCorner (modelCube p) i), ?_, o, fun m => ?_, q, fun m => ?_, hk⟩
  · simp only [Vertex.translate, Vertex.level] at *
    omega
  · obtain ⟨f, h₁, h₂⟩ := hf m
    have hss : ∀ s : Square, (s.translate d).sideSign = s.sideSign := fun s => by
      obtain ⟨e₁, e₂, e₃, -⟩ := s.ends_translate hd hl
      simp only [Square.sideSign, e₁, e₂, e₃, Vertex.translate, add_sub_add_right_eq_sub]
      rfl
    refine ⟨f, ?_, ?_⟩
    · rw [cubeFace_translate, octantSquare_translate, h₁]
    · rw [cubeFace_translate]
      simp only [octantSide, Square.corrected, octantSquare_translate, hss] at h₂ ⊢
      exact h₂
  · rw [octantRow_translate, oddCorner_translate hl, hq]

end Grid.Cubical
