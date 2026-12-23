/-
Lemmas only: negative sides in the sectors at an odd vertex.
-/
import Canon.Lemmas.Grid.CubicalTiles.CubeExactness
import Canon.Lemmas.FloerLinks.Detection.Lattice.Acute

/-!
# Negative sides at odd vertices

At an odd vertex every cube reaches a negative side without crossing a sheet when the sides that
are not negative do; this is the clause of `Grid.Cubical.IsExactSide` at one vertex.  The octants at
the vertex and their faces give the cubes and squares that the clause speaks of.

* `FloerLinks.exists_joined_negative`: the clause from the sides that are not negative.
* `FloerLinks.reflTransGen_joined_of_sameSector`: octants of one sector have joined cubes.
-/

open Grid.Cubical

namespace FloerLinks

variable {lo hi : Vertex} {sheets : Set Square} {neg : Square → Bool} {v : Vertex}

/-- A cube at an odd vertex of a sheet reaches a negative side there when the sides that are not
negative do. -/
theorem exists_joined_negative (hv : v.level % 2 = 1) (hinner : ∀ s ∈ sheets, s.IsInner lo hi)
    (hpos : ∀ s ∈ sheets, s.IsRowEnd v → ∃ s' ∈ sheets, s'.IsRowEnd v ∧
      Relation.ReflTransGen (Joined lo hi sheets v) (s.cubeOn (!neg s)) (s'.cubeOn (neg s')))
    {s₀ : Square} (h₀ : s₀ ∈ sheets) (he₀ : s₀.IsRowEnd v) {c : Vertex}
    (hc : IsBoxCube lo hi c) (hcv : HasCorner c v) :
    ∃ s' ∈ sheets, s'.IsRowEnd v ∧
      Relation.ReflTransGen (Joined lo hi sheets v) c (s'.cubeOn (neg s')) := by
  have hpath := reflTransGen_joined (sheets := (∅ : Set Square)) hv (fun _ h => h.elim) hc
    (hinner _ h₀ (neg s₀)) hcv (s₀.hasCorner_cubeOn (neg s₀) he₀)
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨s₀, h₀, he₀, .refl⟩
  | @head a b hab _ ih =>
    obtain ⟨s, -, hs, hend, up, rfl, rfl⟩ := hab
    by_cases hmem : s ∈ sheets
    · rcases Bool.eq_or_eq_not up (neg s) with rfl | rfl
      · exact ⟨s, hmem, hend, .refl⟩
      · exact hpos s hmem hend
    · obtain ⟨s', h', he', hr⟩ := ih (hs _) (s.hasCorner_cubeOn _ hend)
      exact ⟨s', h', he', .head ⟨s, hmem, hs, hend, up, rfl, rfl⟩ hr⟩

open FloerLinks.Lattice

/-- The faces of the octants at an odd vertex have it as a row end. -/
theorem isRowEnd_octantFace (hv : v.level % 2 = 1) (o : Lattice.Octant) (p : Plane) :
    (octantFace v o p).IsRowEnd v := by
  refine Square.isRowEnd_of_vertex _ hv ?_
  obtain ⟨a, b, c⟩ := o
  cases p <;> cases a <;> cases b <;> cases c <;>
    simp [octantFace, Square.top, Square.middle₁, Square.middle₂, Vertex.ext_iff]

/-- A square with a vertex at `v`, seen from a side, is the face of an octant there. -/
theorem exists_octantFace_eq {s : Square}
    (h : v = s.base ∨ v = s.top ∨ v = s.middle₁ ∨ v = s.middle₂) (up : Bool) :
    ∃ o : Lattice.Octant, octantFace v o s.plane = s ∧ o.side s.plane = up ∧
      octantCube v o = s.cubeOn up := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  suffices ∃ o : Lattice.Octant, octantFace v o p = ⟨⟨x, y, z⟩, p⟩ ∧ o.side p = up by
    obtain ⟨o, hf, hs⟩ := this
    exact ⟨o, hf, hs, by rw [← cubeOn_octantFace v o p, hf, hs]⟩
  refine ⟨(if p = .yz then up else decide (v.x = x), if p = .xz then up else decide (v.y = y),
    if p = .xy then up else decide (v.z = z)), ?_, ?_⟩
  · rcases h with rfl | rfl | rfl | rfl <;> cases p <;>
      simp [octantFace, Square.top, Square.middle₁, Square.middle₂]
  · cases p <;> simp [Lattice.Octant.side]

/-- A row end is a vertex. -/
theorem eq_vertex_of_isRowEnd {s : Square} (h : s.IsRowEnd v) :
    v = s.base ∨ v = s.top ∨ v = s.middle₁ ∨ v = s.middle₂ :=
  s.vertex_of_hasCorner (s.hasCorner_cubeOn true h) (s.hasCorner_cubeOn false h)

/-- Octants in one sector at an inner odd vertex have joined cubes. -/
theorem reflTransGen_joined_of_sameSector (hv : v.level % 2 = 1)
    (hbox : ∀ o, IsBoxCube lo hi (octantCube v o)) {o o' : Lattice.Octant}
    (h : SameSector sheets v o o') :
    Relation.ReflTransGen (Joined lo hi sheets v) (octantCube v o) (octantCube v o') := by
  refine Relation.ReflTransGen.lift (octantCube v) (fun a b hab => ?_) o o' h
  obtain ⟨p, hp, rfl⟩ := hab
  refine ⟨octantFace v a p, hp, fun up => ?_, isRowEnd_octantFace hv a p, a.side p,
    (cubeOn_octantFace v a p).symm, ?_⟩
  · rcases Bool.eq_or_eq_not up (a.side p) with rfl | rfl
    · rw [cubeOn_octantFace]
      exact hbox a
    · rw [← octantFace_flip, ← Lattice.Octant.side_flip_self, cubeOn_octantFace]
      exact hbox _
  · rw [← octantFace_flip v a p, ← Lattice.Octant.side_flip_self, cubeOn_octantFace]

end FloerLinks
