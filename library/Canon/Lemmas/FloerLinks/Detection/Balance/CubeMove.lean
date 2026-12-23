/-
The squares of a chain when cubes move across a sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Split
import Canon.Lemmas.Grid.CubicalTiles.Cube

/-!
# Moving cubes across a sheet

When some cubes change their region, their outer faces in the sheet between the two regions give
way to the others off the squares of lower levels.

## Main definitions

* `FloerLinks.Detection.cubeMove`, `moveSign`, `moveLevel`: squares, signs and levels after a
  move.
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The squares between cubes of the set and the others. -/
def outerFaces (K : Finset Vertex) : Finset Square :=
  (K.biUnion fun c => Finset.univ.image fun f => (cubeFace c f).1).filter
    fun s => ¬(s.cubeOn true ∈ K ↔ s.cubeOn false ∈ K)

/-- The squares after the cubes of `K` have moved across the level `m`. -/
def cubeMove (X : Finset Square) (lev : Square → ℕ) (m : ℕ) (K : Finset Vertex) : Finset Square :=
  (X.filter fun s => ¬(s ∈ outerFaces K ∧ lev s = m)) ∪ (outerFaces K).filter fun s => s ∉ X

/-- The signs after a move: on new faces the cubes are on the given side, `true` for the positive
one. -/
def moveSign (X : Finset Square) (τ : Square → ℤˣ) (K : Finset Vertex) (pos : Bool) (s : Square) :
    ℤˣ :=
  if s ∈ X then τ s else sideSign (fun d => if pos then decide (d ∈ K) else decide (d ∉ K)) s

/-- The levels after a move. -/
def moveLevel (X : Finset Square) (lev : Square → ℕ) (m : ℕ) (s : Square) : ℕ :=
  if s ∈ X then lev s else m

/-- An outer face has one of its two cubes in the set. -/
theorem mem_outerFaces {K : Finset Vertex} {s : Square} :
    s ∈ outerFaces K ↔ ¬(s.cubeOn true ∈ K ↔ s.cubeOn false ∈ K) := by
  simp only [outerFaces, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨up, hup⟩ : ∃ up, s.cubeOn up ∈ K := by
    by_contra hn
    push Not at hn
    exact h (iff_of_false (hn true) (hn false))
  obtain ⟨f, hf⟩ := exists_cubeFace_eq s up
  exact ⟨_, hup, f, by rw [hf]⟩

end FloerLinks.Detection
