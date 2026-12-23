/-
Lemmas only: windows round the middles of the edges of a coarse lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.EvenMoves
import Canon.Lemmas.FloerLinks.Detection.Refinement.Squares

/-!
# Windows at refined edges

When the lattice is refined `13` times, the window of a coarse edge is the box of fine vertices
four to nine steps along the edge and at most three steps across it.  Different edges have disjoint
windows, and the middle square of each subdivided square meets none.

## Main definitions

* `FloerLinks.Detection.edgeWindow`

## Main results

* `FloerLinks.Detection.disjoint_edgeWindow`
* `FloerLinks.Detection.isOutside_centre`
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (coordinate)

variable {ι : Type*} {sq : ι → Square}

/-- The least coordinate of the window of an edge in a direction. -/
def windowLow (e : Vertex × Plane) (q : Plane) : ℤ :=
  13 * coordinate e.1 q + if q = e.2 then 4 else -3

/-- The greatest coordinate of the window of an edge in a direction. -/
def windowHigh (e : Vertex × Plane) (q : Plane) : ℤ :=
  13 * coordinate e.1 q + if q = e.2 then 9 else 3

/-- The window of the coarse edge from `e.1` one step along `e.2`. -/
noncomputable def edgeWindow (e : Vertex × Plane) : Finset Vertex :=
  (Icc (windowLow e .yz) (windowHigh e .yz) ×ˢ Icc (windowLow e .xz) (windowHigh e .xz) ×ˢ
    Icc (windowLow e .xy) (windowHigh e .xy)).image fun x => ⟨x.1, x.2.1, x.2.2⟩

/-- A vertex is in a window when its coordinates are. -/
theorem mem_edgeWindow {e : Vertex × Plane} {v : Vertex} :
    v ∈ edgeWindow e ↔
      ∀ q, windowLow e q ≤ coordinate v q ∧ coordinate v q ≤ windowHigh e q := by
  simp only [edgeWindow, mem_image, mem_product, mem_Icc, Prod.exists]
  refine ⟨?_, fun h => ⟨v.x, v.y, v.z, ⟨h .yz, h .xz, h .xy⟩, rfl⟩⟩
  rintro ⟨x, y, z, ⟨hx, hy, hz⟩, rfl⟩ q
  cases q
  exacts [hz, hy, hx]

/-- **Different edges have disjoint windows.** -/
theorem disjoint_edgeWindow {e e' : Vertex × Plane} (h : e ≠ e') :
    Disjoint (edgeWindow e) (edgeWindow e') := by
  refine disjoint_left.2 fun v hv hv' => h ?_
  rw [mem_edgeWindow] at hv hv'
  obtain ⟨⟨x, y, z⟩, P⟩ := e
  obtain ⟨⟨x', y', z'⟩, P'⟩ := e'
  have h₁ := hv .xy
  have h₂ := hv .xz
  have h₃ := hv .yz
  have h₄ := hv' .xy
  have h₅ := hv' .xz
  have h₆ := hv' .yz
  cases P <;> cases P' <;>
    simp [windowLow, windowHigh, coordinate] at h₁ h₂ h₃ h₄ h₅ h₆ <;>
    simp [Prod.ext_iff, Vertex.ext_iff] <;> omega

/-- **The middle square of a subdivided square meets no window.** -/
theorem isOutside_centre (t : ι) (e : Vertex × Plane) :
    IsOutside (edgeWindow e) (refinedSquare 13 sq (t, 6, 6)) := by
  refine ⟨_, mem_squareVertices.2 (.inl rfl), fun hw => ?_⟩
  rw [mem_edgeWindow] at hw
  obtain ⟨⟨x', y', z'⟩, P⟩ := e
  have h₁ := hw .xy
  have h₂ := hw .xz
  have h₃ := hw .yz
  revert h₁ h₂ h₃
  simp only [refinedSquare]
  generalize sq t = s
  obtain ⟨⟨a, b, c⟩, Q⟩ := s
  cases Q <;> cases P <;>
    simp [windowLow, windowHigh, coordinate, Square.shift, Square.corner, scaled] <;> omega

end FloerLinks.Detection
