/-
Lemmas only: the sides of a slab agree round the edges off the old sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout

/-!
# Edges of a split layout

The four cubes round an edge off the old sheets are in one sector at its lower end, so if the
cubes outside the slab agree on their side in every sector that sees the slab, no cube below is
next to one above at such an edge, and the split keeps balance.

## Main results

* `FloerLinks.Lattice.Layout.IsBalanced.split`
-/

open Grid.Cubical
open FloerLinks.Detection (edgeSquare sidePlane exists_edgeSquare exists_axis_of_adjacent
  adjacent_of_boundary_ne_zero boundary_swap orientation_mul_boundary_edgeSquare outerFaces
  mem_outerFaces)

namespace FloerLinks.Lattice

/-- Round an edge off the old sheets the four cubes are in one sector at its lower end. -/
theorem sameSector_edgeOctant {sheets : Set Square} {P : Plane} {a : Vertex}
    (h : ∀ q b, edgeSquare P a q b ∉ sheets) (q b : Bool) :
    SameSector sheets a (true, true, true) (edgeOctant P q b) ∧
      SameSector sheets a (true, true, true) ((edgeOctant P q b).flip (sidePlane P q)) := by
  have hn : ∀ q b, ¬IsExposed sheets a (edgeOctant P q b) (sidePlane P q) := fun q b he =>
    h q b (edgeSquare_eq_octantFace P a q b ▸ he)
  have h₁ : ∀ q b, SameSector sheets a (true, true, true) (edgeOctant P q b) := fun q b => by
    cases b
    · exact .refl
    · exact SameSector.flip (o := (true, true, true)) (hn (!q) false)
  exact ⟨h₁ q b, (h₁ q b).trans (SameSector.flip (hn q b))⟩

namespace Layout

/-- Agreement of the sides in the sectors at vertices gives agreement at the edges, as balance
needs. -/
theorem above_eq_of_edge {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool}
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    {u v : Vertex} (hold : ∀ s ∈ (L.refined M).squares, s.boundary u v = 0)
    (hnew : ∃ s ∈ outerFaces slab, s.boundary u v ≠ 0) (s : Square) (hs : s.boundary u v ≠ 0)
    (ht : s.cubeOn true ∉ slab) (hf : s.cubeOn false ∉ slab) :
    above (s.cubeOn true) = above (s.cubeOn false) := by
  have key : ∀ (P : Plane) (a : Vertex),
      (∀ t ∈ (L.refined M).squares, t.boundary a (P.normal.translate a) = 0) →
      (∃ t ∈ outerFaces slab, t.boundary a (P.normal.translate a) ≠ 0) →
      s.boundary a (P.normal.translate a) ≠ 0 →
      above (s.cubeOn true) = above (s.cubeOn false) := by
    intro P a hold ⟨t, htm, htb⟩ hsb
    have hoff : ∀ q b, edgeSquare P a q b ∉ (L.refined M).sheets := fun q b hm => by
      have := orientation_mul_boundary_edgeSquare P a q b
      rw [hold _ hm, mul_zero] at this
      split at this <;> simp at this
    have conn := fun q b => sameSector_edgeOctant hoff q b
    have cube : ∀ q b up, ∃ o, SameSector (L.refined M).sheets a (true, true, true) o ∧
        (edgeSquare P a q b).cubeOn up = octantCube a o := fun q b up => by
      rw [edgeSquare_eq_octantFace]
      rcases Bool.eq_or_eq_not up ((edgeOctant P q b).side (sidePlane P q)) with rfl | rfl
      exacts [⟨_, (conn q b).1, cubeOn_octantFace ..⟩, ⟨_, (conn q b).2, cubeOn_octantFace_not ..⟩]
    obtain ⟨q, b, rfl⟩ := exists_edgeSquare htb
    obtain ⟨q', b', rfl⟩ := exists_edgeSquare hsb
    obtain ⟨up, hup⟩ : ∃ up, (edgeSquare P a q b).cubeOn up ∈ slab := by
      by_contra hno
      push Not at hno
      exact (mem_outerFaces.1 htm) (iff_of_false (hno true) (hno false))
    obtain ⟨c, hc, ec⟩ := cube q b up
    obtain ⟨o₁, h₁, e₁⟩ := cube q' b' true
    obtain ⟨o₂, h₂, e₂⟩ := cube q' b' false
    rw [e₁] at ht
    rw [e₂] at hf
    rw [e₁, e₂]
    exact hside a o₁ o₂ c (hc.symm.trans h₁) (hc.symm.trans h₂) (ec ▸ hup) ht hf
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hs)
  · exact key P u hold hnew hs
  · exact key P v (fun t h => by rw [boundary_swap, hold t h, neg_zero])
      (hnew.imp fun t h => ⟨h.1, by rw [boundary_swap, neg_ne_zero]; exact h.2⟩)
      (by rw [boundary_swap, neg_ne_zero]; exact hs)

/-- **The split keeps balance** if the sides agree in the sectors that see the slab. -/
theorem IsBalanced.split {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool}
    (h : L.IsBalanced) (hM : 0 < M)
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b)) :
    (L.split M slab above).IsBalanced :=
  isBalanced_split hM h fun _ _ hold hnew s hs ht hf =>
    above_eq_of_edge hside hold hnew s hs ht hf

end Layout

end FloerLinks.Lattice
