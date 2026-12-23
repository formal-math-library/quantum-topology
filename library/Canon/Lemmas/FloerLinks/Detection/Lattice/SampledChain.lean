/-
Lemmas only: a finished sampled layout is a sampled chain in a box.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled

/-!
# Sampled chains from sampled layouts

The squares of a layout are finitely many, so some box has them inside and goes on beyond all
their vertices.  In it a sampled balanced layout with exact regions on both sides is a sampled
chain with balanced levels, with a curve that is empty only if there are no squares.

## Main results

* `FloerLinks.Lattice.Layout.exists_margin_box`
* `FloerLinks.Lattice.Layout.IsSampled.exists_isSampledChain`
-/

open Grid.Cubical
open FloerLinks.Detection (edgeSign squareVertices mem_squareVertices IsSampledChain)

namespace FloerLinks.Lattice

namespace Layout

variable {L : Layout} {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- Some box has the squares of a layout inside and goes on beyond all their vertices. -/
theorem exists_margin_box (L : Layout) :
    ∃ lo hi : Vertex, (∀ s ∈ L.squares, s.IsInner lo hi) ∧
      ∀ s ∈ L.squares, ∀ v ∈ squareVertices s, ∀ o, IsBoxCube lo hi (octantCube v o) := by
  classical
  set V := L.squares.biUnion squareVertices
  set n : ℤ := ((V.sup fun v => max v.x.natAbs (max v.y.natAbs v.z.natAbs) : ℕ) : ℤ)
  have key : ∀ v ∈ V, -n ≤ v.x ∧ v.x ≤ n ∧ -n ≤ v.y ∧ v.y ≤ n ∧ -n ≤ v.z ∧ v.z ≤ n := by
    intro v hv
    have h : max v.x.natAbs (max v.y.natAbs v.z.natAbs) ≤ V.sup fun v =>
        max v.x.natAbs (max v.y.natAbs v.z.natAbs) :=
      Finset.le_sup (f := fun v : Vertex => max v.x.natAbs (max v.y.natAbs v.z.natAbs)) hv
    simp only [max_le_iff] at h
    omega
  refine ⟨⟨-n - 1, -n - 1, -n - 1⟩, ⟨n + 1, n + 1, n + 1⟩, fun s hs up => ?_,
    fun s hs v hv o => ?_⟩
  · have := key s.base (Finset.mem_biUnion.2 ⟨s, hs, mem_squareVertices.2 (.inl rfl)⟩)
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> cases up <;>
      simp [IsBoxCube, Square.cubeOn, Plane.normal] at this ⊢ <;> omega
  · have := key v (Finset.mem_biUnion.2 ⟨s, hs, hv⟩)
    obtain ⟨a, b, c⟩ := o
    cases a <;> cases b <;> cases c <;> simp [IsBoxCube, octantCube] at this ⊢ <;> omega

/-- The curve of a sampled layout with squares is not empty. -/
theorem IsSampledAt.curve_nonempty (h : L.IsSampledAt K S next) (hne : L.squares.Nonempty) :
    S.Nonempty := by
  obtain ⟨r, u, v, hc, -, -⟩ := h.reach ⟨_, hne.choose_spec⟩
  refine Finset.nonempty_iff_ne_empty.2 fun hS => hc ?_
  simp [curveChain, hS]

/-- **A sampled balanced layout whose regions are exact on both sides is a sampled chain
with balanced levels** in some box. -/
theorem IsSampled.exists_isSampledChain (h : L.IsSampled K) (hreg : L.IsRegular)
    (hbal : L.IsBalanced) (hne : L.squares.Nonempty)
    (hexact : ∀ lo hi : Vertex, (∀ s ∈ L.squares, s.IsInner lo hi) →
      (∀ s ∈ L.squares, ∀ v ∈ squareVertices s, ∀ o, IsBoxCube lo hi (octantCube v o)) →
      ∀ b : Bool, ∀ A : Square → ℚ,
        (∀ v : Vertex, v.level % 2 = 1 → ∃ u : Vertex → ℚ,
          IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A u fun s => s.IsRowEnd v) →
        ∃ G, IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A G fun _ => True) :
    ∃ lo hi S next, S.Nonempty ∧
      IsSampledChain lo hi S next (fun t : L.squares => (t : Square))
        (fun t => L.orientation t) (fun t => L.level t) ∧
      ∀ j u v, curveChain S next u v = 0 →
        (∀ t : L.squares, L.level t < j → (t : Square).boundary u v = 0) →
        ∑ t ∈ Finset.univ.filter (fun t : L.squares => L.level t = j),
          edgeSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) t u v = 0 := by
  classical
  obtain ⟨lo, hi, hinner, hmargin⟩ := L.exists_margin_box
  obtain ⟨S, next, h⟩ := h
  refine ⟨lo, hi, S, next, h.curve_nonempty hne,
    h.isSampledChain hreg hinner hmargin (hexact lo hi hinner hmargin), fun j u v hc hl => ?_⟩
  have hsum : ∑ t ∈ Finset.univ.filter (fun t : L.squares => L.level t = j),
      edgeSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) t u v =
        ∑ s ∈ L.squares.filter (fun s => L.level s = j),
          (L.orientation s : ℤ) * s.boundary u v := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_coe_sort L.squares fun s =>
      if L.level s = j then (L.orientation s : ℤ) * s.boundary u v else 0
  rw [hsum]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [h.boundary u v, hc]
  · exact hbal j hj u v fun s hs => hl ⟨s, hs⟩

end Layout

end FloerLinks.Lattice
