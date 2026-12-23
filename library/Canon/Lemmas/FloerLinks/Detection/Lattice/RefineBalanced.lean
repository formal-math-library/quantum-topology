/-
Lemmas only: refining the lattice keeps layouts balanced.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary
import Canon.Lemmas.FloerLinks.Detection.Lattice.Refine
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineRegular

/-!
# Balanced layouts after refinement

The four squares at an edge of the fine lattice subdivide the four at the coarse edge over it, or,
when the fine edge is inside a coarse square, two of them subdivide that square and enter its
boundary with opposite signs.  So the boundary of a level of subdivided squares is the subdivided
boundary, and balance is kept.

## Main results

* `FloerLinks.Lattice.isSubsquare_edgeSquare_iff`: the coarse squares over those at an edge.
* `FloerLinks.Lattice.sum_refine_boundary`: the boundary of subdivided squares at an edge.
* `FloerLinks.Lattice.Layout.IsBalanced.refine`: balance is kept.
-/

open Grid.Cubical
open FloerLinks.Detection (backStep sidePlane edgeSquare boundary_swap sum_boundary_axis
  exists_edgeSquare exists_axis_of_adjacent adjacent_of_boundary_ne_zero
  orientation_mul_boundary_edgeSquare)

namespace FloerLinks.Lattice

/-- The octant ahead of an edge, or behind it on the normal of the other side plane. -/
def edgeOctant (P : Plane) (q b : Bool) : Octant :=
  if b then Octant.flip (true, true, true) (sidePlane P !q) else (true, true, true)

/-- The squares at an edge are faces of octants at its first end. -/
theorem edgeSquare_eq_octantFace (P : Plane) (a : Vertex) (q b : Bool) :
    edgeSquare P a q b = octantFace a (edgeOctant P q b) (sidePlane P q) := by
  cases P <;> cases q <;> cases b <;>
    simp [edgeSquare, edgeOctant, sidePlane, backStep, octantFace, Octant.flip, Plane.normal]

variable {M : ℕ} {P : Plane} {a : Vertex}

open Classical in
/-- **The coarse squares over the squares at an edge.** -/
theorem isSubsquare_edgeSquare_iff (hM : 0 < M) (s : Square) (q b : Bool) :
    IsSubsquare M s (edgeSquare P a q b) ↔ OnCoarse M a (sidePlane P q) ∧
      s = edgeSquare P (coarseCube M a) q (b && decide (OnCoarse M a (sidePlane P !q))) := by
  rw [edgeSquare_eq_octantFace, isSubsquare_octantFace_iff hM, edgeSquare_eq_octantFace,
    show coarseOctant M a (edgeOctant P q b) =
      edgeOctant P q (b && decide (OnCoarse M a (sidePlane P !q))) from by
    cases P <;> cases q <;> cases b <;>
      simp [coarseOctant, edgeOctant, OnCoarse, coordinate, sidePlane, Octant.flip] <;>
      split_ifs <;> simp_all]

/-- Squares in parallel planes at an edge enter its boundary with the sign of being ahead. -/
theorem boundary_edgeSquare (P : Plane) (a : Vertex) (q b : Bool) :
    (edgeSquare P a q b).boundary a (P.normal.translate a) =
      (sidePlane P q).orientation * if q = b then 1 else -1 := by
  rw [← orientation_mul_boundary_edgeSquare P a q b, ← mul_assoc]
  cases P <;> cases q <;> cases b <;> simp [edgeSquare, sidePlane, Plane.orientation]

open Classical in
/-- A weight on coarse squares as one on the squares subdividing them. -/
noncomputable def refinedWeight (M : ℕ) (z : Square → ℤ) (s' : Square) : ℤ :=
  if h : ∃ s, IsSubsquare M s s' then z h.choose else 0

/-- The weight of a subdividing square. -/
theorem refinedWeight_eq (hM : 0 < M) {s s' : Square} (z : Square → ℤ) (h : IsSubsquare M s s') :
    refinedWeight M z s' = z s := by
  have he : ∃ s, IsSubsquare M s s' := ⟨s, h⟩
  rw [refinedWeight, dif_pos he, IsSubsquare.eq hM he.choose_spec h]

open Classical in
/-- The weights of the squares at a fine edge. -/
theorem refinedWeight_edgeSquare (hM : 0 < M) (z : Square → ℤ) (q b : Bool) :
    refinedWeight M z (edgeSquare P a q b) = if OnCoarse M a (sidePlane P q) then
      z (edgeSquare P (coarseCube M a) q (b && decide (OnCoarse M a (sidePlane P !q)))) else 0 := by
  split_ifs with h
  · exact refinedWeight_eq hM z ((isSubsquare_edgeSquare_iff hM _ q b).2 ⟨h, rfl⟩)
  · exact dif_neg fun ⟨s, hs⟩ => h ((isSubsquare_edgeSquare_iff hM s q b).1 hs).1

/-- Away from the coarse edges the boundary of subdivided squares cancels, on them it is the
boundary of the coarse squares. -/
theorem sum_refine_boundary (hM : 0 < M) (z : Square → ℤ) :
    ∑ i : Bool × Bool, refinedWeight M z (edgeSquare P a i.1 i.2) *
        (edgeSquare P a i.1 i.2).boundary a (P.normal.translate a) =
      open scoped Classical in
      if OnCoarse M a (sidePlane P true) ∧ OnCoarse M a (sidePlane P false) then
        ∑ i : Bool × Bool, z (edgeSquare P (coarseCube M a) i.1 i.2) *
          (edgeSquare P (coarseCube M a) i.1 i.2).boundary (coarseCube M a)
            (P.normal.translate (coarseCube M a))
      else 0 := by
  classical
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, refinedWeight_edgeSquare hM,
    boundary_edgeSquare]
  by_cases h₁ : OnCoarse M a (sidePlane P true) <;>
    by_cases h₂ : OnCoarse M a (sidePlane P false) <;> simp [h₁, h₂]

/-- Both ways round an edge a weighted sum of boundaries is zero or not together. -/
theorem sum_boundary_eq_zero_swap {F : Finset Square} (z : Square → ℤ) {u v : Vertex}
    (h : ∑ s ∈ F, z s * s.boundary u v = 0) : ∑ s ∈ F, z s * s.boundary v u = 0 := by
  simp only [boundary_swap _ u v, mul_neg, Finset.sum_neg_distrib, h, neg_zero]

namespace Layout

variable {L L' : Layout}

open Classical in
/-- **Refining keeps balance.** -/
theorem IsBalanced.refine (h : L.IsBalanced) (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hkeep : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' →
      L'.neg s' = L.neg s ∧ L'.level s' = L.level s) :
    L'.IsBalanced := by
  intro j hj u v hlow
  by_cases hadj : Adjacent u v
  swap
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_contra hne
    exact hadj (adjacent_of_boundary_ne_zero fun e => hne (by rw [e, mul_zero]))
  have horient : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' →
      L'.orientation s' = L.orientation s := fun s hs s' hsub => by
    have hn : s'.negSide 1 = s.negSide 1 := by simp [Square.negSide, hsub.1]
    simp [orientation, (hkeep s hs s' hsub).1, hn]
  have key : ∀ (P : Plane) (a : Vertex),
      (∀ s ∈ L'.squares, L'.level s < j → s.boundary a (P.normal.translate a) = 0) →
      ∑ s ∈ L'.squares.filter (fun s => L'.level s = j),
        (L'.orientation s : ℤ) * s.boundary a (P.normal.translate a) = 0 := by
    intro P a hlow
    let z : Square → ℤ := fun s =>
      if s ∈ L.squares ∧ L.level s = j then (L.orientation s : ℤ) else 0
    have hz : ∀ s', refinedWeight M z s' =
        if s' ∈ L'.squares ∧ L'.level s' = j then (L'.orientation s' : ℤ) else 0 := fun s' => by
      by_cases hex : ∃ s, IsSubsquare M s s'
      · obtain ⟨s, hs⟩ := hex
        rw [refinedWeight_eq hM z hs]
        by_cases hm : s ∈ L.squares
        · have hm' : s' ∈ L'.squares := (hS s').2 ⟨s, hm, hs⟩
          simp only [z, hm, hm', true_and, (hkeep s hm s' hs).2, horient s hm s' hs]
        · have hm' : s' ∉ L'.squares := fun h' => by
            obtain ⟨t, ht, hts⟩ := (hS s').1 h'
            exact hm (IsSubsquare.eq hM hts hs ▸ ht)
          simp [z, hm, hm']
      · rw [refinedWeight, dif_neg hex, if_neg fun h' => hex ?_]
        obtain ⟨t, -, hts⟩ := (hS s').1 h'.1
        exact ⟨t, hts⟩
    rw [Finset.sum_congr rfl fun s hs => by
        rw [show (L'.orientation s : ℤ) = refinedWeight M z s from by
          rw [hz, if_pos (Finset.mem_filter.1 hs)]],
      sum_boundary_axis (refinedWeight M z) P a fun s hs => by
        rw [hz] at hs
        exact Finset.mem_filter.2 (by_contra fun hn => hs (by simp [hn])),
      sum_refine_boundary hM]
    split_ifs with hon
    swap
    · rfl
    rw [← sum_boundary_axis (F := L.squares.filter fun s => L.level s = j) z P (coarseCube M a)
      fun s hs => Finset.mem_filter.2 (by_contra fun hn => hs (by simp [z, hn]))]
    rw [Finset.sum_congr rfl fun s hs => by
      rw [show z s = (L.orientation s : ℤ) from if_pos (Finset.mem_filter.1 hs)]]
    refine h j hj _ _ fun s hs hlev => ?_
    by_contra hne
    obtain ⟨q, b, rfl⟩ := exists_edgeSquare hne
    have hboth : ∀ r, OnCoarse M a (sidePlane P r) := fun r => by cases r <;> simp [hon.1, hon.2]
    have hsub : IsSubsquare M (edgeSquare P (coarseCube M a) q b) (edgeSquare P a q b) :=
      (isSubsquare_edgeSquare_iff hM _ q b).2 ⟨hboth q, by simp [hboth]⟩
    refine hne ?_
    rw [boundary_edgeSquare, ← boundary_edgeSquare P a q b]
    exact hlow _ ((hS _).2 ⟨_, hs, hsub⟩) (by rw [(hkeep _ hs _ hsub).2]; exact hlev)
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent hadj
  · exact key P u hlow
  · exact sum_boundary_eq_zero_swap _ (key P v fun s hs hl => by
      rw [boundary_swap s (P.normal.translate v) v, hlow s hs hl, neg_zero])

end Layout

end FloerLinks.Lattice
