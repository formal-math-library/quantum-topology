/-
Lemmas only: a layout split by a slab of cubes in a refined lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CubeMove
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineBalanced
import Canon.Lemmas.FloerLinks.Detection.Lattice.Refine

/-!
# Splitting a layout by a slab

A sheet is inserted in a layout as the two sides of a slab.  The lattice is refined, the old
squares are subdivided, and the squares between a finite set of cubes, the slab, and the cubes
round it become new squares of one level above the old ones.  Every cube outside the slab is
called above or below it; across a new square the upper side of the sheet is negative, so a new
square shows the slab its positive side exactly when the cube across it is above.

## Main definitions

* `FloerLinks.Lattice.Layout.refined`: the subdivided layout.
* `FloerLinks.Lattice.Layout.split`: the layout split by a slab.

## Main results

* `FloerLinks.Lattice.Layout.isExtension_split`, `FloerLinks.Lattice.Layout.isBalanced_split`
-/

open Grid.Cubical
open FloerLinks.Detection (coboundary outerFaces mem_outerFaces
  sum_coboundary_mul_boundary_eq_zero)

namespace FloerLinks.Lattice

variable {M : ℕ}

/-- The squares into which a square is subdivided. -/
def subsquares (M : ℕ) (s : Square) : Finset Square :=
  (Finset.range M ×ˢ Finset.range M).image fun t => ⟨match s.plane with
    | .xy => ⟨M * s.base.x + t.1, M * s.base.y + t.2, M * s.base.z⟩
    | .xz => ⟨M * s.base.x + t.1, M * s.base.y, M * s.base.z + t.2⟩
    | .yz => ⟨M * s.base.x, M * s.base.y + t.1, M * s.base.z + t.2⟩, s.plane⟩

/-- The square of the coarse lattice over a square of the fine one in a coarse plane. -/
def coarseSquare (M : ℕ) (s' : Square) : Square :=
  ⟨coarseCube M s'.base, s'.plane⟩

/-- The subdividing squares. -/
theorem mem_subsquares (hM : 0 < M) {s s' : Square} :
    s' ∈ subsquares M s ↔ IsSubsquare M s s' := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have key : ∀ a z : ℤ, a / M = z ↔ ∃ t, t < M ∧ a = M * z + (t : ℕ) := fun a z => by
    constructor
    · rintro rfl
      refine ⟨(a % M).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos a hM'
        omega
      · rw [Int.toNat_of_nonneg (Int.emod_nonneg a hM'.ne'), Int.mul_ediv_add_emod]
    · rintro ⟨t, ht, rfl⟩
      exact ((Int.ediv_emod_unique hM' (r := (t : ℤ))).2 ⟨add_comm _ _, by omega, by omega⟩).1
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := s'
  cases p <;> cases p' <;>
    simp [subsquares, IsSubsquare, key, Square.ext_iff, Vertex.ext_iff] <;> aesop

/-- The coarse square over a subdividing square. -/
theorem IsSubsquare.coarseSquare_eq (hM : 0 < M) {s s' : Square} (h : IsSubsquare M s s') :
    coarseSquare M s' = s := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := s'
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨rfl, h⟩ := h
  cases p' <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    simp_all [coarseSquare, coarseCube, Int.mul_ediv_cancel_left _ hM']

namespace Layout

variable (L : Layout)

/-- The layout on the refined lattice: every square is subdivided. -/
def refined (M : ℕ) : Layout where
  squares := L.squares.biUnion (subsquares M)
  neg s' := L.neg (coarseSquare M s')
  level s' := L.level (coarseSquare M s')

/-- A level above all levels of the layout. -/
def nextLevel : ℕ := L.squares.sup L.level + 1

/-- The layout split by a slab of cubes of the refined lattice, the upper side of the sheet being
the negative one. -/
def split (M : ℕ) (slab : Finset Vertex) (above : Vertex → Bool) : Layout where
  squares := (L.refined M).squares ∪ outerFaces slab
  neg s :=
    if s ∈ (L.refined M).squares then (L.refined M).neg s
    else if s.cubeOn true ∈ slab then !above (s.cubeOn false) else above (s.cubeOn true)
  level s := if s ∈ (L.refined M).squares then (L.refined M).level s else L.nextLevel

variable {L} {slab : Finset Vertex} {above : Vertex → Bool} {c₀ : Vertex}

/-- The squares of the refined layout subdivide those of the layout. -/
theorem mem_refined (hM : 0 < M) (s' : Square) :
    s' ∈ (L.refined M).sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s' := by
  simp [sheets, refined, mem_subsquares hM]

/-- The refined layout keeps negative sides and levels. -/
theorem refined_keep (hM : 0 < M) {s s' : Square} (h : IsSubsquare M s s') :
    (L.refined M).neg s' = L.neg s ∧ (L.refined M).level s' = L.level s := by
  simp [refined, h.coarseSquare_eq hM]

/-- The refined layout is balanced with the layout. -/
theorem IsBalanced.refined (h : L.IsBalanced) (hM : 0 < M) : (L.refined M).IsBalanced :=
  h.refine hM (mem_refined hM) fun _ _ _ hs => refined_keep hM hs

/-- The sheets after the split: subdivided ones and squares with one cube in the slab. -/
theorem mem_split {s : Square} :
    s ∈ (L.split M slab above).sheets ↔
      s ∈ (L.refined M).sheets ∨
        decide (s.cubeOn true ∈ slab) ≠ decide (s.cubeOn false ∈ slab) := by
  simp [sheets, split, mem_outerFaces]

/-- On subdivided squares the split layout has the old negative sides. -/
theorem split_neg_of_mem {s : Square} (h : s ∈ (L.refined M).sheets) :
    (L.split M slab above).neg s = (L.refined M).neg s :=
  if_pos h

/-- On new squares the upper side of the sheet is negative. -/
theorem split_neg_of_notMem {s : Square} (h : s ∉ (L.refined M).sheets) :
    (L.split M slab above).neg s =
      if s.cubeOn true ∈ slab then !above (s.cubeOn false) else above (s.cubeOn true) :=
  if_neg h

/-- The old levels are below the new one. -/
theorem level_lt_nextLevel {s : Square} (h : s ∈ L.squares) : L.level s < L.nextLevel :=
  Nat.lt_succ_of_le (Finset.le_sup (f := L.level) h)

/-- **The split layout extends the layout** if the slab lies in the region. -/
theorem isExtension_split (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c)) :
    L.IsExtension (L.split M slab above) M c₀ where
  pos := hM
  keep s hs s' hsub := by
    have hmem : s' ∈ (L.refined M).squares := (mem_refined hM s').2 ⟨s, hs, hsub⟩
    exact ⟨Finset.mem_union_left _ hmem, (if_pos hmem).trans (refined_keep hM hsub).1,
      (if_pos hmem).trans (refined_keep hM hsub).2⟩
  new s' hs' hold := by
    have hn : s' ∉ (L.refined M).squares := fun h => by
      obtain ⟨s, hs, hsub⟩ := (mem_refined hM s').1 h
      exact hold s hs hsub
    refine ⟨fun up => ?_, fun s hs => (level_lt_nextLevel hs).trans_le (if_neg hn).ge⟩
    have hout := (Finset.mem_union.1 hs').resolve_left hn
    obtain ⟨u, hu⟩ : ∃ u, s'.cubeOn u ∈ slab := by
      rw [mem_outerFaces] at hout
      by_contra hno
      push Not at hno
      exact hout (iff_of_false (hno true) (hno false))
    rcases Bool.eq_or_eq_not up u with rfl | rfl
    · exact hslab _ hu
    refine (hslab _ hu).trans ?_
    rcases exists_isSubsquare_or_coarseCube_eq hM s' with ⟨s, hsub⟩ | he
    · exact .single ⟨s, fun hs => hold s hs hsub, u, hsub.coarseCube_cubeOn hM u,
        hsub.coarseCube_cubeOn hM _⟩
    · cases u
      · rw [Bool.not_false, he]
      · rw [Bool.not_true, ← he]

/-- The height of a cube below the slab, in it or above it, decreasing upwards. -/
def slabHeight (slab : Finset Vertex) (above : Vertex → Bool) (c : Vertex) : ℤ :=
  if c ∈ slab then 0 else if above c then -1 else 1

/-- A new square enters the chain of its level as the change of height. -/
theorem orientation_split {s : Square} (hold : s ∉ (L.refined M).squares)
    (hs : s ∈ outerFaces slab) :
    ((L.split M slab above).orientation s : ℤ) = coboundary (slabHeight slab above) s := by
  have hneg := split_neg_of_notMem (L := L) (slab := slab) (above := above) hold
  rw [mem_outerFaces] at hs
  obtain ⟨b, p⟩ := s
  by_cases ht : (⟨b, p⟩ : Square).cubeOn true ∈ slab
  · have hf : (⟨b, p⟩ : Square).cubeOn false ∉ slab := fun h => hs (iff_of_true ht h)
    generalize ha : above (Square.cubeOn ⟨b, p⟩ false) = a at hneg
    cases p <;> cases a <;>
      simp [orientation, hneg, coboundary, slabHeight, ht, hf, ha, Square.negSide,
        Plane.orientation]
  · have hf : (⟨b, p⟩ : Square).cubeOn false ∈ slab := by_contra fun h => hs (iff_of_false ht h)
    generalize ha : above (Square.cubeOn ⟨b, p⟩ true) = a at hneg
    cases p <;> cases a <;>
      simp [orientation, hneg, coboundary, slabHeight, ht, hf, ha, Square.negSide,
        Plane.orientation]

/-- **The split keeps balance**, if at an edge of the new squares off the old ones no cube below
the slab is next to one above it. -/
theorem isBalanced_split (hM : 0 < M) (h : L.IsBalanced)
    (hnear : ∀ u v, (∀ s ∈ (L.refined M).squares, s.boundary u v = 0) →
      (∃ s ∈ outerFaces slab, s.boundary u v ≠ 0) → ∀ s : Square, s.boundary u v ≠ 0 →
        s.cubeOn true ∉ slab → s.cubeOn false ∉ slab →
          above (s.cubeOn true) = above (s.cubeOn false)) :
    (L.split M slab above).IsBalanced := by
  intro j hj u v hlow
  set R := (L.refined M).squares
  set L' := L.split M slab above
  have hlev : ∀ s ∈ R, L'.level s = (L.refined M).level s := fun s hs => if_pos hs
  have horient : ∀ s ∈ R, L'.orientation s = (L.refined M).orientation s := fun s hs => by
    simp [orientation, L', split_neg_of_mem hs]
  rcases eq_or_ne j L.nextLevel with rfl | hne
  · -- the new level: the coboundary of the heights
    have hR : ∀ s ∈ R, s.boundary u v = 0 := fun s hs => hlow s (Finset.mem_union_left _ hs) (by
      obtain ⟨t, ht, hsub⟩ := (mem_refined hM s).1 hs
      rw [hlev s hs, (refined_keep hM hsub).2]
      exact level_lt_nextLevel ht)
    by_cases hex : ∃ s ∈ outerFaces slab, s.boundary u v ≠ 0
    swap
    · refine Finset.sum_eq_zero fun s hs => ?_
      rcases Finset.mem_union.1 (Finset.mem_filter.1 hs).1 with hs | hs
      · rw [hR s hs, mul_zero]
      · rw [not_not.1 fun hb => hex ⟨s, hs, hb⟩, mul_zero]
    refine Eq.trans (Finset.sum_congr rfl fun s hs => ?_)
      (sum_coboundary_mul_boundary_eq_zero (slabHeight slab above) u v fun s hs => ?_)
    · by_cases hsR : s ∈ R
      · rw [hR s hsR, mul_zero, mul_zero]
      · rw [orientation_split hsR
          ((Finset.mem_union.1 (Finset.mem_filter.1 hs).1).resolve_left hsR)]
    · have hb : s.boundary u v ≠ 0 := fun e => hs (by rw [e, mul_zero])
      have hsR : s ∉ R := fun h => hb (hR s h)
      refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ (mem_outerFaces.2 fun hiff => hs ?_),
        if_neg hsR⟩
      by_cases ht : s.cubeOn true ∈ slab
      · simp [coboundary, slabHeight, ht, hiff.1 ht]
      · have hf : s.cubeOn false ∉ slab := fun h => ht (hiff.2 h)
        simp [coboundary, slabHeight, ht, hf, hnear u v hR hex s hb ht hf]
  · have e : L'.squares.filter (fun s => L'.level s = j) =
        R.filter fun s => (L.refined M).level s = j := by
      ext s
      by_cases hsR : s ∈ R
      · simp [L', split, R, hsR]
      · simp [L', split, R, hsR, hne.symm]
    rw [e, Finset.sum_congr rfl fun s hs => by rw [horient s (Finset.mem_filter.1 hs).1]]
    exact h.refined hM j hj u v fun s hs hl =>
      hlow s (Finset.mem_union_left _ hs) ((hlev s hs).symm ▸ hl)

end Layout

end FloerLinks.Lattice
