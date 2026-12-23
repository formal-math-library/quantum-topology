/-
Move II on the dart wiring of a tangle diagram.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.BigonLocal
import Canon.Lemmas.KhovanovRozansky.Moves.FrameReduction

/-!
# Move II on the dart wiring of a tangle diagram

At a face with two sides of an oriented tangle diagram at which one strand is in front at both
crossings, the complex of the dart wiring is equivalent to the complex of the wiring in which
the two crossings are replaced by the arcs through them
(`KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_bigon`).

The strands at the face are directed in one of four ways, read in the frames of the two
crossings (`KhovanovRozansky.bigon_frame_cases`): both strands run from the first crossing to
the second, or both from the second to the first, or they run in opposite directions and the
face lies on the left of both crossings, or on the right of both.  In each case the two
crossings have opposite signs, and the reduction of a move to the local wiring of its crossings
brings the statement down to move II on the local wiring of two crossings in frame coordinates.

The calculus of wirings, locality and move II for two strands that cross twice are hypotheses,
so that this file depends on their statements only.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- The sign of a crossing, read at a dart whose position `u` in the frame of the crossing is
known: at the positions `0` and `2` the crossing is positive when the strand of the dart is
behind, at the positions `1` and `3` when it is in front. -/
theorem isPositive_eq_of_frame (D : TangleB.RawPD a b) (o : D.Orientation) (c : D.Crossing)
    (t u : ZMod 4) (h : t = Raw.outIndex o c + u) :
    Raw.isPositive D o c = (D.isOver (c, t) == decide (u = 1 ∨ u = 3)) := by
  subst h
  exact (by decide : ∀ (u j : ZMod 4) (v : Bool),
    (!(decide (j = 1 ∨ j = 3) == v)) =
      ((decide (j + u = 1 ∨ j + u = 3) == v) == decide (u = 1 ∨ u = 3)))
    u (Raw.outIndex o c) (D.oddOver c)

/-- The position of a dart of a crossing in the frame of the crossing, read off from the
directions of the strands at the dart and at the next one. -/
theorem eq_outIndex_add_of_out {D : TangleB.RawPD a b} (o : D.Orientation) (c : D.Crossing)
    (t : ZMod 4) :
    t = Raw.outIndex o c + (match o.out (Sum.inl (c, t)), o.out (Sum.inl (c, t + 1)) with
      | true, true => 0 | true, false => 1 | false, true => 3 | false, false => 2) := by
  have hopp : ∀ s : ZMod 4, o.out (Sum.inl (c, s + 2)) = !o.out (Sum.inl (c, s)) :=
    fun s => o.out_opp (c, s)
  have e1 : t + 1 + 2 = t + 3 := by ring
  have e2 : t + 3 + 1 = t := by
    rw [add_assoc, show ((3 : ZMod 4) + 1) = 0 from rfl, add_zero]
  have e3 : t + 2 + 1 = t + 3 := by ring
  have e4 : t + 1 + 1 = t + 2 := by ring
  cases hu : o.out (Sum.inl (c, t)) <;> cases hv : o.out (Sum.inl (c, t + 1))
  · have h2 : o.out (Sum.inl (c, t + 2)) = true := by rw [hopp, hu]; rfl
    have h3 : o.out (Sum.inl (c, t + 2 + 1)) = true := by rw [e3, ← e1, hopp, hv]; rfl
    rw [outIndex_eq_of_out o c (t + 2) h2 h3]
    show t = t + 2 + 2
    rw [add_assoc, show ((2 : ZMod 4) + 2) = 0 from rfl, add_zero]
  · have h2 : o.out (Sum.inl (c, t + 1 + 1)) = true := by rw [e4, hopp, hu]; rfl
    rw [outIndex_eq_of_out o c (t + 1) hv h2]
    show t = t + 1 + 3
    rw [add_assoc, show ((1 : ZMod 4) + 3) = 0 from rfl, add_zero]
  · have h3 : o.out (Sum.inl (c, t + 3)) = true := by rw [← e1, hopp, hv]; rfl
    have h0 : o.out (Sum.inl (c, t + 3 + 1)) = true := by rw [e2, hu]
    rw [outIndex_eq_of_out o c (t + 3) h3 h0]
    show t = t + 3 + 1
    exact e2.symm
  · rw [outIndex_eq_of_out o c t hu hv]
    show t = t + 0
    rw [add_zero]

/-- The four ways in which the strands at a face with two sides are directed, in the frames of
the two crossings: both strands run from the first crossing to the second, or both from the
second to the first, or they run in opposite directions with the face on the left of both
crossings, or on the right of both. -/
theorem bigon_frame_cases {D : TangleB.RawPD a b} (o : D.Orientation) (x y : D.Crossing × ZMod 4)
    (h₁ : D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y)
    (h₂ : D.edge (Sum.inl (y.1, y.2 + 1)) = Sum.inl x) :
    (x.2 = Raw.outIndex o x.1 ∧ y.2 = Raw.outIndex o y.1 + 2) ∨
      (x.2 = Raw.outIndex o x.1 + 2 ∧ y.2 = Raw.outIndex o y.1) ∨
      (x.2 = Raw.outIndex o x.1 + 1 ∧ y.2 = Raw.outIndex o y.1 + 1) ∨
      (x.2 = Raw.outIndex o x.1 + 3 ∧ y.2 = Raw.outIndex o y.1 + 3) := by
  have hy : o.out (Sum.inl y) = !o.out (Sum.inl (x.1, x.2 + 1)) := by rw [← h₁, o.out_edge]
  have hx : o.out (Sum.inl x) = !o.out (Sum.inl (y.1, y.2 + 1)) := by rw [← h₂, o.out_edge]
  have kx := eq_outIndex_add_of_out o x.1 x.2
  have ky := eq_outIndex_add_of_out o y.1 y.2
  obtain ⟨cx, tx⟩ := x
  obtain ⟨cy, ty⟩ := y
  dsimp only at hx hy kx ky ⊢
  have hnot : ∀ u v : Bool, u = (!v) → v = !u := by decide
  have hy1 := hnot _ _ hx
  cases hu : o.out (Sum.inl (cx, tx)) <;> cases hv : o.out (Sum.inl (cx, tx + 1)) <;>
    rw [hu] at hy1 kx <;> rw [hv] at hy kx <;> rw [hy, hy1] at ky
  · exact Or.inr (Or.inl ⟨kx, by simpa using ky⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨kx, ky⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨kx, ky⟩))
  · exact Or.inl ⟨by simpa using kx, ky⟩

/-- Two different crossings, as a family of crossings. -/
theorem injective_pair {α : Type*} {x y : α} (h : x ≠ y) : Function.Injective ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

/-- A list that consists of two given crossings, in terms of the family of the two. -/
theorem mem_iff_exists_pair {α : Type*} {x y : α} {l : List α} (hl : ∀ c, c ∈ l ↔ c = x ∨ c = y)
    (c : α) : c ∈ l ↔ ∃ i, ![x, y] i = c := by
  rw [hl c]
  constructor
  · rintro (h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm

/-- The signs of two crossings of opposite signs, as a family. -/
theorem isPositive_pair (D : TangleB.RawPD a b) (o : D.Orientation) {cx cy : D.Crossing}
    (hsign : Raw.isPositive D o cy = !Raw.isPositive D o cx) :
    (fun i => Raw.isPositive D o (![cx, cy] i)) =
      ![Raw.isPositive D o cx, !Raw.isPositive D o cx] := by
  funext i
  fin_cases i
  · rfl
  · exact hsign

namespace WiringCalculus

variable (C : WiringCalculus n) (H : WiringLocality n) (D : TangleB.RawPD a b) (o : D.Orientation)
  (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)

include C H hε

/-- **Move II, parallel strands.**  Two crossings of opposite signs such that the two strands
that leave the first arrive at the second, on the same sides, may be replaced by the arcs
through them. -/
theorem complexEquiv_dartComplex_bigon_parallel (hpar : WiringBigonParallel n)
    {cx cy : D.Crossing} (hxy : cx ≠ cy)
    (h₁ : D.edge (Sum.inl (cx, Raw.outIndex o cx + 1)) = Sum.inl (cy, Raw.outIndex o cy + 2))
    (h₂ : D.edge (Sum.inl (cx, Raw.outIndex o cx)) = Sum.inl (cy, Raw.outIndex o cy + 3))
    (hsign : Raw.isPositive D o cy = !Raw.isPositive D o cx) {l : List D.Crossing}
    (hl : ∀ c, c ∈ l ↔ c = cx ∨ c = cy) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D o l) (Sum.inr : Fin a ⊕ Fin b → D.Dart)
        (boundaryPotential n ε)) := by
  have hes : ∀ p ∈ parallelSides, o.out (frameDart D o ![cx, cy] p.1) = true ∧
      D.edge (frameDart D o ![cx, cy] p.1) = frameDart D o ![cx, cy] p.2 := by
    intro p hp
    simp only [parallelSides, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨out_frameDart D o _ 0 1, ?_⟩
      show D.edge (Sum.inl (cx, 1 + Raw.outIndex o cx)) = Sum.inl (cy, 2 + Raw.outIndex o cy)
      rw [add_comm, h₁, add_comm]
    · refine ⟨out_frameDart D o _ 0 0, ?_⟩
      show D.edge (Sum.inl (cx, 0 + Raw.outIndex o cx)) = Sum.inl (cy, 3 + Raw.outIndex o cy)
      rw [zero_add, h₂, add_comm]
  have key := complexEquiv_dartComplex_erased_of_frame H C D o (injective_pair hxy) hes
    (by decide) ε hε parallelEnds (by decide) (by decide) (strandPotential n 2)
    (by rw [isPositive_pair D o hsign]; exact wiringPiece_frameCodes_parallel_fst _)
    (mem_iff_exists_pair hl) 0
    (by
      rw [isPositive_pair D o hsign, shiftIter_zero]
      exact C.complexEquiv_frame_bigon_parallel hpar _)
  rwa [shiftIter_zero] at key

/-- **Move II, antiparallel strands, the face on the left.**  Two crossings of opposite signs,
each joined by its outgoing dart on the left to the incoming dart on the left of the other, may
be replaced by the arcs through them. -/
theorem complexEquiv_dartComplex_bigon_left (hanti : WiringBigonAntiparallel n)
    {cx cy : D.Crossing} (hxy : cx ≠ cy)
    (h₁ : D.edge (Sum.inl (cy, Raw.outIndex o cy + 1)) = Sum.inl (cx, Raw.outIndex o cx + 2))
    (h₂ : D.edge (Sum.inl (cx, Raw.outIndex o cx + 1)) = Sum.inl (cy, Raw.outIndex o cy + 2))
    (hsign : Raw.isPositive D o cy = !Raw.isPositive D o cx) {l : List D.Crossing}
    (hl : ∀ c, c ∈ l ↔ c = cx ∨ c = cy) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D o l) (Sum.inr : Fin a ⊕ Fin b → D.Dart)
        (boundaryPotential n ε)) := by
  have hes : ∀ p ∈ leftSides, o.out (frameDart D o ![cx, cy] p.1) = true ∧
      D.edge (frameDart D o ![cx, cy] p.1) = frameDart D o ![cx, cy] p.2 := by
    intro p hp
    simp only [leftSides, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨out_frameDart D o _ 1 1, ?_⟩
      show D.edge (Sum.inl (cy, 1 + Raw.outIndex o cy)) = Sum.inl (cx, 2 + Raw.outIndex o cx)
      rw [add_comm, h₁, add_comm]
    · refine ⟨out_frameDart D o _ 0 1, ?_⟩
      show D.edge (Sum.inl (cx, 1 + Raw.outIndex o cx)) = Sum.inl (cy, 2 + Raw.outIndex o cy)
      rw [add_comm, h₂, add_comm]
  have key := complexEquiv_dartComplex_erased_of_frame H C D o (injective_pair hxy) hes
    (by decide) ε hε leftEnds (by decide) (by decide) (strandPotential n 2)
    (by rw [isPositive_pair D o hsign]; exact wiringPiece_frameCodes_left_fst _)
    (mem_iff_exists_pair hl) 0
    (by
      rw [isPositive_pair D o hsign, shiftIter_zero]
      exact C.complexEquiv_frame_bigon_left hanti _)
  rwa [shiftIter_zero] at key

/-- **Move II, antiparallel strands, the face on the right.**  Two crossings of opposite signs,
each joined by its outgoing dart on the right to the incoming dart on the right of the other,
may be replaced by the arcs through them. -/
theorem complexEquiv_dartComplex_bigon_right (hanti : WiringBigonAntiparallel n)
    {cx cy : D.Crossing} (hxy : cx ≠ cy)
    (h₁ : D.edge (Sum.inl (cx, Raw.outIndex o cx)) = Sum.inl (cy, Raw.outIndex o cy + 3))
    (h₂ : D.edge (Sum.inl (cy, Raw.outIndex o cy)) = Sum.inl (cx, Raw.outIndex o cx + 3))
    (hsign : Raw.isPositive D o cy = !Raw.isPositive D o cx) {l : List D.Crossing}
    (hl : ∀ c, c ∈ l ↔ c = cx ∨ c = cy) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D o l) (Sum.inr : Fin a ⊕ Fin b → D.Dart)
        (boundaryPotential n ε)) := by
  have hes : ∀ p ∈ rightSides, o.out (frameDart D o ![cx, cy] p.1) = true ∧
      D.edge (frameDart D o ![cx, cy] p.1) = frameDart D o ![cx, cy] p.2 := by
    intro p hp
    simp only [rightSides, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨out_frameDart D o _ 0 0, ?_⟩
      show D.edge (Sum.inl (cx, 0 + Raw.outIndex o cx)) = Sum.inl (cy, 3 + Raw.outIndex o cy)
      rw [zero_add, h₁, add_comm]
    · refine ⟨out_frameDart D o _ 1 0, ?_⟩
      show D.edge (Sum.inl (cy, 0 + Raw.outIndex o cy)) = Sum.inl (cx, 3 + Raw.outIndex o cx)
      rw [zero_add, h₂, add_comm]
  have key := complexEquiv_dartComplex_erased_of_frame H C D o (injective_pair hxy) hes
    (by decide) ε hε rightEnds (by decide) (by decide) (strandPotential n 2)
    (by rw [isPositive_pair D o hsign]; exact wiringPiece_frameCodes_right_fst _)
    (mem_iff_exists_pair hl) 0
    (by
      rw [isPositive_pair D o hsign, shiftIter_zero]
      exact C.complexEquiv_frame_bigon_right hanti _)
  rwa [shiftIter_zero] at key

/-- **Move II.**  At a face with two sides at which one strand is in front at both crossings,
the two crossings may be replaced by the arcs through them: the complex of the dart wiring of
the diagram is equivalent to the complex of the wiring in which the two crossings are pulled
straight. -/
theorem complexEquiv_dartComplex_bigon (hpar : WiringBigonParallel n)
    (hanti : WiringBigonAntiparallel n) (x y : D.Crossing × ZMod 4) (hxy : x.1 ≠ y.1)
    (h₁ : D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y)
    (h₂ : D.edge (Sum.inl (y.1, y.2 + 1)) = Sum.inl x) (hover : D.isOver x ≠ D.isOver y) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D o [x.1, y.1])
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)) := by
  have hb : ∀ p q : Bool, p ≠ q →
      ((q == false) = !(p == false)) ∧ ((q == true) = !(p == true)) := by decide
  have hcases := bigon_frame_cases o x y h₁ h₂
  obtain ⟨cx, tx⟩ := x
  obtain ⟨cy, ty⟩ := y
  dsimp only at hxy h₁ h₂ hcases ⊢
  have h₁' : D.edge (Sum.inl (cy, ty)) = Sum.inl (cx, tx + 1) := by rw [← h₁, D.edge_edge]
  have h₂' : D.edge (Sum.inl (cx, tx)) = Sum.inl (cy, ty + 1) := by rw [← h₂, D.edge_edge]
  have hl : ∀ c, c ∈ [cx, cy] ↔ c = cx ∨ c = cy := fun c => by simp
  rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · -- parallel strands, from the first crossing to the second
    have sx := isPositive_eq_of_frame D o cx tx 0 (by rw [add_zero]; exact hx)
    have sy := isPositive_eq_of_frame D o cy ty 2 hy
    subst hx hy
    refine C.complexEquiv_dartComplex_bigon_parallel H D o ε hε hpar hxy h₁ ?_ ?_ hl
    · rw [h₂']
      congr 2
      ring
    · rw [sx, sy]
      exact (hb _ _ hover).1
  · -- parallel strands, from the second crossing to the first
    have sx := isPositive_eq_of_frame D o cx tx 2 hx
    have sy := isPositive_eq_of_frame D o cy ty 0 (by rw [add_zero]; exact hy)
    subst hx hy
    refine C.complexEquiv_dartComplex_bigon_parallel H D o ε hε hpar hxy.symm h₂ ?_ ?_
      fun c => (hl c).trans or_comm
    · rw [h₁']
      congr 2
      ring
    · rw [sx, sy]
      exact (hb _ _ hover.symm).1
  · -- antiparallel strands, the face on the left
    have sx := isPositive_eq_of_frame D o cx tx 1 hx
    have sy := isPositive_eq_of_frame D o cy ty 1 hy
    subst hx hy
    refine C.complexEquiv_dartComplex_bigon_left H D o ε hε hanti hxy ?_ ?_ ?_ hl
    · rw [h₁']
      congr 2
      ring
    · rw [h₂']
      congr 2
      ring
    · rw [sx, sy]
      exact (hb _ _ hover).2
  · -- antiparallel strands, the face on the right
    have sx := isPositive_eq_of_frame D o cx tx 3 hx
    have sy := isPositive_eq_of_frame D o cy ty 3 hy
    subst hx hy
    have e : ∀ j : ZMod 4, j + 3 + 1 = j := fun j => by
      rw [add_assoc, show ((3 : ZMod 4) + 1) = 0 from rfl, add_zero]
    rw [e] at h₁ h₂
    refine C.complexEquiv_dartComplex_bigon_right H D o ε hε hanti hxy h₁ h₂ ?_ hl
    rw [sx, sy]
    exact (hb _ _ hover).2

end WiringCalculus

end KhovanovRozansky
