/-
Move II on the local wiring of two crossings in frame coordinates.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.BigonStrand
import Canon.Lemmas.KhovanovRozansky.Moves.FrameWiring
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract

/-!
# Move II on the local wiring of two crossings

Two crossings of a diagram whose strands bound a face with two sides have, in frame coordinates,
the local wiring `frameCodes ![s, !s] es`: the codes of the two crossings, of opposite signs, and
the arcs along the two sides `es` of the face.  There are three such wirings.  Either the two
strands run in the same direction, both from the first crossing to the second
(`parallelSides`), or they run in opposite directions, and then the face lies on the left of both
crossings, seen in their frames (`leftSides`), or on the right of both (`rightSides`).  In each
case the complex of the local wiring over its four free darts is equivalent to the complex of
the wiring `frameCodesErased es` in which the crossings are replaced by the arcs through them.

This is reduced here to move II for two strands that cross twice, in its two forms
`WiringBigonParallel` and `WiringBigonAntiparallel`, which are hypotheses: the contraction of the
two sides of the face turns the local wiring into the wiring of two strands that cross twice,
and the contraction of four of the six arcs turns the other wiring into that of two arcs.  The
face on the right of both crossings gives the mirror image of the second form, which follows
from it by the symmetry of the complex of a crossing.

## Main results

* `KhovanovRozansky.WiringCalculus.complexEquiv_frame_bigon_parallel`,
  `KhovanovRozansky.WiringCalculus.complexEquiv_frame_bigon_left`,
  `KhovanovRozansky.WiringCalculus.complexEquiv_frame_bigon_right`: move II on the three local
  wirings.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ}

/-! ### Parallel strands -/

/-- The two sides of a face between parallel strands: the strands that leave the first crossing
arrive at the second, the left one on the left and the right one on the right. -/
def parallelSides : List ((Fin 2 × ZMod 4) × (Fin 2 × ZMod 4)) :=
  [((0, 1), (1, 2)), ((0, 0), (1, 3))]

/-- The free darts at a face between parallel strands: the two incoming darts of the first
crossing, then the two outgoing darts of the second, each time from left to right. -/
def parallelEnds : Fin (2 + 2) → Fin 2 × ZMod 4 :=
  ![(0, 2), (0, 3), (1, 1), (1, 0)]

/-- The potentials of the two crossings and of the two sides of the face add up to the potential
of two strands on the free darts. -/
theorem wiringPiece_frameCodes_parallel_fst (s : Bool) :
    (wiringPiece n (frameCodes ![s, !s] parallelSides)).1 =
      MvPolynomial.rename parallelEnds (strandPotential n 2) := by
  show (wiringPiece n [PieceCode.crossing s ((0 : Fin 2), (1 : ZMod 4)) (0, 0) (0, 3) (0, 2),
      .crossing (!s) (1, 1) (1, 0) (1, 3) (1, 2), .arc (0, 1) (1, 2), .arc (0, 0) (1, 3)]).1 = _
  rw [wiringPiece_fst, strandPotential_two]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PieceCode.potential,
    crossingPotential, map_add, map_sub, map_pow, MvPolynomial.rename_X]
  rw [show parallelEnds 0 = (0, 2) from rfl, show parallelEnds 1 = (0, 3) from rfl,
    show parallelEnds 2 = (1, 1) from rfl, show parallelEnds 3 = (1, 0) from rfl]
  ring

namespace WiringCalculus

/-- The contraction of the two sides of a face between parallel strands gives two strands that
run upwards and cross twice. -/
theorem complexEquiv_frameCodes_parallel (C : WiringCalculus n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n (frameCodes ![s, !s] parallelSides) parallelEnds (strandPotential n 2))
      (wiringComplex n [PieceCode.crossing s (4 : Fin 6) 5 1 0, .crossing (!s) 2 3 5 4]
        (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2)) := by
  have hj : parallelEnds = (![(0, 2), (0, 3), (1, 1), (1, 0), (0, 1), (0, 0)] :
      Fin 6 → Fin 2 × ZMod 4) ∘ (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) := by decide
  have key := C.multiContract (![(0, 2), (0, 3), (1, 1), (1, 0), (0, 1), (0, 0)] :
      Fin 6 → Fin 2 × ZMod 4) (by decide)
    (fun x => match x with
      | (0, 0) => 5 | (0, 1) => 4 | (0, 2) => 0 | (0, 3) => 1
      | (1, 0) => 3 | (1, 1) => 2 | (1, 2) => 4 | (1, 3) => 5)
    (by decide) [(1, 2), (1, 3)] (by decide) (by decide)
    (fun x => if x = (1, 2) then (0, 1) else if x = (1, 3) then (0, 0) else x)
    (fun _ => true) (fun x => if x.1 = 1 then 1 else 0) (by decide) (by decide)
    (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (by decide) (strandPotential n 2)
    [PieceCode.crossing s ((0 : Fin 2), (1 : ZMod 4)) (0, 0) (0, 3) (0, 2),
      .crossing (!s) (1, 1) (1, 0) (1, 3) (1, 2)]
    (frameCodes ![s, !s] parallelSides)
    (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _]))
    (by rw [← hj]; exact wiringPiece_frameCodes_parallel_fst s)
  rw [← hj] at key
  exact key

/-- The arcs through the two crossings and along the two sides of the face make two arcs between
the free darts. -/
theorem complexEquiv_frameCodesErased_parallel (C : WiringCalculus n) :
    ComplexEquiv
      (wiringComplex n (frameCodesErased parallelSides) parallelEnds (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2)) :=
  C.multiContract parallelEnds (by decide)
    (fun x => match x with
      | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 0 | (0, 3) => 1
      | (1, 0) => 3 | (1, 1) => 2 | (1, 2) => 1 | (1, 3) => 0)
    (by decide) [(0, 0), (0, 1), (1, 2), (1, 3)] (by decide) (by decide)
    (fun x => if x = (0, 0) then (0, 2) else if x = (0, 1) then (0, 3) else
      if x = (1, 2) then (0, 1) else if x = (1, 3) then (0, 0) else x)
    (fun _ => true) (fun x => if x.1 = 1 then 2 else if x.2 = 0 ∨ x.2 = 1 then 1 else 0)
    (by decide) (by decide) id Function.injective_id (strandPotential n 2)
    [PieceCode.arc ((1 : Fin 2), (3 : ZMod 4)) (1, 1), .arc (1, 2) (1, 0)]
    (frameCodesErased parallelSides) (by decide)
    ((wiringPiece_frameCodesErased_fst n ![true, false] parallelSides).trans
      (wiringPiece_frameCodes_parallel_fst true))

/-- **Move II on the local wiring, parallel strands.**  Two crossings of opposite signs, the
strands that leave the first arriving at the second on the same sides, may be replaced by the
arcs through them. -/
theorem complexEquiv_frame_bigon_parallel (C : WiringCalculus n)
    (h : WiringBigonParallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n (frameCodes ![s, !s] parallelSides) parallelEnds (strandPotential n 2))
      (wiringComplex n (frameCodesErased parallelSides) parallelEnds (strandPotential n 2)) :=
  ((C.complexEquiv_frameCodes_parallel s).trans (h s)).trans
    C.complexEquiv_frameCodesErased_parallel.symm

end WiringCalculus

/-! ### Antiparallel strands, the face on the left of both crossings -/

/-- The two sides of a face between antiparallel strands that lies on the left of both
crossings: the strand that leaves a crossing on the left arrives at the other crossing on the
left. -/
def leftSides : List ((Fin 2 × ZMod 4) × (Fin 2 × ZMod 4)) :=
  [((1, 1), (0, 2)), ((0, 1), (1, 2))]

/-- The free darts at a face on the left of both crossings: the incoming darts on the right of the
first and of the second crossing, then the outgoing darts on the right of the second and of the
first. -/
def leftEnds : Fin (2 + 2) → Fin 2 × ZMod 4 :=
  ![(0, 3), (1, 3), (1, 0), (0, 0)]

/-- The potentials of the two crossings and of the two sides of the face add up to the potential
of two strands on the free darts. -/
theorem wiringPiece_frameCodes_left_fst (s : Bool) :
    (wiringPiece n (frameCodes ![s, !s] leftSides)).1 =
      MvPolynomial.rename leftEnds (strandPotential n 2) := by
  show (wiringPiece n [PieceCode.crossing s ((0 : Fin 2), (1 : ZMod 4)) (0, 0) (0, 3) (0, 2),
      .crossing (!s) (1, 1) (1, 0) (1, 3) (1, 2), .arc (1, 1) (0, 2), .arc (0, 1) (1, 2)]).1 = _
  rw [wiringPiece_fst, strandPotential_two]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PieceCode.potential,
    crossingPotential, map_add, map_sub, map_pow, MvPolynomial.rename_X]
  rw [show leftEnds 0 = (0, 3) from rfl, show leftEnds 1 = (1, 3) from rfl,
    show leftEnds 2 = (1, 0) from rfl, show leftEnds 3 = (0, 0) from rfl]
  ring

namespace WiringCalculus

/-- The contraction of the two sides of a face on the left of both crossings gives two strands
that cross twice, the left one running upwards and the right one downwards. -/
theorem complexEquiv_frameCodes_left (C : WiringCalculus n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n (frameCodes ![s, !s] leftSides) leftEnds (strandPotential n 2))
      (wiringComplex n [PieceCode.crossing s (4 : Fin 6) 3 0 5, .crossing (!s) 5 2 1 4]
        (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2)) := by
  have hj : leftEnds = (![(0, 3), (1, 3), (1, 0), (0, 0), (0, 1), (1, 1)] :
      Fin 6 → Fin 2 × ZMod 4) ∘ (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) := by decide
  have key := C.multiContract (![(0, 3), (1, 3), (1, 0), (0, 0), (0, 1), (1, 1)] :
      Fin 6 → Fin 2 × ZMod 4) (by decide)
    (fun x => match x with
      | (0, 0) => 3 | (0, 1) => 4 | (0, 2) => 5 | (0, 3) => 0
      | (1, 0) => 2 | (1, 1) => 5 | (1, 2) => 4 | (1, 3) => 1)
    (by decide) [(0, 2), (1, 2)] (by decide) (by decide)
    (fun x => if x = (0, 2) then (1, 1) else if x = (1, 2) then (0, 1) else x)
    (fun _ => true) (fun x => if x.2 = 2 then 1 else 0) (by decide) (by decide)
    (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (by decide) (strandPotential n 2)
    [PieceCode.crossing s ((0 : Fin 2), (1 : ZMod 4)) (0, 0) (0, 3) (0, 2),
      .crossing (!s) (1, 1) (1, 0) (1, 3) (1, 2)]
    (frameCodes ![s, !s] leftSides)
    (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _]))
    (by rw [← hj]; exact wiringPiece_frameCodes_left_fst s)
  rw [← hj] at key
  exact key

/-- The arcs through the two crossings and along the two sides of the face make two arcs between
the free darts. -/
theorem complexEquiv_frameCodesErased_left (C : WiringCalculus n) :
    ComplexEquiv
      (wiringComplex n (frameCodesErased leftSides) leftEnds (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2)) :=
  C.multiContract leftEnds (by decide)
    (fun x => match x with
      | (0, 0) => 3 | (0, 1) => 0 | (0, 2) => 1 | (0, 3) => 0
      | (1, 0) => 2 | (1, 1) => 1 | (1, 2) => 0 | (1, 3) => 1)
    (by decide) [(0, 1), (1, 2), (1, 1), (0, 2)] (by decide) (by decide)
    (fun x => if x = (0, 1) then (0, 3) else if x = (1, 2) then (0, 1) else
      if x = (1, 1) then (1, 3) else if x = (0, 2) then (1, 1) else x)
    (fun _ => true) (fun x => if x.2 = 1 then 1 else if x.2 = 2 then 2 else 0)
    (by decide) (by decide) id Function.injective_id (strandPotential n 2)
    [PieceCode.arc ((1 : Fin 2), (2 : ZMod 4)) (1, 0), .arc (0, 2) (0, 0)]
    (frameCodesErased leftSides) (by decide)
    ((wiringPiece_frameCodesErased_fst n ![true, false] leftSides).trans
      (wiringPiece_frameCodes_left_fst true))

/-- **Move II on the local wiring, antiparallel strands, the face on the left.**  Two crossings
of opposite signs, each joined by its outgoing dart on the left to the incoming dart on the left
of the other, may be replaced by the arcs through them. -/
theorem complexEquiv_frame_bigon_left (C : WiringCalculus n)
    (h : WiringBigonAntiparallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n (frameCodes ![s, !s] leftSides) leftEnds (strandPotential n 2))
      (wiringComplex n (frameCodesErased leftSides) leftEnds (strandPotential n 2)) :=
  ((C.complexEquiv_frameCodes_left s).trans (h s)).trans
    C.complexEquiv_frameCodesErased_left.symm

end WiringCalculus

/-! ### Antiparallel strands, the face on the right of both crossings -/

/-- The two sides of a face between antiparallel strands that lies on the right of both
crossings: the strand that leaves a crossing on the right arrives at the other crossing on the
right. -/
def rightSides : List ((Fin 2 × ZMod 4) × (Fin 2 × ZMod 4)) :=
  [((0, 0), (1, 3)), ((1, 0), (0, 3))]

/-- The free darts at a face on the right of both crossings: the incoming darts on the left of the
first and of the second crossing, then the outgoing darts on the left of the second and of the
first. -/
def rightEnds : Fin (2 + 2) → Fin 2 × ZMod 4 :=
  ![(0, 2), (1, 2), (1, 1), (0, 1)]

/-- The potentials of the two crossings and of the two sides of the face add up to the potential
of two strands on the free darts. -/
theorem wiringPiece_frameCodes_right_fst (s : Bool) :
    (wiringPiece n (frameCodes ![s, !s] rightSides)).1 =
      MvPolynomial.rename rightEnds (strandPotential n 2) := by
  show (wiringPiece n [PieceCode.crossing s ((0 : Fin 2), (1 : ZMod 4)) (0, 0) (0, 3) (0, 2),
      .crossing (!s) (1, 1) (1, 0) (1, 3) (1, 2), .arc (0, 0) (1, 3), .arc (1, 0) (0, 3)]).1 = _
  rw [wiringPiece_fst, strandPotential_two]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PieceCode.potential,
    crossingPotential, map_add, map_sub, map_pow, MvPolynomial.rename_X]
  rw [show rightEnds 0 = (0, 2) from rfl, show rightEnds 1 = (1, 2) from rfl,
    show rightEnds 2 = (1, 1) from rfl, show rightEnds 3 = (0, 1) from rfl]
  ring

namespace WiringCalculus

/-- The contraction of the two sides of a face on the right of both crossings gives two strands
that cross twice, the left one running downwards and the right one upwards. -/
theorem complexEquiv_frameCodes_right (C : WiringCalculus n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n (frameCodes ![s, !s] rightSides) rightEnds (strandPotential n 2))
      (wiringComplex n [PieceCode.crossing s (3 : Fin 6) 4 5 0, .crossing (!s) 2 5 4 1]
        (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2)) := by
  have hj : rightEnds = (![(0, 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] :
      Fin 6 → Fin 2 × ZMod 4) ∘ (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) := by decide
  have key := C.multiContract (![(0, 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] :
      Fin 6 → Fin 2 × ZMod 4) (by decide)
    (fun x => match x with
      | (0, 0) => 4 | (0, 1) => 3 | (0, 2) => 0 | (0, 3) => 5
      | (1, 0) => 5 | (1, 1) => 2 | (1, 2) => 1 | (1, 3) => 4)
    (by decide) [(1, 3), (0, 3)] (by decide) (by decide)
    (fun x => if x = (1, 3) then (0, 0) else if x = (0, 3) then (1, 0) else x)
    (fun _ => true) (fun x => if x.2 = 3 then 1 else 0) (by decide) (by decide)
    (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (by decide) (strandPotential n 2)
    [PieceCode.crossing s ((0 : Fin 2), (1 : ZMod 4)) (0, 0) (0, 3) (0, 2),
      .crossing (!s) (1, 1) (1, 0) (1, 3) (1, 2)]
    (frameCodes ![s, !s] rightSides)
    (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _]))
    (by rw [← hj]; exact wiringPiece_frameCodes_right_fst s)
  rw [← hj] at key
  exact key

/-- The arcs through the two crossings and along the two sides of the face make two arcs between
the free darts. -/
theorem complexEquiv_frameCodesErased_right (C : WiringCalculus n) :
    ComplexEquiv
      (wiringComplex n (frameCodesErased rightSides) rightEnds (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2)) :=
  C.multiContract rightEnds (by decide)
    (fun x => match x with
      | (0, 0) => 0 | (0, 1) => 3 | (0, 2) => 0 | (0, 3) => 1
      | (1, 0) => 1 | (1, 1) => 2 | (1, 2) => 1 | (1, 3) => 0)
    (by decide) [(0, 0), (1, 3), (1, 0), (0, 3)] (by decide) (by decide)
    (fun x => if x = (0, 0) then (0, 2) else if x = (1, 3) then (0, 0) else
      if x = (1, 0) then (1, 2) else if x = (0, 3) then (1, 0) else x)
    (fun _ => true) (fun x => if x.2 = 0 then 1 else if x.2 = 3 then 2 else 0)
    (by decide) (by decide) id Function.injective_id (strandPotential n 2)
    [PieceCode.arc ((1 : Fin 2), (3 : ZMod 4)) (1, 1), .arc (0, 3) (0, 1)]
    (frameCodesErased rightSides) (by decide)
    ((wiringPiece_frameCodesErased_fst n ![true, false] rightSides).trans
      (wiringPiece_frameCodes_right_fst true))

/-- **Move II on the local wiring, antiparallel strands, the face on the right.**  Two crossings
of opposite signs, each joined by its outgoing dart on the right to the incoming dart on the
right of the other, may be replaced by the arcs through them. -/
theorem complexEquiv_frame_bigon_right (C : WiringCalculus n)
    (h : WiringBigonAntiparallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n (frameCodes ![s, !s] rightSides) rightEnds (strandPotential n 2))
      (wiringComplex n (frameCodesErased rightSides) rightEnds (strandPotential n 2)) :=
  ((C.complexEquiv_frameCodes_right s).trans (h.mirror s)).trans
    C.complexEquiv_frameCodesErased_right.symm

end WiringCalculus

end KhovanovRozansky
