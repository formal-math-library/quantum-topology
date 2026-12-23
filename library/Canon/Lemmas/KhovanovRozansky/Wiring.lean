/-
Wirings: lists of crossings, arcs and circles at variables, and their complexes of
factorizations; the wiring of a tangle diagram on its darts.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.Tangle.Raw.Basic
import Canon.Lemmas.MatrixFactorization.ComplexEquiv

/-!
# Wirings and the dart wiring of a tangle diagram

The complex of a marked tangle diagram is a tensor product of complexes of crossings, of
factorizations of arcs and of circles, at the marks of the diagram, seen over the polynomial ring
in the end points.  This file names such tensor products by a list of codes of the factors, over
any type of variables, so that the moves on diagrams become operations on lists.

* `KhovanovRozansky.PieceCode ι`: a crossing with its sign at four variables, an arc from one
  variable to another, or a circle.
* `KhovanovRozansky.wiringComplex n l f w`: the tensor product of the factors named by the list
  `l`, over the polynomial ring in the variables of the boundary `f : κ → ι`.
* `KhovanovRozansky.dartCodes D o`: the wiring of an oriented tangle diagram whose variables are
  the darts: the crossing `c` at its own four darts, an arc along every edge, and the circles.
* `KhovanovRozansky.dartCodesErased D o cs`: the same with each crossing of the list `cs`
  replaced by the two arcs through it.
* `KhovanovRozansky.dartComplex n D o ε`: the complex of the dart wiring.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ : Type} {n : ℕ}

/-- The code of a tensor factor of the complex of a diagram, at variables `ι`: a crossing with its
sign and the variables `i₁`, `i₂` on the outgoing and `i₃`, `i₄` on the incoming strands, an arc
from the variable `j` to the variable `i`, or a circle. -/
inductive PieceCode (ι : Type) : Type
  | crossing (positive : Bool) (i₁ i₂ i₃ i₄ : ι)
  | arc (j i : ι)
  | circle
  deriving DecidableEq

namespace PieceCode

/-- The code with its variables renamed. -/
def map (f : ι → κ) : PieceCode ι → PieceCode κ
  | crossing s i₁ i₂ i₃ i₄ => crossing s (f i₁) (f i₂) (f i₃) (f i₄)
  | arc j i => arc (f j) (f i)
  | circle => circle

/-- The variables of a code. -/
def vars : PieceCode ι → List ι
  | crossing _ i₁ i₂ i₃ i₄ => [i₁, i₂, i₃, i₄]
  | arc j i => [j, i]
  | circle => []

/-- The potential of a code: `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` for a crossing, `xᵢⁿ⁺¹ - xⱼⁿ⁺¹` for an
arc from `j` to `i`, and `0` for a circle. -/
noncomputable def potential (n : ℕ) : PieceCode ι → MvPolynomial ι ℚ
  | crossing _ i₁ i₂ i₃ i₄ => crossingPotential n i₁ i₂ i₃ i₄
  | arc j i => MvPolynomial.X i ^ (n + 1) - MvPolynomial.X j ^ (n + 1)
  | circle => 0

/-- The complex of factorizations of a code: the complex of the crossing, the factorization
`L^i_j` of the arc from `j` to `i`, or `A⟨1⟩`. -/
noncomputable def piece (n : ℕ) : PieceCode ι → complex.Piece ι n
  | crossing s i₁ i₂ i₃ i₄ => ⟨_, crossingComplexB n s i₁ i₂ i₃ i₄⟩
  | arc j i => complex.Piece.ofFactorization (arcFactorizationB n i j)
  | circle => complex.Piece.ofFactorization (loopFactor ι n)

theorem piece_fst (p : PieceCode ι) : (p.piece n).1 = p.potential n := by
  cases p <;> rfl

theorem map_map {μ : Type} (g : κ → μ) (f : ι → κ) (p : PieceCode ι) :
    (p.map f).map g = p.map (g ∘ f) := by
  cases p <;> rfl

theorem map_id (p : PieceCode ι) : p.map id = p := by
  cases p <;> rfl

theorem potential_map (f : ι → κ) (p : PieceCode ι) :
    (p.map f).potential n = MvPolynomial.rename f (p.potential n) := by
  cases p <;> simp [map, potential, crossingPotential]

end PieceCode

/-- The tensor product of the factors named by a list of codes, with its potential. -/
noncomputable def wiringPiece (n : ℕ) (l : List (PieceCode ι)) : complex.Piece ι n :=
  complex.Piece.tensorList (l.map (PieceCode.piece n))

/-- The potential of the tensor product of a list of codes is the sum of their potentials. -/
theorem wiringPiece_fst (l : List (PieceCode ι)) :
    (wiringPiece n l).1 = (l.map (PieceCode.potential n)).sum := by
  rw [wiringPiece, complex.Piece.tensorList_fst, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => p.piece_fst

open ZeroObject in
open Classical in
/-- The complex of a wiring: the tensor product of the factors named by the list `l`, over the
polynomial ring in all variables `ι`, seen over the polynomial ring in the variables `κ` of the
boundary `f : κ → ι`, where it is a complex of graded factorizations of `w`.  It is the zero
complex unless `f` is injective and the potentials of the factors add up to `w`. -/
noncomputable def wiringComplex (n : ℕ) (l : List (PieceCode ι)) (f : κ → ι)
    (w : MvPolynomial κ ℚ) : CochainComplex (GradedFactorization κ n w) ℤ :=
  if h : Function.Injective f ∧ (wiringPiece n l).1 = MvPolynomial.rename f w then
    ((ofEqFunctor h.2 ⋙ restrictFunctor f h.1 n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (wiringPiece n l).2
  else 0

theorem wiringComplex_of (l : List (PieceCode ι)) (f : κ → ι) (w : MvPolynomial κ ℚ)
    (hf : Function.Injective f) (hw : (wiringPiece n l).1 = MvPolynomial.rename f w) :
    wiringComplex n l f w =
      ((ofEqFunctor hw ⋙ restrictFunctor f hf n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (wiringPiece n l).2 :=
  dif_pos ⟨hf, hw⟩

/-- The complex with the shift `⟨1⟩` of the `ℤ/2`-grading applied `k` times to every term. -/
noncomputable def shiftIter {w : MvPolynomial κ ℚ} (k : ℕ)
    (X : CochainComplex (GradedFactorization κ n w) ℤ) :
    CochainComplex (GradedFactorization κ n w) ℤ :=
  (((shiftFunctor κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj)^[k] X

variable {a b : ℕ}

/-- The code of the crossing `c` of an oriented diagram at its own four darts. -/
def crossingCode (D : TangleB.PD a b) (o : D.Orientation) (c : D.Crossing) : PieceCode D.Dart :=
  .crossing (complex.isPositive D o c) (Sum.inl (c, outIndex o c + 1)) (Sum.inl (c, outIndex o c))
    (Sum.inl (c, outIndex o c + 3)) (Sum.inl (c, outIndex o c + 2))

/-- The two arcs through the crossing `c` of an oriented diagram: along each strand, from the dart
at which it arrives to the dart at which it leaves. -/
def throughCodes (D : TangleB.PD a b) (o : D.Orientation) (c : D.Crossing) :
    List (PieceCode D.Dart) :=
  [.arc (Sum.inl (c, outIndex o c + 2)) (Sum.inl (c, outIndex o c)),
    .arc (Sum.inl (c, outIndex o c + 3)) (Sum.inl (c, outIndex o c + 1))]

/-- The arcs along the edges of an oriented diagram: one for every edge, from the dart at which
the edge starts to the dart at which it ends. -/
def edgeCodes (D : TangleB.PD a b) (o : D.Orientation) : List (PieceCode D.Dart) :=
  ((allDarts D).filter fun d => o.out d).map fun d => .arc d (D.edge d)

/-- The wiring of an oriented diagram on its darts, with the crossings of the list `cs` pulled
straight: the code of every crossing outside `cs` at its own four darts, the two arcs through
every crossing of `cs`, the arcs along all edges, and a circle for every component without
crossings. -/
def dartCodesErased (D : TangleB.PD a b) (o : D.Orientation) (cs : List D.Crossing) :
    List (PieceCode D.Dart) :=
  ((List.finRange D.numCrossings).flatMap fun c =>
      if c ∈ cs then throughCodes D o c else [crossingCode D o c]) ++
    edgeCodes D o ++ List.replicate D.loops .circle

/-- The wiring of an oriented diagram on its darts: the code of every crossing at its own four
darts, the arcs along all edges, and a circle for every component without crossings. -/
def dartCodes (D : TangleB.PD a b) (o : D.Orientation) : List (PieceCode D.Dart) :=
  dartCodesErased D o []

/-- The complex of the dart wiring of an oriented diagram, over the polynomial ring in the end
points: a complex of graded factorizations of `∑ ± xᵢⁿ⁺¹` when `ε` tells at which end points
the strands start. -/
noncomputable def dartComplex (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (ε : Fin a ⊕ Fin b → Bool) :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  wiringComplex n (dartCodes D o) (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)

/-! ### The dart wiring of a raw code

The moves of codes pass through raw codes (`TangleB.RawPD`), which need not be planar, so the
dart wiring is defined for them as well.  For a diagram code it is the dart wiring above
(`KhovanovRozansky.dartComplex_toRaw`). -/

namespace Raw

/-- All darts of a raw code, in a fixed order: the four ends at each crossing, then the end points
on the bottom line, then those on the top line. -/
def allDarts (D : TangleB.RawPD a b) : List D.Dart :=
  (List.ofFn fun c : Fin D.numCrossings =>
    [(Sum.inl (c, 0) : D.Dart), Sum.inl (c, 1), Sum.inl (c, 2), Sum.inl (c, 3)]).flatten ++
  List.ofFn (fun i : Fin a => (Sum.inr (Sum.inl i) : D.Dart)) ++
  List.ofFn (fun j : Fin b => (Sum.inr (Sum.inr j) : D.Dart))

/-- Every dart of a raw code is in the list of all darts. -/
theorem mem_allDarts (D : TangleB.RawPD a b) (d : D.Dart) : d ∈ allDarts D := by
  unfold allDarts
  rcases d with ⟨c, k⟩ | i | j
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [List.mem_flatten]
    refine ⟨_, (List.mem_ofFn' _ _).2 ⟨c, rfl⟩, ?_⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
    rcases hk with rfl | rfl | rfl | rfl <;> simp
  · exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
  · exact List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)

/-- A sum over the list of all darts of a raw code is the sum over the type of darts. -/
theorem sum_map_allDarts {M : Type*} [AddCommMonoid M] (D : TangleB.RawPD a b) (f : D.Dart → M) :
    ((allDarts D).map f).sum = ∑ d, f d := by
  have h4 : ∀ g : ZMod 4 → M, ∑ k, g k = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have hR : ∑ d : D.Dart, f d
      = ∑ c : Fin D.numCrossings, (f (Sum.inl (c, 0)) + f (Sum.inl (c, 1)) + f (Sum.inl (c, 2))
          + f (Sum.inl (c, 3)))
        + (∑ i : Fin a, f (Sum.inr (Sum.inl i)) + ∑ j : Fin b, f (Sum.inr (Sum.inr j))) := by
    rw [Fintype.sum_sum_type f, Fintype.sum_sum_type fun p => f (Sum.inr p),
      Fintype.sum_prod_type fun x => f (Sum.inl x)]
    simp only [h4]
  rw [hR]
  unfold allDarts
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_map_flatten,
    List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn,
    add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  abel

/-- The position `j` at the crossing `c` of an oriented raw code for which the strands are
directed away from `c` at the darts `(c, j)` and `(c, j + 1)`. -/
def outIndex {D : TangleB.RawPD a b} (o : D.Orientation) (c : D.Crossing) : ZMod 4 :=
  if o.out (Sum.inl (c, 0)) = true then (if o.out (Sum.inl (c, 1)) = true then 0 else 3)
  else (if o.out (Sum.inl (c, 1)) = true then 1 else 2)

/-- Whether a crossing of an oriented raw code is positive in the convention of Khovanov and
Rozansky: seen with both strands pointing upwards, the strand from the lower left to the upper
right passes behind the other one. -/
def isPositive (D : TangleB.RawPD a b) (o : D.Orientation) (c : D.Crossing) : Bool :=
  !D.isOver (c, outIndex o c)

/-- The code of the crossing `c` of an oriented raw code at its own four darts. -/
def crossingCode (D : TangleB.RawPD a b) (o : D.Orientation) (c : D.Crossing) :
    PieceCode D.Dart :=
  .crossing (isPositive D o c) (Sum.inl (c, outIndex o c + 1)) (Sum.inl (c, outIndex o c))
    (Sum.inl (c, outIndex o c + 3)) (Sum.inl (c, outIndex o c + 2))

/-- The two arcs through the crossing `c` of an oriented raw code: along each strand, from the
dart at which it arrives to the dart at which it leaves. -/
def throughCodes (D : TangleB.RawPD a b) (o : D.Orientation) (c : D.Crossing) :
    List (PieceCode D.Dart) :=
  [.arc (Sum.inl (c, outIndex o c + 2)) (Sum.inl (c, outIndex o c)),
    .arc (Sum.inl (c, outIndex o c + 3)) (Sum.inl (c, outIndex o c + 1))]

/-- The arcs along the edges of an oriented raw code: one for every edge, from the dart at which
the edge starts to the dart at which it ends. -/
def edgeCodes (D : TangleB.RawPD a b) (o : D.Orientation) : List (PieceCode D.Dart) :=
  ((allDarts D).filter fun d => o.out d).map fun d => .arc d (D.edge d)

/-- The wiring of an oriented raw code on its darts, with the crossings of the list `cs` pulled
straight: the code of every crossing outside `cs` at its own four darts, the two arcs through
every crossing of `cs`, the arcs along all edges, and a circle for every component without
crossings. -/
def dartCodesErased (D : TangleB.RawPD a b) (o : D.Orientation) (cs : List D.Crossing) :
    List (PieceCode D.Dart) :=
  ((List.finRange D.numCrossings).flatMap fun c =>
      if c ∈ cs then throughCodes D o c else [crossingCode D o c]) ++
    edgeCodes D o ++ List.replicate D.loops .circle

/-- The wiring of an oriented raw code on its darts: the code of every crossing at its own four
darts, the arcs along all edges, and a circle for every component without crossings. -/
def dartCodes (D : TangleB.RawPD a b) (o : D.Orientation) : List (PieceCode D.Dart) :=
  dartCodesErased D o []

/-- The complex of the dart wiring of an oriented raw code, over the polynomial ring in the end
points: a complex of graded factorizations of `∑ ± xᵢⁿ⁺¹` when `ε` tells at which end points
the strands start. -/
noncomputable def dartComplex (n : ℕ) (D : TangleB.RawPD a b) (o : D.Orientation)
    (ε : Fin a ⊕ Fin b → Bool) :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  wiringComplex n (dartCodes D o) (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)

end Raw

/-- The dart wiring of a diagram code is the dart wiring of its raw code. -/
theorem dartCodes_toRaw (D : TangleB.PD a b) (o : D.Orientation) :
    Raw.dartCodes D.toRaw o.toRaw = dartCodes D o :=
  rfl

/-- The complex of the dart wiring of a diagram code is the complex of the dart wiring of its raw
code. -/
theorem dartComplex_toRaw (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (ε : Fin a ⊕ Fin b → Bool) : Raw.dartComplex n D.toRaw o.toRaw ε = dartComplex n D o ε :=
  rfl

end KhovanovRozansky
