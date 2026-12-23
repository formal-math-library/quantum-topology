/-
The complex of a closed diagram with at most one crossing.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.KhovanovRozansky.OneCrossing
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.Lemmas.Tangle.LinkCode
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The complex of a closed diagram with at most one crossing

The complex `C(D)` of a link diagram is a complex of factorizations over the rational numbers,
and the cohomology of the factorizations turns it into a complex of graded rational vector
spaces.  Its homology is computed here for the diagram without crossings and without components,
for the diagram of the unknot without crossings, and, for `n = 1`, for the diagrams of the unknot
with one crossing.  The diagrams are codes of link diagrams, seen as tangle diagrams without end
points, with one mark on every arc between two crossings.  The homology of the unknot sits in odd
parity without crossings and in even parity with one crossing, so the two complexes are not
isomorphic: a move of type I shifts the parity of the complex.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- The complex of a closed diagram without crossings and without components, for any orientation
and any `n`: the resulting complex of graded rational vector spaces has homology of dimension one
in cohomological degree `0`, even parity and degree `0`, and none elsewhere. -/
theorem finite_and_finrank_homology_complex_of_loops_eq_zero (D : Diagram.PD)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 0)
    (n : ℕ) (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (j : ℤ)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode D) O (Marking.minimal (TangleB.PD.ofLinkCode D)) ε hε))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = 0 ∧ e = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨N, ed, h1, h2, ov, h3, l⟩ := D
  have hc' : N = 0 := hc
  have hl' : l = 0 := hl
  subst hc'
  subst hl'
  have hE : IsEmpty
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩)).Mark O) := by
    refine ⟨fun x => ?_⟩
    rcases x with p | ⟨d, r⟩ | ⟨l, r⟩
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · exact d.1.elim (fun d => d.1.elim0) fun p => p.elim (fun i => i.elim0) fun i => i.elim0
    · exact r.elim0
  have hfin : Finite (GradedFactorization.zeroDifferential
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩)).Mark O) n Unit
      (fun _ => 0) fun _ => 0).Gen :=
    inferInstanceAs (Finite Unit)
  have key : Module.Finite ℚ (L.homology i) ∧
      Module.finrank ℚ (L.homology i)
        = if i = 0 then Nat.card {g : Unit // (0 : ZMod 2) = e ∧ (0 : ℤ) = j} else 0 :=
    finite_and_finrank_homology_map_single
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩)).boundaryMark O)
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩)).boundaryMark_injective O)
      (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩) O
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩)) ε hε)
      (GradedFactorization.zeroDifferential _ n Unit (fun _ => 0) fun _ => 0) (fun g => rfl) e j
      (complex.strict n (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩) O
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 0⟩)) ε hε) rfl
      L hL i
  have hcard : Nat.card {g : Unit // (0 : ZMod 2) = e ∧ (0 : ℤ) = j}
      = if e = 0 ∧ j = 0 then 1 else 0 := by
    classical
    rw [GradedFactorization.natCard_subtype_eq_ite]
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨g, he, hg⟩
        exact ⟨he.symm, hg.symm⟩
      · rintro ⟨he, hj⟩
        exact ⟨(), he.symm, hj.symm⟩
    · intro g g' _ _
      rfl
  refine ⟨key.1, key.2.trans ?_⟩
  rw [hcard]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

/-- The complex of a closed diagram without crossings and with one component, for any orientation
and any `n`: the resulting complex of graded rational vector spaces has homology of dimension one
in cohomological degree `0`, odd parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and none
elsewhere. -/
theorem finite_and_finrank_homology_complex_of_loops_eq_one (D : Diagram.PD)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 1)
    (n : ℕ) (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (j : ℤ)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode D) O (Marking.minimal (TangleB.PD.ofLinkCode D)) ε hε))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  obtain ⟨N, ed, h1, h2, ov, h3, l⟩ := D
  have hc' : N = 0 := hc
  have hl' : l = 1 := hl
  subst hc'
  subst hl'
  have hE : IsEmpty
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩)).Mark O) := by
    refine ⟨fun x => ?_⟩
    rcases x with p | ⟨d, r⟩ | ⟨l, r⟩
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · exact d.1.elim (fun d => d.1.elim0) fun p => p.elim (fun i => i.elim0) fun i => i.elim0
    · exact r.elim0
  have hfin : Finite (loopFactor
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩)).Mark O) n).Gen :=
    inferInstanceAs (Finite (Fin n))
  have key : Module.Finite ℚ (L.homology i) ∧
      Module.finrank ℚ (L.homology i)
        = if i = 0 then Nat.card {g : Fin n // (1 : ZMod 2) = e ∧ 2 * (g : ℤ) + 1 - n = j} else 0 :=
    finite_and_finrank_homology_map_single
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩)).boundaryMark O)
      ((Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩)).boundaryMark_injective O)
      (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩) O
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩)) ε hε)
      (loopFactor _ n) (fun g => rfl) e j
      (complex.strict n (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩) O
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩)) ε hε) rfl
      L hL i
  have hcard : Nat.card {g : Fin n // (1 : ZMod 2) = e ∧ 2 * (g : ℤ) + 1 - n = j}
      = if e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
    classical
    rw [GradedFactorization.natCard_subtype_eq_ite]
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨g, he, hg⟩
        exact ⟨he.symm, g, g.2, hg.symm⟩
      · rintro ⟨he, a, ha, hj⟩
        exact ⟨⟨a, ha⟩, he.symm, hj.symm⟩
    · rintro g g' ⟨-, hg⟩ ⟨-, hg'⟩
      exact Fin.ext (by omega)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [hcard]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

/-- For `n = 1`, the complex of a closed diagram of the unknot with one crossing, of either sign:
the four ends at the crossing are joined in the pairs `0, 1` and `2, 3`, and the diagram is
directed away from the crossing at the ends `1` and `2`.  The resulting complex of graded rational
vector spaces has homology of dimension one in cohomological degree `0`, even parity and degree
`0`, and none elsewhere. -/
theorem finite_and_finrank_homology_complex_one_of_numCrossings_eq_one (D : Diagram.PD)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (hc : D.numCrossings = 1) (hl : D.loops = 0)
    (he : ∀ d, D.edge d = (d.1, 1 - d.2))
    (hO : ∀ d : Fin D.numCrossings × ZMod 4, O.out (Sum.inl d) = decide (d.2 = 1 ∨ d.2 = 2))
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (j : ℤ)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex 1 (TangleB.PD.ofLinkCode D) O (Marking.minimal (TangleB.PD.ofLinkCode D)) ε hε))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i) = if i = 0 ∧ e = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨N, ed, h1, h2, ov, h3, l⟩ := D
  have hc' : N = 1 := hc
  subst hc'
  have hl' : l = 0 := hl
  subst hl'
  have he' : ed = fun d => (d.1, 1 - d.2) := funext he
  subst he'
  obtain ⟨out, ho1, ho2, ld⟩ := O
  have ho' : out = Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false := by
    funext d
    rcases d with d | p
    · exact hO d
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
  subst ho'
  have hpieces :
      complex.pieces 1
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)) =
      [complex.crossingPiece 1
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0] := rfl
  have h14 :
      (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).1 =
      (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).2.2.2 := rfl
  have h23 :
      (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).2.1 =
      (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).2.2.1 := by
    have h13 : ((1 : ZMod 4) + 3) = 0 := by decide
    have hC :
        (complex.crossingMarks
          (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
          ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
          (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
          0).2.2.1 =
        (Marking.minimal
            (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)).nearMark
          ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
          (Sum.inl ((0 : Fin 1), (1 : ZMod 4) + 3)) := rfl
    rw [h13] at hC
    exact hC.symm ▸ rfl
  have h12 :
      (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).1 ≠
      (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).2.1 := by
    intro h
    have h' := congrArg
      (fun x : ((Marking.minimal
          (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)).Mark
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩) =>
        Sum.elim (fun _ => (0 : ZMod 4))
          (Sum.elim (fun y => Sum.elim (fun z => z.2) (fun _ => 0) y.1.1) (fun _ => 0)) x) h
    exact absurd h' (show ¬ ((2 : ZMod 4) = 1) by decide)
  have hall :
      ∀ x : ((Marking.minimal
            (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)).Mark
          ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩),
      x = (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).1 ∨
      x = (complex.crossingMarks
        (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
        ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
        (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
        0).2.1 := by
    rintro (p | ⟨⟨d, hd⟩, r⟩ | ⟨l, r⟩)
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · rcases d with ⟨c, k⟩ | p
      · obtain ⟨r, hr⟩ := r
        have hc0 : c = 0 := Subsingleton.elim _ _
        subst hc0
        fin_cases k
        · exact absurd hd Bool.false_ne_true
        · have hr' : r < 1 := hr
          obtain rfl : r = 0 := by omega
          exact Or.inr rfl
        · have hr' : r < 1 := hr
          obtain rfl : r = 0 := by omega
          exact Or.inl rfl
        · exact absurd hd Bool.false_ne_true
      · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · exact l.elim0
  exact finite_and_finrank_homology_complex_one_of_pieces_eq
    (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩)
    ⟨Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false, ho1, ho2, ld⟩
    (Marking.minimal (TangleB.PD.ofLinkCode ⟨1, fun d => (d.1, 1 - d.2), h1, h2, ov, h3, 0⟩))
    0 ε hε hpieces h14 h23 h12 hall e j L hL i

namespace complex

/-- The `ℤ/2`-grading of the complex is not an invariant of the knot.  For `n = 1` the complex of
a diagram of the unknot without crossings and the complex of a diagram of the unknot with one
crossing are not isomorphic in the homotopy category of complexes over the homotopy category of
factorizations: the cohomology of the factorizations in odd parity and degree `0` is an additive
functor, and the homology of the resulting complexes of rational vector spaces in cohomological
degree `0` is of dimension one for the first diagram and zero for the second.  So a move of type
I changes the complex: the parity of its homology shifts. -/
theorem not_nonempty_iso_complex_unknot_kink (D D' : Diagram.PD)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (O' : (TangleB.PD.ofLinkCode D').Orientation)
    (hc : D.numCrossings = 0) (hl : D.loops = 1) (hc' : D'.numCrossings = 1) (hl' : D'.loops = 0)
    (he' : ∀ d, D'.edge d = (d.1, 1 - d.2))
    (hO' : ∀ d : Fin D'.numCrossings × ZMod 4,
      O'.out (Sum.inl d) = decide (d.2 = 1 ∨ d.2 = 2))
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p)
    (hε' : ∀ p, O'.out (Sum.inr p) = ε p) :
    ¬ Nonempty
      ((HomotopyCategory.quotient _ _).obj
          (complex 1 (TangleB.PD.ofLinkCode D) O
            (Marking.minimal (TangleB.PD.ofLinkCode D)) ε hε) ≅
        (HomotopyCategory.quotient _ _).obj
          (complex 1 (TangleB.PD.ofLinkCode D') O'
            (Marking.minimal (TangleB.PD.ofLinkCode D')) ε hε')) := by
  rintro ⟨e⟩
  -- cohomology of the factorizations in odd parity and degree `0`, then homology in degree `0`
  let G := cohomologyFunctor (ι := Fin 0 ⊕ Fin 0) (n := 1) (w := boundaryPotential 1 ε)
    (1 : ZMod 2) (0 : ℤ)
  let F : HomotopyCategory (hmfAll (Fin 0 ⊕ Fin 0) 1 (boundaryPotential 1 ε))
      (ComplexShape.up ℤ) ⥤ ModuleCat ℚ :=
    G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) 0
  have key : ∀ K : CochainComplex (hmfAll (Fin 0 ⊕ Fin 0) 1 (boundaryPotential 1 ε)) ℤ,
      F.obj ((HomotopyCategory.quotient _ _).obj K) ≅
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology 0 := fun K =>
    (HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) 0).mapIso
        ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K) ≪≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat ℚ) (ComplexShape.up ℤ) 0).app _
  have h := ((key _).symm ≪≫ F.mapIso e ≪≫ key _).toLinearEquiv.finrank_eq
  rw [(finite_and_finrank_homology_complex_of_loops_eq_one D O hc hl 1 ε hε 1 0 _ rfl 0).2,
    (finite_and_finrank_homology_complex_one_of_numCrossings_eq_one D' O' hc' hl' he' hO' ε hε'
      1 0 _ rfl 0).2] at h
  revert h
  simp

end complex

end KhovanovRozansky
