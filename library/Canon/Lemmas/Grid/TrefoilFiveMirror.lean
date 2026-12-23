/-
The mirror image of the `5 × 5` grid diagram of a trefoil: the greatest Alexander grading of a
non-torsion class of its minus grid homology.
-/
import Canon.Lemmas.Grid.NonTorsion

/-!
# The mirror image of the `5 × 5` grid diagram of a trefoil

`Grid.Diagram.trefoilFiveMirror` is the reflection of `Grid.Diagram.trefoilFive` in a horizontal
line: the decorations of column `i` move from row `j` to row `4 - j`
(`Grid.Diagram.trefoilFiveMirror_O`, `Grid.Diagram.trefoilFiveMirror_X`).  With vertical segments
crossing over horizontal ones it is a diagram of the mirror image of the knot of
`Grid.Diagram.trefoilFive`.

For this diagram the grid state formed by the corners of the squares marked `X` is far from the
top of the Alexander grading, so the criterion `Grid.Diagram.isGreatest_nonTorsion_of_table` does
not apply.  Instead:

* a finite set `T` of grid states such that every grid state is joined to the members of `T` by
  an even number of empty rectangles without `X` gives a function on the chains, the sum of the
  coefficients of the members of `T` at `U_0 = ⋯ = U_(n-1) = 1`, that vanishes on boundaries
  (`Grid.Diagram.sum_coeffAtOne_gradedDifferential`); a cycle on which it takes the value `1`
  is killed by no power of a variable (`Grid.Diagram.X_pow_smul_mk_ne_zero_of_sum_coeffAtOne`);
* the minus grid homology of `Grid.Diagram.trefoilFiveMirror` over the field with two elements
  vanishes in Alexander grading `0` (`Grid.Diagram.trefoilFiveMirror_minusHomologyPiece_zero`):
  the five grid states of Alexander grading `0` are mapped bijectively by the differential to the
  five multiples `U_i x` of the only state `x` of Alexander grading `1`;
* a sum of five grid states of bidegree `(-2, -1)` is a cycle
  (`Grid.Diagram.trefoilFiveMirror_blockedBoundary_cycle`) that meets a set `T` as above in one
  state.

Hence `-1` is the greatest Alexander grading of a bihomogeneous class that is killed by no power
of a variable (`Grid.Diagram.trefoilFiveMirror_isGreatest_nonTorsion`), against `1` for
`Grid.Diagram.trefoilFive`.  The greatest Alexander grading of a non-zero bihomogeneous class is
`1` (`Grid.Diagram.trefoilFiveMirror_isGreatest_ne_zero`): the two differ for this diagram.
-/

namespace Grid

namespace Diagram

section Criterion

variable {n : ℕ} (G : Diagram n)

/-- Over the field with two elements, let `T` be a finite set of grid states such that every grid
state is joined to the members of `T` by an even number of empty rectangles without `X`.  Then
the sum of the coefficients of the members of `T` at `U = 1` vanishes on boundaries. -/
theorem sum_coeffAtOne_gradedDifferential (T : Finset (Equiv.Perm (Fin n)))
    (heven : ∀ y : Equiv.Perm (Fin n),
      (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          (∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (G.X i)))
        then (if y * Equiv.swap a b ∈ T then (1 : ZMod 2) else 0) else 0) = 0)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    ∑ x ∈ T, coeffAtOne (ZMod 2) x (G.gradedDifferential (ZMod 2) (fun _ => 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finset.sum_add_distrib, hf, hg, add_zero]
  | single y p =>
    have hp : (Finsupp.single y p : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
        p • Finsupp.single y 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : ∑ x ∈ T, coeffAtOne (ZMod 2) x
        (G.gradedDifferential (ZMod 2) (fun _ => 1) (Finsupp.single y 1)) = 0 := by
      simp only [coeffAtOne_gradedDifferential_single]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (heven y)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hC hT
      · rw [Finset.sum_ite_eq, if_pos hT]
      · rw [Finset.sum_ite_eq, if_neg hT]
      · exact Finset.sum_const_zero
    rw [hp, map_smul]
    simp only [coeffAtOne_smul]
    rw [← Finset.mul_sum, hsum, mul_zero]

/-- Over the field with two elements, let `T` be a finite set of grid states such that every grid
state is joined to the members of `T` by an even number of empty rectangles without `X`.  A cycle
whose coefficients at the members of `T`, evaluated at `U = 1`, add up to `1` has a homology
class that is killed by no power of a variable. -/
theorem X_pow_smul_mk_ne_zero_of_sum_coeffAtOne (T : Finset (Equiv.Perm (Fin n)))
    (heven : ∀ y : Equiv.Perm (Fin n),
      (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          (∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (G.X i)))
        then (if y * Equiv.swap a b ∈ T then (1 : ZMod 2) else 0) else 0) = 0)
    (z : ↥(LinearMap.ker (G.gradedDifferential (ZMod 2) fun _ => 1)))
    (hz : ∑ x ∈ T, coeffAtOne (ZMod 2) x z.1 = 1) (i : Fin n) (m : ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m •
      (Submodule.Quotient.mk z : endHomology (G.gradedDifferential (ZMod 2) fun _ => 1)) ≠ 0 := by
  intro h0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨c, hc⟩ := h0
  rw [Submodule.subtype_apply, Submodule.coe_smul] at hc
  have h1 := G.sum_coeffAtOne_gradedDifferential T heven c
  rw [hc] at h1
  simp only [coeffAtOne_smul] at h1
  rw [← Finset.mul_sum, hz] at h1
  simp at h1

/-- The sum over a finite set `T` of grid states of the coefficients at `U = 1` of the chain
`a U^m y`: it is `a` if `y` lies in `T` and `0` otherwise. -/
theorem sum_coeffAtOne_monomialEquiv_single (k : Type*) [CommRing k]
    (T : Finset (Equiv.Perm (Fin n))) (y : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (a : k) :
    ∑ x ∈ T, coeffAtOne k x (monomialEquiv n k (Finsupp.single (y, m) a)) =
      if y ∈ T then a else 0 := by
  rw [← Finset.sum_ite_eq T y fun _ => a]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [monomialEquiv_single, coeffAtOne_apply, Finsupp.single_apply]
  split_ifs with h
  · simp [MvPolynomial.eval_monomial]
  · simp

/-- The sum over a finite set `T` of grid states of the coefficients at `U = 1` of a sum of
generators `U^m y`: the number of the generators whose grid state lies in `T`. -/
theorem sum_coeffAtOne_monomialEquiv_sum (k : Type*) [CommRing k]
    (T : Finset (Equiv.Perm (Fin n))) {q : ℕ}
    (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    ∑ x ∈ T, coeffAtOne k x (monomialEquiv n k (∑ i, Finsupp.single (b i) 1)) =
      ∑ i, if (b i).1 ∈ T then (1 : k) else 0 := by
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    sum_coeffAtOne_monomialEquiv_single k T (b i).1 (b i).2 1

end Criterion

/-- The reflection of `Grid.Diagram.trefoilFive` in a horizontal line: the grid diagram of grid
number five with the `O` of column `i` in row `4 - i` and its `X` in row `4 - (i + 2)`, the sum
being taken modulo `5`.  It is a diagram of the mirror image of the knot of
`Grid.Diagram.trefoilFive`. -/
def trefoilFiveMirror : Diagram 5 :=
  ⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
    ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩

/-- The `O`s of `Grid.Diagram.trefoilFiveMirror` are those of `Grid.Diagram.trefoilFive`
reflected in a horizontal line. -/
theorem trefoilFiveMirror_O (i : Fin 5) : trefoilFiveMirror.O i = Fin.rev (trefoilFive.O i) := by
  revert i
  decide

/-- The `X`s of `Grid.Diagram.trefoilFiveMirror` are those of `Grid.Diagram.trefoilFive`
reflected in a horizontal line. -/
theorem trefoilFiveMirror_X (i : Fin 5) : trefoilFiveMirror.X i = Fin.rev (trefoilFive.X i) := by
  revert i
  decide

set_option maxRecDepth 100000 in
/-- All columns of `Grid.Diagram.trefoilFiveMirror` lie on its component. -/
theorem trefoilFiveMirror_columns (c : trefoilFiveMirror.Component) :
    trefoilFiveMirror.columns c = Finset.univ := by
  revert c
  decide +kernel

/-- The table of the Maslov function of `Grid.Diagram.trefoilFiveMirror`: the entry at
`(x 0, x 1, x 2, x 3)` is `M(x)`; the entries at quadruples with a repetition are `0`. -/
def trefoilFiveMirrorMaslov (x : Equiv.Perm (Fin 5)) : ℤ :=
  (
    ![![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -2, -3], ![0, 0, -1, 0, -2], ![0, 0, -2, -3,
    0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, -3, -4], ![0, 0, 0, 0, 0], ![0, -2, 0, 0, -1], ![0, -3, 0,
    -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -2, 0, -3], ![0, -3, 0, 0, -2], ![0, 0, 0, 0, 0], ![0, -2,
    -1, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -1, -2, 0], ![0, -2, 0, -1, 0], ![0, -1, 0, 0, 0], ![0,
    0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -3, -4], ![0, 0, -2, 0, -3],
    ![0, 0, -3, -4, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]], ![![0, 0, 0, -4, -5], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-3, 0, 0, 0, -2],
    ![-4, 0, 0, -3, 0]], ![![0, 0, -3, 0, -4], ![0, 0, 0, 0, 0], ![-4, 0, 0, 0, -3], ![0, 0, 0, 0,
    0], ![-3, 0, -2, 0, 0]], ![![0, 0, -2, -3, 0], ![0, 0, 0, 0, 0], ![-3, 0, 0, -2, 0], ![-2, 0,
    -1, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, -4, -5], ![0, 0, 0, 0, 0], ![0,
    -3, 0, 0, -2], ![0, -4, 0, -3, 0]], ![![0, 0, 0, -5, -6], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![-4, 0, 0, 0, -3], ![-5, 0, 0, -4, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -4, 0, 0, -3], ![-5, 0, 0, 0, -4], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![-2, -3, 0, 0, 0]], ![![0, -3, 0, -2, 0], ![-4, 0, 0, -3, 0], ![0, 0, 0, 0,
    0], ![-1, -2, 0, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, -3, 0, -4], ![0, -4,
    0, 0, -3], ![0, 0, 0, 0, 0], ![0, -3, -2, 0, 0]], ![![0, 0, -4, 0, -5], ![0, 0, 0, 0, 0], ![-5,
    0, 0, 0, -4], ![0, 0, 0, 0, 0], ![-4, 0, -3, 0, 0]], ![![0, -5, 0, 0, -4], ![-6, 0, 0, 0, -5],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-3, -4, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -2, -1, 0, 0], ![-3, 0, -2, 0, 0],
    ![-2, -3, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, -2, -3,
    0], ![0, -3, 0, -2, 0], ![0, -2, -1, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, -3, -4, 0], ![0, 0, 0,
    0, 0], ![-4, 0, 0, -3, 0], ![-3, 0, -2, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -4, 0, -3, 0], ![-5, 0,
    0, -4, 0], ![0, 0, 0, 0, 0], ![-2, -3, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -3, -2, 0, 0], ![-4,
    0, -3, 0, 0], ![-3, -4, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]
    : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (x 0) (x 1) (x 2) (x 3)

/-- The table of the Alexander function of `Grid.Diagram.trefoilFiveMirror`, which takes integer
values: the entry at `(x 0, x 1, x 2, x 3)` is `A(x)`; the entries at quadruples with a
repetition are `0`. -/
def trefoilFiveMirrorAlexander (x : Equiv.Perm (Fin 5)) : ℤ :=
  (
    ![![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -2, -2], ![0, 0, -1, 0, -1], ![0, 0, -1, -1,
    0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, -3, -3], ![0, 0, 0, 0, 0], ![0, -2, 0, 0, -1], ![0, -2, 0,
    -1, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -2, 0, -2], ![0, -2, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, -1,
    0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -1, -1, 0], ![0, -1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0,
    0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -2, -2], ![0, 0, -1, 0, -1], ![0,
    0, -1, -1, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0]], ![![0, 0, 0, -3, -3], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-3, 0, 0, 0, -2],
    ![-3, 0, 0, -2, 0]], ![![0, 0, -2, 0, -2], ![0, 0, 0, 0, 0], ![-3, 0, 0, 0, -2], ![0, 0, 0, 0,
    0], ![-2, 0, -1, 0, 0]], ![![0, 0, -1, -1, 0], ![0, 0, 0, 0, 0], ![-2, 0, 0, -1, 0], ![-1, 0, 0,
    0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, -3, -3], ![0, 0, 0, 0, 0], ![0, -2,
    0, 0, -1], ![0, -2, 0, -1, 0]], ![![0, 0, 0, -3, -3], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-3,
    0, 0, 0, -2], ![-3, 0, 0, -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -3, 0, 0, -2], ![-4, 0, 0, 0, -3], ![0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0], ![-2, -2, 0, 0, 0]], ![![0, -2, 0, -1, 0], ![-3, 0, 0, -2, 0], ![0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, -3, 0, -3], ![0, -3, 0, 0,
    -2], ![0, 0, 0, 0, 0], ![0, -2, -1, 0, 0]], ![![0, 0, -3, 0, -3], ![0, 0, 0, 0, 0], ![-4, 0, 0,
    0, -3], ![0, 0, 0, 0, 0], ![-3, 0, -2, 0, 0]], ![![0, -4, 0, 0, -3], ![-5, 0, 0, 0, -4], ![0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0], ![-3, -3, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -2, -1, 0, 0], ![-3, 0, -2, 0, 0], ![-2,
    -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, -2, -2, 0],
    ![0, -2, 0, -1, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, -2, -2, 0], ![0, 0, 0, 0,
    0], ![-3, 0, 0, -2, 0], ![-2, 0, -1, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -3, 0, -2, 0], ![-4, 0, 0,
    -3, 0], ![0, 0, 0, 0, 0], ![-2, -2, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -2, -1, 0, 0], ![-3, 0,
    -2, 0, 0], ![-2, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]
    : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (x 0) (x 1) (x 2) (x 3)

set_option maxRecDepth 100000 in
/-- The Maslov function of `Grid.Diagram.trefoilFiveMirror` is given by its table. -/
theorem trefoilFiveMirror_maslov (x : Equiv.Perm (Fin 5)) :
    trefoilFiveMirror.maslov x = trefoilFiveMirrorMaslov x := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Alexander function of `Grid.Diagram.trefoilFiveMirror` is given by its table. -/
theorem trefoilFiveMirror_alexander (x : Equiv.Perm (Fin 5)) (c : trefoilFiveMirror.Component) :
    trefoilFiveMirror.alexander x c = trefoilFiveMirrorAlexander x := by
  revert x c
  decide +kernel

set_option maxRecDepth 100000 in
/-- The values of the tables of `Grid.Diagram.trefoilFiveMirror`: the Alexander function is at
most `1`; where it is `1` the Maslov function is `0`, and where it is `0` the Maslov function is
`-1`. -/
theorem trefoilFiveMirror_table_cases (x : Equiv.Perm (Fin 5)) :
    trefoilFiveMirrorAlexander x ≤ 1 ∧
      (trefoilFiveMirrorAlexander x = 1 → trefoilFiveMirrorMaslov x = 0) ∧
      (trefoilFiveMirrorAlexander x = 0 → trefoilFiveMirrorMaslov x = -1) := by
  revert x
  decide +kernel

/-- The component of the link of `Grid.Diagram.trefoilFiveMirror`. -/
theorem trefoilFiveMirror_nonempty_component : Nonempty trefoilFiveMirror.Component :=
  ⟨trefoilFiveMirror.comp 0⟩

/-- The generators of bidegree `(-1, 0)` of `Grid.Diagram.trefoilFiveMirror`: the grid states of
Alexander grading `0`. -/
def trefoilFiveMirrorGens_Neg1_0 : Fin 5 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![0, 4, 2, 3, 1], ![0, 4, 2, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![0, 4, 3, 1, 2], ![0, 3, 4, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![1, 4, 3, 2, 0], ![4, 0, 3, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![4, 0, 3, 2, 1], ![1, 4, 3, 2, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

/-- The generators of bidegree `(-2, 0)` of `Grid.Diagram.trefoilFiveMirror`: the multiples by a
variable of the grid state of Alexander grading `1`. -/
def trefoilFiveMirrorGens_Neg2_0 : Fin 5 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩, ![1, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorGens_Neg1_0` has no repetition. -/
theorem trefoilFiveMirrorGens_Neg1_0_injective :
    Function.Injective trefoilFiveMirrorGens_Neg1_0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorGens_Neg2_0` has no repetition. -/
theorem trefoilFiveMirrorGens_Neg2_0_injective :
    Function.Injective trefoilFiveMirrorGens_Neg2_0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- There is no generator of bidegree `(0, 0)` of `Grid.Diagram.trefoilFiveMirror`. -/
theorem trefoilFiveMirrorGens_0_0_range :
    Set.range (Fin.elim0 : Fin 0 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ)) =
      {g | (∀ i ∈ (∅ : Finset (Fin 5)), g.2 i = 0) ∧
        trefoilFiveMirror.generatorDegree g = (0, fun _ => ((0 : ℤ) : ℚ))} :=
  haveI := trefoilFiveMirror_nonempty_component
  trefoilFiveMirror.range_eq_generators_of_table trefoilFiveMirrorMaslov
    trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
    trefoilFiveMirror_columns ∅ 0 0 Fin.elim0 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorGens_Neg1_0` consists of all generators of its
bidegree. -/
theorem trefoilFiveMirrorGens_Neg1_0_range :
    Set.range trefoilFiveMirrorGens_Neg1_0 =
      {g | (∀ i ∈ (∅ : Finset (Fin 5)), g.2 i = 0) ∧
        trefoilFiveMirror.generatorDegree g = (-1, fun _ => ((0 : ℤ) : ℚ))} :=
  haveI := trefoilFiveMirror_nonempty_component
  trefoilFiveMirror.range_eq_generators_of_table trefoilFiveMirrorMaslov
    trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
    trefoilFiveMirror_columns ∅ (-1) 0 trefoilFiveMirrorGens_Neg1_0 (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorGens_Neg2_0` consists of all generators of its
bidegree. -/
theorem trefoilFiveMirrorGens_Neg2_0_range :
    Set.range trefoilFiveMirrorGens_Neg2_0 =
      {g | (∀ i ∈ (∅ : Finset (Fin 5)), g.2 i = 0) ∧
        trefoilFiveMirror.generatorDegree g = (-2, fun _ => ((0 : ℤ) : ℚ))} :=
  haveI := trefoilFiveMirror_nonempty_component
  trefoilFiveMirror.range_eq_generators_of_table trefoilFiveMirrorMaslov
    trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
    trefoilFiveMirror_columns ∅ (-2) 0 trefoilFiveMirrorGens_Neg2_0 (by decide +kernel)
    (by decide +kernel)

/-- The empty rectangles without `X` leaving the grid states of Alexander grading `0` of
`Grid.Diagram.trefoilFiveMirror`: the columns of each rectangle and the index of the generator of
bidegree `(-2, 0)` reached. -/
def trefoilFiveMirrorHints_Neg1_0 : Fin 5 → List ((Fin 5 × Fin 5) × Fin 5) :=
  ![[((1, 2), 3)],
    [((2, 3), 2)],
    [((3, 4), 1)],
    [((4, 0), 0)],
    [((0, 1), 4)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorHints_Neg1_0` is a complete account of these
rectangles. -/
theorem trefoilFiveMirrorHints_Neg1_0_ok (i : Fin 5) :
    trefoilFiveMirror.HintOK ∅ trefoilFiveMirrorGens_Neg2_0 (trefoilFiveMirrorGens_Neg1_0 i)
      (trefoilFiveMirrorHints_Neg1_0 i) := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- No empty rectangle without `X` leaves the grid state of Alexander grading `1` of
`Grid.Diagram.trefoilFiveMirror`. -/
theorem trefoilFiveMirrorHints_Neg2_0_ok (i : Fin 5) :
    trefoilFiveMirror.HintOK ∅ (Fin.elim0 : Fin 0 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ))
      (trefoilFiveMirrorGens_Neg2_0 i) [] := by
  revert i
  decide +kernel

/-- The inverse of the matrix of the differential from the generators of bidegree `(-1, 0)` of
`Grid.Diagram.trefoilFiveMirror` to those of bidegree `(-2, 0)`. -/
def trefoilFiveMirrorCert : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1]]

set_option maxRecDepth 1000000 in
/-- The homology of `Grid.Diagram.trefoilFiveMirror` over the field with two elements vanishes in
bidegree `(-1, 0)`: no combination of the five grid states of Alexander grading `0` is a cycle. -/
theorem trefoilFiveMirror_blockedHomology_linearEquiv_Neg1_0 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFiveMirror.blockedHomology (ZMod 2) S ∅ (-1) (fun _ => ((0 : ℤ) : ℚ))
      ≃ₗ[ZMod 2] (Fin 0 → ZMod 2)) :=
  trefoilFiveMirror.nonempty_blockedHomology_linearEquiv_of_hints S ∅ (-1) 0 (by norm_num) _
    Fin.elim0 trefoilFiveMirrorGens_Neg1_0 trefoilFiveMirrorGens_Neg2_0
    (fun i => i.elim0) trefoilFiveMirrorGens_Neg1_0_injective
    trefoilFiveMirrorGens_Neg2_0_injective
    trefoilFiveMirrorGens_0_0_range trefoilFiveMirrorGens_Neg1_0_range
    Fin.elim0 trefoilFiveMirrorHints_Neg1_0 (fun i => i.elim0) trefoilFiveMirrorHints_Neg1_0_ok
    0 0 0 trefoilFiveMirrorCert
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
/-- The homology of `Grid.Diagram.trefoilFiveMirror` over the field with two elements vanishes in
bidegree `(-2, 0)`: every multiple by a variable of the grid state of Alexander grading `1` is a
boundary. -/
theorem trefoilFiveMirror_blockedHomology_linearEquiv_Neg2_0 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFiveMirror.blockedHomology (ZMod 2) S ∅ (-2) (fun _ => ((0 : ℤ) : ℚ))
      ≃ₗ[ZMod 2] (Fin 0 → ZMod 2)) :=
  trefoilFiveMirror.nonempty_blockedHomology_linearEquiv_of_hints S ∅ (-2) (-1) (by norm_num) _
    trefoilFiveMirrorGens_Neg1_0 trefoilFiveMirrorGens_Neg2_0 Fin.elim0
    trefoilFiveMirrorGens_Neg1_0_injective trefoilFiveMirrorGens_Neg2_0_injective
    (fun i => i.elim0)
    trefoilFiveMirrorGens_Neg1_0_range trefoilFiveMirrorGens_Neg2_0_range
    trefoilFiveMirrorHints_Neg1_0 (fun _ => []) trefoilFiveMirrorHints_Neg1_0_ok
    trefoilFiveMirrorHints_Neg2_0_ok
    0 0 trefoilFiveMirrorCert 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The minus grid homology of `Grid.Diagram.trefoilFiveMirror` over the field with two elements
vanishes in Alexander grading `0`. -/
theorem trefoilFiveMirror_minusHomologyPiece_zero (d : ℤ) :
    trefoilFiveMirror.minusHomologyPiece (ZMod 2) (fun _ => 1) d (fun _ => ((0 : ℤ) : ℚ)) =
      ⊥ := by
  have := trefoilFiveMirror_nonempty_component
  have hsub : ∀ d : ℤ, d = -1 ∨ d = -2 →
      trefoilFiveMirror.minusHomologyPiece (ZMod 2) (fun _ => 1) d (fun _ => ((0 : ℤ) : ℚ)) =
        ⊥ := by
    intro d hd
    have hsing : Subsingleton (trefoilFiveMirror.blockedHomology (ZMod 2) (fun _ => 1) ∅ d
        (fun _ => ((0 : ℤ) : ℚ))) := by
      rcases hd with rfl | rfl
      · obtain ⟨e⟩ := trefoilFiveMirror_blockedHomology_linearEquiv_Neg1_0 fun _ => 1
        exact e.toEquiv.subsingleton
      · obtain ⟨e⟩ := trefoilFiveMirror_blockedHomology_linearEquiv_Neg2_0 fun _ => 1
        exact e.toEquiv.subsingleton
    have hD : trefoilFiveMirror.minusDifferential (ZMod 2) (fun _ => 1) =
        trefoilFiveMirror.gradedDifferential (ZMod 2) fun _ => 1 :=
      trefoilFiveMirror.minusDifferential_eq (ZMod 2) _
        (isSignFunction_of_two_eq_zero (by decide) _)
    obtain ⟨e⟩ := trefoilFiveMirror.nonempty_blockedHomology_empty_addEquiv_gradedHomologyPiece
      (ZMod 2) (fun _ => 1) d (fun _ => ((0 : ℤ) : ℚ))
    have hsing' : Subsingleton ↥(trefoilFiveMirror.gradedHomologyPiece (ZMod 2) (fun _ => 1) d
        (fun _ => ((0 : ℤ) : ℚ))) := e.symm.toEquiv.subsingleton
    have hbot : trefoilFiveMirror.gradedHomologyPiece (ZMod 2) (fun _ => 1) d
        (fun _ => ((0 : ℤ) : ℚ)) = ⊥ := AddSubgroup.eq_bot_of_subsingleton _
    unfold minusHomologyPiece minusHomology
    rw [hD]
    exact hbot
  by_cases hd : d = -1 ∨ d = -2
  · exact hsub d hd
  · refine trefoilFiveMirror.minusHomologyPiece_eq_bot_of_forall_ne (ZMod 2) (fun _ => 1) d _
      fun x m => trefoilFiveMirror.generatorDegree_ne_of_table trefoilFiveMirrorMaslov
        trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
        trefoilFiveMirror_columns d 0 (fun x hx => ?_) (x, m)
    obtain ⟨h1, h2, h3⟩ := trefoilFiveMirror_table_cases x
    intro h
    have hA : trefoilFiveMirrorAlexander x = 0 ∨ trefoilFiveMirrorAlexander x = 1 := by omega
    rcases hA with hA | hA
    · have := h3 hA
      omega
    · have := h2 hA
      omega

/-- Five grid states of bidegree `(-2, -1)` of `Grid.Diagram.trefoilFiveMirror`, whose sum is a
cycle of the associated graded grid complex over the field with two elements. -/
def trefoilFiveMirrorCycle : Fin 5 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 2, 4, 3, 1], ![0, 4, 1, 3, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![0, 4, 1, 3, 2], ![0, 2, 4, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![0, 4, 2, 1, 3], ![0, 3, 2, 4, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 4, 0, 3, 1], ![2, 4, 0, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

/-- The generators of bidegree `(-3, -1)` of `Grid.Diagram.trefoilFiveMirror` reached from the
members of `Grid.Diagram.trefoilFiveMirrorCycle` through an empty rectangle without `X`. -/
def trefoilFiveMirrorCycleTargets : Fin 7 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 1, 4, 3, 2], ![0, 1, 4, 3, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![0, 4, 2, 3, 1], ![0, 4, 2, 3, 1], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![0, 4, 2, 3, 1], ![0, 4, 2, 3, 1], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![0, 4, 3, 1, 2], ![0, 3, 4, 2, 1], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![1, 4, 0, 3, 2], ![2, 0, 4, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 0, 4, 3, 1], ![1, 4, 0, 3, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

/-- The empty rectangles without `X` leaving the members of
`Grid.Diagram.trefoilFiveMirrorCycle`: the columns of each rectangle and the index in
`Grid.Diagram.trefoilFiveMirrorCycleTargets` of the generator reached. -/
def trefoilFiveMirrorCycleHints : Fin 5 → List ((Fin 5 × Fin 5) × Fin 7) :=
  ![[((0, 1), 6), ((1, 2), 3), ((1, 3), 1), ((4, 1), 0)],
    [((1, 3), 3), ((2, 3), 1)],
    [((0, 2), 5), ((1, 2), 0), ((2, 3), 4), ((2, 4), 2)],
    [((2, 4), 4), ((3, 4), 2)],
    [((1, 2), 6), ((4, 0), 5)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorCycleHints` is a complete account of these
rectangles. -/
theorem trefoilFiveMirrorCycleHints_ok (i : Fin 5) :
    trefoilFiveMirror.HintOK ∅ trefoilFiveMirrorCycleTargets (trefoilFiveMirrorCycle i)
      (trefoilFiveMirrorCycleHints i) := by
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- The sum of the members of `Grid.Diagram.trefoilFiveMirrorCycle` is a cycle over the field
with two elements: every generator is reached from them through an even number of empty
rectangles without `X`. -/
theorem trefoilFiveMirror_blockedBoundary_cycle (S : EmptyRectB 5 → ℤˣ) :
    trefoilFiveMirror.blockedBoundary (ZMod 2) S ∅
      (∑ i, Finsupp.single (trefoilFiveMirrorCycle i) (1 : ZMod 2)) = 0 := by
  have hcount : ∀ j : Fin 7, ∑ i : Fin 5,
      ((((trefoilFiveMirrorCycleHints i).map Prod.snd).count j : ℕ) : ZMod 2) = 0 := by
    decide +kernel
  rw [map_sum]
  simp only [fun i => trefoilFiveMirror.blockedBoundary_single_of_hintOK S ∅
    trefoilFiveMirrorCycleTargets (trefoilFiveMirrorCycle i) (trefoilFiveMirrorCycleHints i)
    (trefoilFiveMirrorCycleHints_ok i)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finsupp.single_finsetSum, hcount j, Finsupp.single_zero]

/-- A set of eight grid states of `Grid.Diagram.trefoilFiveMirror` such that every grid state is
joined to its members by an even number of empty rectangles without `X`; it contains exactly one
member of `Grid.Diagram.trefoilFiveMirrorCycle`. -/
def trefoilFiveMirrorCocycle : Finset (Equiv.Perm (Fin 5)) :=
  {⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by decide, by decide⟩,
    ⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩,
    ⟨![1, 0, 2, 4, 3], ![1, 0, 2, 4, 3], by decide, by decide⟩,
    ⟨![1, 4, 2, 3, 0], ![4, 0, 2, 3, 1], by decide, by decide⟩,
    ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩,
    ⟨![2, 1, 4, 3, 0], ![4, 1, 0, 3, 2], by decide, by decide⟩,
    ⟨![4, 1, 3, 2, 0], ![4, 1, 3, 2, 0], by decide, by decide⟩,
    ⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩}

set_option maxRecDepth 100000 in
/-- Every grid state of `Grid.Diagram.trefoilFiveMirror` is joined to the members of
`Grid.Diagram.trefoilFiveMirrorCocycle` by an even number of empty rectangles without `X`. -/
theorem trefoilFiveMirrorCocycle_even (y : Equiv.Perm (Fin 5)) :
    (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
        (∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (trefoilFiveMirror.X i)))
      then (if y * Equiv.swap a b ∈ trefoilFiveMirrorCocycle then (1 : ZMod 2) else 0)
      else 0) = 0 := by
  revert y
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The greatest Alexander grading of a non-torsion class of the mirror diagram.**  For
`Grid.Diagram.trefoilFiveMirror`, `-1` is the greatest Alexander grading of a bihomogeneous class
of the minus grid homology over the field with two elements that is killed by no power of a
variable. -/
theorem trefoilFiveMirror_isGreatest_nonTorsion :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ trefoilFiveMirror.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin 5) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin 5) (ZMod 2)) ^ m • ξ ≠ 0} (-1) := by
  have := trefoilFiveMirror_nonempty_component
  have hD : trefoilFiveMirror.minusDifferential (ZMod 2) (fun _ => 1) =
      trefoilFiveMirror.gradedDifferential (ZMod 2) fun _ => 1 :=
    trefoilFiveMirror.minusDifferential_eq (ZMod 2) _
      (isSignFunction_of_two_eq_zero (by decide) _)
  constructor
  · -- the class of the cycle
    have hker : (∑ i, Finsupp.single (trefoilFiveMirrorCycle i) (1 : ZMod 2)) ∈
        LinearMap.ker (trefoilFiveMirror.blockedBoundary (ZMod 2) (fun _ => 1) ∅) :=
      LinearMap.mem_ker.2 (trefoilFiveMirror_blockedBoundary_cycle _)
    have hdeg : ∀ i, trefoilFiveMirror.generatorDegree (trefoilFiveMirrorCycle i) =
        (-2, fun _ => (((-1 : ℤ)) : ℚ)) := by
      have htab : ∀ i, trefoilFiveMirrorMaslov (trefoilFiveMirrorCycle i).1 -
          2 * ∑ j, ((trefoilFiveMirrorCycle i).2 j : ℤ) = -2 ∧
          trefoilFiveMirrorAlexander (trefoilFiveMirrorCycle i).1 -
            ∑ j, ((trefoilFiveMirrorCycle i).2 j : ℤ) = -1 := by
        decide +kernel
      intro i
      exact (trefoilFiveMirror.generatorDegree_eq_iff_of_table trefoilFiveMirrorMaslov
        trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
        trefoilFiveMirror_columns _ _ _ _).2 (htab i)
    have hpiece : (∑ i, Finsupp.single (trefoilFiveMirrorCycle i) (1 : ZMod 2)) ∈
        trefoilFiveMirror.gradedPiece (ZMod 2) ∅ (-2) (fun _ => (((-1 : ℤ)) : ℚ)) :=
      Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported _ _
        ⟨fun j hj => absurd hj (Finset.notMem_empty j), hdeg i⟩
    have hz : monomialEquiv 5 (ZMod 2)
        (∑ i, Finsupp.single (trefoilFiveMirrorCycle i) (1 : ZMod 2)) ∈
        LinearMap.ker (trefoilFiveMirror.gradedDifferential (ZMod 2) fun _ => 1) := by
      rw [LinearMap.mem_ker, ← trefoilFiveMirror.monomialEquiv_blockedBoundary (ZMod 2),
        LinearMap.mem_ker.1 hker, map_zero]
    refine ⟨-2, ?_⟩
    unfold minusHomologyPiece minusHomology
    rw [hD]
    refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_, ?_⟩
    · exact mk_mem_endHomologyClasses _ _ _
        ((trefoilFiveMirror.mem_gradedPiece_iff_monomialEquiv_mem (ZMod 2) _ _ _).1 hpiece)
    · intro i m
      refine trefoilFiveMirror.X_pow_smul_mk_ne_zero_of_sum_coeffAtOne trefoilFiveMirrorCocycle
        trefoilFiveMirrorCocycle_even _ ?_ i m
      have hmeet : ∑ i : Fin 5,
          (if (trefoilFiveMirrorCycle i).1 ∈ trefoilFiveMirrorCocycle then (1 : ZMod 2) else 0) =
            1 := by
        decide +kernel
      exact (sum_coeffAtOne_monomialEquiv_sum (ZMod 2) trefoilFiveMirrorCocycle
        trefoilFiveMirrorCycle).trans hmeet
  · rintro a ⟨d, ξ, hξ, hnt⟩
    by_contra hlt
    have h0 : 0 ≤ a := by omega
    rcases h0.eq_or_lt with h0 | h0
    · -- Alexander grading `0`: the homology vanishes
      subst h0
      rw [trefoilFiveMirror_minusHomologyPiece_zero d, AddSubgroup.mem_bot] at hξ
      exact hnt 0 0 (by rw [hξ, smul_zero])
    · rcases (show (1 : ℤ) ≤ a from h0).eq_or_lt with h1 | h1
      · -- Alexander grading `1`: a variable maps it into Alexander grading `0`
        subst h1
        have hX := trefoilFiveMirror.X_smul_mem_minusHomologyPiece (ZMod 2) (fun _ => 1)
          (0 : Fin 5) hξ
        have hs : ((fun _ => ((1 : ℤ) : ℚ)) - Pi.single (trefoilFiveMirror.comp 0) 1 :
            trefoilFiveMirror.Component → ℚ) = fun _ => ((0 : ℤ) : ℚ) := by
          funext c
          have hc : trefoilFiveMirror.comp 0 = c :=
            trefoilFiveMirror.mem_columns.1 (by rw [trefoilFiveMirror_columns]; simp)
          rw [Pi.sub_apply, ← hc, Pi.single_eq_same]
          norm_num
        rw [hs, trefoilFiveMirror_minusHomologyPiece_zero, AddSubgroup.mem_bot] at hX
        exact hnt 0 1 (by rw [pow_one]; exact hX)
      · -- Alexander grading at least `2`: no generator
        have hbot := trefoilFiveMirror.minusHomologyPiece_eq_bot_of_forall_ne (ZMod 2)
          (fun _ => 1) d (fun _ => (a : ℚ)) fun x m =>
            trefoilFiveMirror.generatorDegree_ne_of_table trefoilFiveMirrorMaslov
              trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
              trefoilFiveMirror_columns d a
              (fun x hx => absurd hx (by have := (trefoilFiveMirror_table_cases x).1; omega))
              (x, m)
        rw [hbot, AddSubgroup.mem_bot] at hξ
        exact hnt 0 0 (by rw [hξ, smul_zero])

/-- The generator of bidegree `(0, 1)` of `Grid.Diagram.trefoilFiveMirror`: the grid state of
Alexander grading `1`. -/
def trefoilFiveMirrorGens_0_1 : Fin 1 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveMirrorGens_0_1` consists of all generators of its
bidegree. -/
theorem trefoilFiveMirrorGens_0_1_range :
    Set.range trefoilFiveMirrorGens_0_1 =
      {g | (∀ i ∈ (∅ : Finset (Fin 5)), g.2 i = 0) ∧
        trefoilFiveMirror.generatorDegree g = (0, fun _ => ((1 : ℤ) : ℚ))} :=
  haveI := trefoilFiveMirror_nonempty_component
  trefoilFiveMirror.range_eq_generators_of_table trefoilFiveMirrorMaslov
    trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
    trefoilFiveMirror_columns ∅ 0 1 trefoilFiveMirrorGens_0_1 (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
/-- **The greatest Alexander grading of a non-zero class of the mirror diagram.**  For
`Grid.Diagram.trefoilFiveMirror`, `1` is the greatest Alexander grading of a non-zero
bihomogeneous class of the minus grid homology over the field with two elements: the class of
the grid state of Alexander grading `1`, which no empty rectangle without `X` leaves or reaches.
This class is killed by every variable, so the greatest Alexander grading of a class killed by no
power of a variable is smaller (`Grid.Diagram.trefoilFiveMirror_isGreatest_nonTorsion`). -/
theorem trefoilFiveMirror_isGreatest_ne_zero :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ trefoilFiveMirror.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ξ ≠ 0} 1 := by
  have := trefoilFiveMirror_nonempty_component
  have hD : trefoilFiveMirror.minusDifferential (ZMod 2) (fun _ => 1) =
      trefoilFiveMirror.gradedDifferential (ZMod 2) fun _ => 1 :=
    trefoilFiveMirror.minusDifferential_eq (ZMod 2) _
      (isSignFunction_of_two_eq_zero (by decide) _)
  constructor
  · have hb : Function.Injective trefoilFiveMirrorGens_0_1 := fun i j _ => Subsingleton.elim i j
    have h0 : ∀ (j : Fin 1) (a c : Fin 5),
        ¬ trefoilFiveMirror.RectAllowed ∅ (trefoilFiveMirrorGens_0_1 j).1 a c := by
      decide +kernel
    obtain ⟨e⟩ := trefoilFiveMirror.nonempty_blockedHomology_linearEquiv_of_isolated (ZMod 2)
      (fun _ => 1) ∅ 0 (fun _ => ((1 : ℤ) : ℚ)) trefoilFiveMirrorGens_0_1 hb
      (fun g _ => trefoilFiveMirror.generatorDegree_ne_of_table trefoilFiveMirrorMaslov
        trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
        trefoilFiveMirror_columns (0 + 1) 1 (fun x hx => by
          obtain ⟨h1, h2, -⟩ := trefoilFiveMirror_table_cases x
          have := h2 (by omega)
          omega) g)
      trefoilFiveMirrorGens_0_1_range h0
    obtain ⟨e'⟩ := trefoilFiveMirror.nonempty_blockedHomology_empty_addEquiv_gradedHomologyPiece
      (ZMod 2) (fun _ => 1) 0 (fun _ => ((1 : ℤ) : ℚ))
    have hη : e' (e.symm fun _ => 1) ≠ 0 := by
      intro h
      have h1 : e.symm (fun _ => 1) = 0 := (AddEquiv.map_eq_zero_iff e').1 h
      have h2 : (fun _ : Fin 1 => (1 : ZMod 2)) = 0 := (LinearEquiv.map_eq_zero_iff e.symm).1 h1
      exact one_ne_zero (congrFun h2 0)
    refine ⟨0, ?_⟩
    unfold minusHomologyPiece minusHomology
    rw [hD]
    exact ⟨(e' (e.symm fun _ => 1)).1, (e' (e.symm fun _ => 1)).2, fun h => hη (Subtype.ext h)⟩
  · rintro a ⟨d, ξ, hξ, hne⟩
    by_contra hlt
    have hbot := trefoilFiveMirror.minusHomologyPiece_eq_bot_of_forall_ne (ZMod 2)
      (fun _ => 1) d (fun _ => (a : ℚ)) fun x m =>
        trefoilFiveMirror.generatorDegree_ne_of_table trefoilFiveMirrorMaslov
          trefoilFiveMirrorAlexander trefoilFiveMirror_maslov trefoilFiveMirror_alexander
          trefoilFiveMirror_columns d a
          (fun x hx => absurd hx (by have := (trefoilFiveMirror_table_cases x).1; omega))
          (x, m)
    rw [hbot, AddSubgroup.mem_bot] at hξ
    exact hne hξ

end Diagram

end Grid
