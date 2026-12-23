/-
The Kauffman bracket of the cables of a diagram without crossings, and of the empty cable.
-/
import Canon.Diagram.Cable
import Canon.LinkPoly.KauffmanBracket
import Mathlib.Algebra.Polynomial.Laurent
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Canon.Lemmas.LinkPoly.ChebyshevLoop

/-!
# The Kauffman bracket of cables: first values

A cable of a diagram without crossings consists of circles, as many as the prescribed numbers of
copies add up to, so its Kauffman bracket is a power of the value of a circle; the cable in which
every component is removed is the empty diagram, with bracket `1`.  The sums over cables that
extend the bracket to polynomials in the components, and the coloured Jones expression built on
them, are evaluated in these two cases.  These sums are written out in the statements: this file
does not import the files that name them, so that the tests of those definitions can use it.

## Main results

* `Diagram.PD.cable_numCrossings_of_numCrossings_eq_zero`,
  `Diagram.PD.cable_loops_of_numCrossings_eq_zero`: the cables of a diagram without crossings.
* `LinkPoly.bracketAt_of_numCrossings_eq_zero`, `LinkPoly.bracketAt_cable_of_numCrossings_eq_zero`:
  their Kauffman state sums.
* `LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero`: the sum over
  the cables of a diagram without crossings is a product of values of polynomials.
* `LinkPoly.coloredJonesSum_of_numCrossings_eq_zero`,
  `LinkPoly.coloredJonesSum_unit_T_of_numCrossings_eq_zero`: the coloured Jones expression of a
  diagram without crossings; `LinkPoly.coloredJonesSum_one`: the colour `1` gives `1`.
* `LinkPoly.coloredJonesSum_two`, `LinkPoly.coloredJonesSum_three`: the colours `2` and `3` in
  terms of the Kauffman state sums of the cables with one copy and with two copies.
-/

namespace Diagram

namespace PD

/-- A cable of a diagram without crossings has no crossings. -/
theorem cable_numCrossings_of_numCrossings_eq_zero (D : PD) (m : D.Component → ℕ)
    (h : D.numCrossings = 0) : (D.cable m).numCrossings = 0 := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  show ∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0) = 0
  exact Finset.sum_of_isEmpty _

/-- In a cable of a diagram without crossings every component is drawn as many times as
prescribed: the number of components of the cable is the sum of the prescribed numbers. -/
theorem cable_loops_of_numCrossings_eq_zero (D : PD) (m : D.Component → ℕ)
    (h : D.numCrossings = 0) : (D.cable m).loops = ∑ i, m i := by
  have hE : IsEmpty D.Dart := ⟨fun d => by have := d.1.2; omega⟩
  show (∑ i : D.Component,
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1 then m i else 0) = ∑ i, m i
  exact Finset.sum_congr rfl fun i _ => if_pos fun d => isEmptyElim d

/-- A diagram without crossings has as many components as it has loops. -/
theorem card_component_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) :
    Fintype.card D.Component = D.loops := by
  have hE : IsEmpty D.Dart := ⟨fun d => by have := d.1.2; omega⟩
  have hQ : IsEmpty (Quotient D.componentSetoid) :=
    ⟨fun q => Quotient.inductionOn q fun d => hE.false d⟩
  have : Fintype.card D.Component =
      Fintype.card (Quotient D.componentSetoid) + Fintype.card (Fin D.loops) :=
    Fintype.card_sum
  rw [this, Fintype.card_eq_zero, Fintype.card_fin, zero_add]

/-- The cable in which every component is removed has no crossings. -/
theorem cable_zero_numCrossings (D : PD) : (D.cable fun _ => 0).numCrossings = 0 := by
  show ∑ c : D.Crossing, D.strandMult (fun _ => 0) (c, 1) * D.strandMult (fun _ => 0) (c, 0) = 0
  exact Finset.sum_eq_zero fun _ _ => Nat.zero_mul _

/-- The cable in which every component is removed has no loops. -/
theorem cable_zero_loops (D : PD) : (D.cable fun _ => 0).loops = 0 := by
  show (∑ i : D.Component,
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable (fun _ => 0) d.1 then 0 else 0) = 0
  exact Finset.sum_eq_zero fun _ _ => ite_self _

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The Kauffman state sum of a diagram without crossings is the value of a circle to the power
the number of loops. -/
theorem bracketAt_of_numCrossings_eq_zero (A : Rˣ) (D : PD) (h : D.numCrossings = 0) :
    bracketAt A D = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.loops := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have key : ∀ (β : Type) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
    fun β inst hβ => @Fintype.card_eq_zero β inst hβ
  have hc : ∀ s : D.State, D.numCircles s = D.loops := by
    intro s
    have h0 : numCycles (D.smoothPerm s * D.edgePerm) = 0 :=
      key _ _ ⟨fun q => q.inductionOn fun d => isEmptyElim d.1⟩
    show numCycles (D.smoothPerm s * D.edgePerm) / 2 + D.loops = D.loops
    rw [h0, Nat.zero_div, zero_add]
  unfold bracketAt
  rw [Fintype.sum_eq_single (fun _ => false) fun s hs => absurd (Subsingleton.elim _ _) hs, hc]
  simp

/-- The Kauffman state sum of a cable of a diagram without crossings: the value of a circle to
the power the total number of copies. -/
theorem bracketAt_cable_of_numCrossings_eq_zero (A : Rˣ) (D : PD) (h : D.numCrossings = 0)
    (m : D.Component → ℕ) :
    bracketAt A (D.cable m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ ∑ i, m i := by
  rw [bracketAt_of_numCrossings_eq_zero A _ (D.cable_numCrossings_of_numCrossings_eq_zero m h),
    D.cable_loops_of_numCrossings_eq_zero m h]

/-- For a diagram without crossings, the sum over the cables that extends the Kauffman state sum
to a family of polynomials, one for each component, is the product of the values of the
polynomials at the value of a circle. -/
theorem sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero (A : Rˣ) (D : PD)
    (h : D.numCrossings = 0) (p : D.Component → Polynomial R) :
    ∑ m ∈ Fintype.piFinset fun i => (p i).support,
        (∏ i, (p i).coeff (m i)) * bracketAt A (D.cable m) =
      ∏ i, (p i).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  rw [← sum_piFinset_prod_coeff_mul_prod_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bracketAt_cable_of_numCrossings_eq_zero A D h, Finset.prod_pow_eq_pow_sum]

/-- The cable in which every component is removed has the Kauffman state sum `1` of the empty
diagram. -/
theorem bracketAt_cable_zero (A : Rˣ) (D : PD) : bracketAt A (D.cable fun _ => 0) = 1 := by
  rw [bracketAt_of_numCrossings_eq_zero A _ D.cable_zero_numCrossings, D.cable_zero_loops,
    pow_zero]

/-- The sum over the cables that extends the Kauffman state sum to polynomials is `1` when every
component carries the constant polynomial `1`. -/
theorem sum_piFinset_prod_coeff_mul_bracketAt_cable_one (A : Rˣ) (D : PD) :
    ∑ m ∈ Fintype.piFinset fun _ : D.Component => (1 : Polynomial R).support,
        (∏ i, (1 : Polynomial R).coeff (m i)) * bracketAt A (D.cable m) = 1 := by
  nontriviality R
  have h := sum_piFinset_prod_coeff_mul_monomial (R := R) (fun _ : D.Component => 0)
    fun m => bracketAt A (D.cable m)
  simp only [pow_zero] at h
  rw [h, bracketAt_cable_zero]

/-- The writhe of an oriented diagram without crossings is zero. -/
theorem writhe_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0) :
    D.writhe o = 0 := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  exact Finset.sum_of_isEmpty _

/-- The coloured Jones expression of an oriented diagram without crossings, with the sum over
the cables written out: each loop contributes `(-1) ^ (n - 1)` times the value of the Chebyshev
polynomial `S_{n-1}` at the value of a circle. -/
theorem coloredJonesSum_of_numCrossings_eq_zero (A : Rˣ) (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (n : ℕ) :
    ((((-1 : Rˣ) ^ (n - 1) * A⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
        (-1) ^ ((n - 1) * Fintype.card D.Component) *
        (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
            (Polynomial.Chebyshev.S R ((n : ℤ) - 1)).support,
          (∏ i, (Polynomial.Chebyshev.S R ((n : ℤ) - 1)).coeff (m i)) * bracketAt A (D.cable m)) =
      ((-1) ^ (n - 1) * (Polynomial.Chebyshev.S R ((n : ℤ) - 1)).eval
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) ^ D.loops := by
  rw [sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero A D h,
    writhe_of_numCrossings_eq_zero D o h, D.card_component_of_numCrossings_eq_zero h,
    Finset.prod_const, Finset.card_univ, D.card_component_of_numCrossings_eq_zero h, zpow_zero,
    Units.val_one, one_mul, mul_pow, pow_mul]

/-- The value of `(-1) ^ (n - 1) * S_{n-1}` at the value of a circle of the Kauffman bracket is
the sum `A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))` of `n` terms. -/
theorem neg_one_pow_mul_eval_chebyshevS_loop (n : ℕ) :
    (-1) ^ (n - 1) * (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).eval
        (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) =
      ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) := by
  have hinv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  rw [hinv, IsUnit.unit_spec, T_pow, T_pow]
  rcases n with _ | k
  · simp
  · have hS : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((k + 1 : ℕ) : ℤ) - 1) =
        (Polynomial.Chebyshev.S ℤ (k : ℤ)).map (Int.castRingHom ℤ[T;T⁻¹]) := by
      rw [Polynomial.Chebyshev.map_S]
      congr 1
      push_cast
      ring
    have hA := aeval_chebyshevS_loop k
    have hAlg : algebraMap ℤ ℤ[T;T⁻¹] = Int.castRingHom ℤ[T;T⁻¹] := RingHom.ext_int _ _
    rw [Polynomial.aeval_def, hAlg] at hA
    have h2 : ((2 : ℕ) : ℤ) * 1 = 2 := by norm_num
    have h2' : ((2 : ℕ) : ℤ) * -1 = -2 := by norm_num
    rw [hS, Polynomial.eval_map, h2, h2', hA, ← mul_assoc, ← pow_add, Nat.add_sub_cancel,
      ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring

/-- The coloured Jones expression in the variable `A` of an oriented diagram without crossings,
with the sum over the cables written out: each loop contributes
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`. -/
theorem coloredJonesSum_unit_T_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (n : ℕ) :
    ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * ((isUnit_T (R := ℤ) 1).unit)⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ ((n - 1) * Fintype.card D.Component) *
        (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
            (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).support,
          (∏ i, (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff (m i)) *
            bracketAt (isUnit_T (R := ℤ) 1).unit (D.cable m)) =
      (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ^ D.loops := by
  rw [coloredJonesSum_of_numCrossings_eq_zero _ D o h, neg_one_pow_mul_eval_chebyshevS_loop]

/-- The coloured Jones expression with the colour `1`, with the sum over the cables written
out, is `1` for every oriented diagram. -/
theorem coloredJonesSum_one (A : Rˣ) (D : PD) (o : D.Orientation) :
    ((((-1 : Rˣ) ^ (1 - 1) * A⁻¹ ^ (1 ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
        (-1) ^ ((1 - 1) * Fintype.card D.Component) *
        (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
            (Polynomial.Chebyshev.S R (((1 : ℕ) : ℤ) - 1)).support,
          (∏ i, (Polynomial.Chebyshev.S R (((1 : ℕ) : ℤ) - 1)).coeff (m i)) *
            bracketAt A (D.cable m)) = 1 := by
  have hS : Polynomial.Chebyshev.S R (((1 : ℕ) : ℤ) - 1) = 1 := by
    rw [Nat.cast_one, sub_self, Polynomial.Chebyshev.S_zero]
  rw [hS, sum_piFinset_prod_coeff_mul_bracketAt_cable_one]
  simp

/-- The sum over the cables that extends the Kauffman state sum to polynomials, when every
component carries the variable: the state sum of the cable with one copy of every component. -/
theorem sum_piFinset_prod_coeff_mul_bracketAt_cable_X (A : Rˣ) (D : PD) :
    ∑ m ∈ Fintype.piFinset fun _ : D.Component => (Polynomial.X : Polynomial R).support,
        (∏ i, (Polynomial.X : Polynomial R).coeff (m i)) * bracketAt A (D.cable m) =
      bracketAt A (D.cable fun _ => 1) := by
  nontriviality R
  have h := sum_piFinset_prod_coeff_mul_monomial (R := R) (fun _ : D.Component => 1)
    fun m => bracketAt A (D.cable m)
  simp only [pow_one] at h
  exact h

/-- The sum over the cables in which every component carries the Chebyshev polynomial `S_1`, in
the form in which the colour `2` meets it: the state sum of the cable with one copy of every
component. -/
theorem sum_piFinset_prod_coeff_mul_bracketAt_cable_chebyshevS_one (A : Rˣ) (D : PD) :
    ∑ m ∈ Fintype.piFinset fun _ : D.Component =>
          (Polynomial.Chebyshev.S R (((2 : ℕ) : ℤ) - 1)).support,
        (∏ i, (Polynomial.Chebyshev.S R (((2 : ℕ) : ℤ) - 1)).coeff (m i)) *
          bracketAt A (D.cable m) =
      bracketAt A (D.cable fun _ => 1) := by
  have hS : Polynomial.Chebyshev.S R (((2 : ℕ) : ℤ) - 1) = Polynomial.X := by
    have : (((2 : ℕ) : ℤ) - 1) = 1 := by norm_num
    rw [this, Polynomial.Chebyshev.S_one]
  rw [hS, sum_piFinset_prod_coeff_mul_bracketAt_cable_X]

/-- The coloured Jones expression with the colour `2`, with the sum over the cables written out:
`(-A ^ (-3)) ^ w * (-1) ^ k` times the Kauffman state sum of the cable with one copy of every
component, for a diagram with writhe `w` and `k` components. -/
theorem coloredJonesSum_two (A : Rˣ) (D : PD) (o : D.Orientation) :
    ((((-1 : Rˣ) ^ (2 - 1) * A⁻¹ ^ (2 ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
        (-1) ^ ((2 - 1) * Fintype.card D.Component) *
        (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
            (Polynomial.Chebyshev.S R (((2 : ℕ) : ℤ) - 1)).support,
          (∏ i, (Polynomial.Chebyshev.S R (((2 : ℕ) : ℤ) - 1)).coeff (m i)) *
            bracketAt A (D.cable m)) =
      (((-A⁻¹ ^ 3) ^ D.writhe o : Rˣ) : R) * (-1) ^ Fintype.card D.Component *
        bracketAt A (D.cable fun _ => 1) := by
  rw [sum_piFinset_prod_coeff_mul_bracketAt_cable_chebyshevS_one]
  norm_num

/-- The coloured Jones expression with the colour `3` of a diagram with one component, with the
sum over the cables written out: `A ^ (-8 * w)` times the Kauffman state sum of the cable with
two copies, minus `1`. -/
theorem coloredJonesSum_three (A : Rˣ) (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) :
    ((((-1 : Rˣ) ^ (3 - 1) * A⁻¹ ^ (3 ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
        (-1) ^ ((3 - 1) * Fintype.card D.Component) *
        (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
            (Polynomial.Chebyshev.S R (((3 : ℕ) : ℤ) - 1)).support,
          (∏ i, (Polynomial.Chebyshev.S R (((3 : ℕ) : ℤ) - 1)).coeff (m i)) *
            bracketAt A (D.cable m)) =
      (((A⁻¹ ^ 8) ^ D.writhe o : Rˣ) : R) * (bracketAt A (D.cable fun _ => 2) - 1) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  have := hU
  have hS : Polynomial.Chebyshev.S R (((3 : ℕ) : ℤ) - 1) = Polynomial.X ^ 2 - 1 := by
    have : (((3 : ℕ) : ℤ) - 1) = 2 := by norm_num
    rw [this, Polynomial.Chebyshev.S_two]
  rw [hS, sum_piFinset_prod_coeff_mul_of_unique, h]
  have hsub : (Polynomial.X ^ 2 - 1 : Polynomial R).support ⊆ Finset.range 3 := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hk3
    have : (Polynomial.X ^ 2 - 1 : Polynomial R).coeff k = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
    exact (Polynomial.mem_support_iff.1 hk) this
  rw [Finset.sum_subset hsub fun k _ hk => by
    rw [Polynomial.notMem_support_iff.1 hk, zero_mul]]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rw [bracketAt_cable_zero]
  norm_num
  ring

end LinkPoly
