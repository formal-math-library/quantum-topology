/-
The reduced coloured Jones polynomial of a knot diagram is a Laurent polynomial in `q`.
-/
import Canon.Lemmas.Diagram.CablePlanar
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.LinkPoly.ColoredJonesDegree
import Canon.Lemmas.LinkPoly.JonesParity
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The exponents of the brackets of the cables of a planar knot diagram modulo four

On a planar diagram the number of circles of a state plus its number of `B`-smoothings has the
same parity for all states.  Hence all exponents of the variable `A` in the Kauffman bracket of a
planar diagram lie in one class modulo four, the class of `n + 2 * v_A` for `n` crossings and
`v_A` circles of the all-`A` state.  The blackboard cables of a planar diagram are planar, so the
same holds for the Kauffman multi-bracket of a planar knot diagram with a Chebyshev polynomial,
and, after the normalisation by the writhe, for the coloured Jones polynomials.

* `LinkPoly.kauffmanBracket_mem_gradeBy`: the class modulo four of the exponents of the bracket
  of a planar diagram.
* `LinkPoly.multiBracket_chebyshevS_mem_gradeBy`: the same for the multi-bracket of a planar knot
  diagram with the Chebyshev polynomial `S_N`.
* `LinkPoly.mem_gradeBy_four_of_mul_mem`: the classes modulo four pass to quotients.
* `LinkPoly.exists_coloredJonesRatio_eq_toRatFunc_of_dvd`: if the value of the round circle
  divides the multi-bracket of a planar knot diagram with `S_{n-1}`, the reduced coloured Jones
  polynomial of colour `n` is a Laurent polynomial in `A` with integer coefficients and all
  exponents divisible by four, that is, a Laurent polynomial in `q = A ^ (-4)`.
* `LinkPoly.exists_coloredJonesRatio_eq_toRatFunc_of_eq_mul_eval`: the same when the
  multi-bracket is given as a multiple of the value of `S_{n-1}` at the value of a circle.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The power `T ^ j` of the variable lies in the part of the ring of Laurent polynomials spanned
by the powers with exponent congruent to `j` modulo four. -/
theorem T_mem_gradeBy_four (j : ℤ) :
    (T j : ℤ[T;T⁻¹]) ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (j : ZMod 4) :=
  AddMonoidAlgebra.single_mem_gradeBy (R := ℤ) (Int.castAddHom (ZMod 4)) j (1 : ℤ)

/-- A Laurent polynomial whose exponents lie in the class of a natural number `a` modulo four
has its exponents in the class of every natural number congruent to `a` modulo four. -/
theorem mem_gradeBy_four_congr {P : ℤ[T;T⁻¹]} {a b : ℕ}
    (hP : P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (a : ZMod 4))
    (hab : a % 4 = b % 4) :
    P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (b : ZMod 4) := by
  rwa [← (ZMod.natCast_eq_natCast_iff' a b 4).mpr hab]

/-- If a product `c * u` of Laurent polynomials and its nonzero factor `u` only contain powers of
the variable with exponents in one class modulo four each, then so does `c`, for the difference
of the two classes. -/
theorem mem_gradeBy_four_of_mul_mem {c u : ℤ[T;T⁻¹]} {e f : ZMod 4}
    (hu : u ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) f) (hu0 : u ≠ 0)
    (hcu : c * u ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) e) :
    c ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (e - f) := by
  classical
  rw [← DirectSum.sum_support_decompose
    (AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4))) c]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i = e - f
  · rw [hi]
    exact SetLike.coe_mem _
  · have h1 := DirectSum.coe_decompose_mul_add_of_right_mem
      (AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4))) (a := c) (i := i) hu
    have h2 : ((DirectSum.decompose (AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)))
        (c * u) (i + f) : AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (i + f)) :
        ℤ[T;T⁻¹]) = 0 :=
      DirectSum.decompose_of_mem_ne _ hcu fun h => hi (by rw [h]; ring)
    rw [h1] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [h3]
      exact Submodule.zero_mem _
    · exact absurd h3 hu0

/-- **The exponents of the Kauffman bracket of a planar diagram lie in one class modulo four.**
For a planar code with `n` crossings and `v_A` circles in its all-`A` state, the Kauffman bracket
only contains powers `A ^ j` with `j` congruent to `n + 2 * v_A` modulo four. -/
theorem kauffmanBracket_mem_gradeBy {E : PD} (h : E.IsPlanar) :
    kauffmanBracket E ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4))
      ((E.numCrossings + 2 * E.numCircles (fun _ => false) : ℕ) : ZMod 4) := by
  have hpow : ∀ {P : ℤ[T;T⁻¹]} {a : ℕ} (e : ℕ),
      P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (a : ZMod 4) →
      P ^ e ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) ((e * a : ℕ) : ZMod 4) := by
    intro P a e hP
    have := SetLike.pow_mem_graded e hP
    rwa [nsmul_eq_mul, ← Nat.cast_mul] at this
  have hmul : ∀ {P Q : ℤ[T;T⁻¹]} {a b : ℕ},
      P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (a : ZMod 4) →
      Q ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) (b : ZMod 4) →
      P * Q ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) ((a + b : ℕ) : ZMod 4) := by
    intro P Q a b hP hQ
    have := SetLike.mul_mem_graded hP hQ
    rwa [← Nat.cast_add] at this
  have hT1 : (T 1 : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) ((1 : ℕ) : ZMod 4) := by
    have := T_mem_gradeBy_four 1
    rwa [Int.cast_one, ← Nat.cast_one] at this
  have hT3 : (T (-1) : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) ((3 : ℕ) : ZMod 4) := by
    have := T_mem_gradeBy_four (-1)
    have e : (((-1 : ℤ) : ℤ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
    rwa [e] at this
  have hdelta : (-(T 1 : ℤ[T;T⁻¹]) ^ 2 - T (-1) ^ 2) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) ((2 : ℕ) : ZMod 4) :=
    sub_mem (neg_mem (mem_gradeBy_four_congr (hpow 2 hT1) (by norm_num)))
      (mem_gradeBy_four_congr (hpow 2 hT3) (by norm_num))
  have hu : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [unit_T_inv]
    exact IsUnit.unit_spec _
  unfold kauffmanBracket bracketAt
  rw [hu, hu']
  refine Submodule.sum_mem _ fun s _ => ?_
  have hpar := h.numCircles_add_card_mod_two s (fun _ => false)
  have hab : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = E.numCrossings := by
    have h1 : (Finset.univ.filter fun c => s c = false) =
        Finset.univ.filter fun c => ¬ s c = true := by
      ext c
      simp
    rw [h1, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have h0 : (Finset.univ.filter fun c : E.Crossing => (fun _ => false) c = true).card = 0 := by
    simp
  rw [h0] at hpar
  refine mem_gradeBy_four_congr (hmul (hmul (hpow _ hT1) (hpow _ hT3)) (hpow _ hdelta)) ?_
  omega

/-- **The exponents of the Chebyshev multi-bracket of a planar knot diagram lie in one class
modulo four.**  For a planar code `D` with one component, `c` crossings and `v_A` circles in its
all-`A` state, the multi-bracket with the Chebyshev polynomial `S_N` only contains powers `A ^ j`
with `j` congruent to `N ^ 2 * c + 2 * N * v_A` modulo four. -/
theorem multiBracket_chebyshevS_mem_gradeBy {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (N : ℕ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4))
        ((N * N * D.numCrossings + 2 * (N * D.numCircles fun _ => false) : ℕ) : ZMod 4) := by
  rw [multiBracket_chebyshevS_eq_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hm' : ∀ i, m i ≤ N := fun i =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
  rw [← zsmul_eq_mul]
  by_cases hpar : ∀ i, Even (N - m i)
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 (D.card_component.trans h1)
    have hmc : m = fun _ => m i₀ := funext fun i => by rw [hi₀ i]
    obtain ⟨r, hr⟩ := hpar i₀
    have hle := hm' i₀
    rw [hmc]
    refine Submodule.smul_mem _ _ (mem_gradeBy_four_congr
      (kauffmanBracket_mem_gradeBy (hD.cable_const (m i₀))) ?_)
    rw [D.numCrossings_cable_const, D.numCircles_cable_const]
    have hN : N = m i₀ + 2 * r := by omega
    have e : N * N * D.numCrossings + 2 * (N * D.numCircles fun _ => false) =
        m i₀ * m i₀ * D.numCrossings + 2 * (m i₀ * D.numCircles fun _ => false) +
          4 * ((m i₀ * r + r * r) * D.numCrossings + r * D.numCircles fun _ => false) := by
      rw [hN]
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · obtain ⟨i, hi⟩ := not_forall.1 hpar
    have hodd : Odd (N + m i) := by
      rcases Nat.even_or_odd (N + m i) with ⟨r, hr⟩ | ho
      · exact absurd ⟨r - m i, by have := hm' i; omega⟩ hi
      · exact ho
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (coeff_chebyshevS_eq_zero_of_odd N (m i) hodd),
      zero_smul]
    exact Submodule.zero_mem _

/-- The sum `A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))` only contains
powers `A ^ j` with `j` congruent to `2 * (n - 1)` modulo four. -/
theorem sum_range_T_mem_gradeBy (n : ℕ) :
    (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) ((2 * ((n : ℤ) - 1) : ℤ) : ZMod 4) := by
  refine Submodule.sum_mem _ fun k _ => ?_
  have h := T_mem_gradeBy_four (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))
  have e : ((2 * ((n : ℤ) - 1) - 4 * (k : ℤ) : ℤ) : ZMod 4) =
      ((2 * ((n : ℤ) - 1) : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨k, by ring⟩
  rwa [e] at h

/-- The exponents of a Laurent polynomial lie in the class of zero modulo four exactly when every
power of the variable that occurs in it has an exponent divisible by four. -/
theorem mem_gradeBy_four_zero_iff (P : ℤ[T;T⁻¹]) :
    P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) 0 ↔
      ∀ k : ℤ, P.coeff k ≠ 0 → (4 : ℤ) ∣ k := by
  constructor
  · intro hP k hk
    have h1 : (Int.castAddHom (ZMod 4)) k = 0 :=
      hP k (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hk))
    have h2 : ((k : ℤ) : ZMod 4) = 0 := h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    exact_mod_cast h2
  · intro h k hk
    have h1 := h k (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hk))
    have h2 : ((k : ℤ) : ZMod 4) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h1
    exact h2

/-- **The quotient of the Chebyshev multi-bracket of a planar knot diagram by the value of the
round circle.**  Let `D` be a planar code with one component, `c₀` crossings and `v_A` circles in
its all-`A` state, and let `n ≥ 1`.  If the multi-bracket of `D` with `S_{n-1}` is the product of
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))` and a Laurent polynomial `c`,
then `c` only contains powers `A ^ j` with `j` congruent to
`(n - 1) ^ 2 * c₀ + 2 * (n - 1) * v_A - 2 * (n - 1)` modulo four. -/
theorem mem_gradeBy_of_multiBracket_chebyshevS_eq {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) {n : ℕ} (hn : 1 ≤ n) (c : ℤ[T;T⁻¹])
    (hc : (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) =
      (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) * c) :
    c ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4))
      ((((n - 1) * (n - 1) * D.numCrossings +
          2 * ((n - 1) * D.numCircles fun _ => false) : ℕ) : ZMod 4) -
          ((2 * ((n : ℤ) - 1) : ℤ) : ZMod 4)) := by
  have hQ0 : toRatFunc (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ≠ 0 :=
    (qDegree_toRatFunc_sum_range_T n hn).1
  have hQne : (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) : ℤ[T;T⁻¹]) ≠ 0 :=
    fun h => hQ0 (by rw [h, map_zero])
  have hM := multiBracket_chebyshevS_mem_gradeBy hD h1 (n - 1)
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub hn]
    simp
  rw [hcast, hc] at hM
  have hM' : c * (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4))
        (((n - 1) * (n - 1) * D.numCrossings +
          2 * ((n - 1) * D.numCircles fun _ => false) : ℕ) : ZMod 4) := by
    rw [mul_comm c]
    exact hM
  exact mem_gradeBy_four_of_mul_mem (sum_range_T_mem_gradeBy n) hQne hM'

/-- **The exponent of the normalisation of the coloured Jones polynomial of a knot diagram.**
For a planar oriented code with one component, writhe `w`, `c₀` crossings and `v_A` circles in
its all-`A` state, the number
`-(n ^ 2 - 1) * w + (n - 1) ^ 2 * c₀ + 2 * (n - 1) * v_A - 2 * (n - 1)` is divisible by four:
the number of circles of the all-`A` state of a knot diagram and its number of positive
crossings have different parities. -/
theorem four_dvd_coloredJones_exponent {D : PD} (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) (n : ℕ) :
    (4 : ℤ) ∣ -((n : ℤ) ^ 2 - 1) * D.writhe o +
      ((((n : ℤ) - 1) * ((n : ℤ) - 1) * D.numCrossings +
        2 * (((n : ℤ) - 1) * (D.numCircles fun _ => false : ℕ))) - 2 * ((n : ℤ) - 1)) := by
  have hpar := hD.numCircles_parity o (fun _ => false)
  have h0 : (Finset.univ.filter fun c : D.Crossing => (fun _ => false) c = true).card = 0 := by
    simp
  rw [h0, h1] at hpar
  obtain ⟨r, hr⟩ : ∃ r : ℤ, ((D.numCircles fun _ => false : ℕ) : ℤ) +
      ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) = 2 * r + 1 :=
    ⟨((D.numCircles (fun _ => false) +
      (Finset.univ.filter fun c => D.sign o c = 1).card) / 2 : ℕ), by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, ((n : ℤ) - 1) * ((n : ℤ) - 1 + 1) = 2 * t := by
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self ((n : ℤ) - 1)
    exact ⟨t, by rw [ht]; ring⟩
  have hcc : (D.numCrossings : ℤ) = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      (Finset.univ.filter fun c => D.sign o c = -1).card := by
    exact_mod_cast (card_sign_add_card_sign D o).symm
  refine ⟨t * (Finset.univ.filter fun c => D.sign o c = -1).card +
    ((n : ℤ) - 1) * (r - (Finset.univ.filter fun c => D.sign o c = 1).card), ?_⟩
  rw [writhe_eq_sub, hcc]
  linear_combination (2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) * ht +
    (2 * ((n : ℤ) - 1)) * hr

/-- The class modulo four of the exponents of the coloured Jones polynomial of a planar knot
diagram, divided by the value of the round circle, is the class of zero. -/
theorem coloredJones_exponent_class {D : PD} (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ZMod 4) + (((-((n : ℤ) ^ 2 - 1) * D.writhe o : ℤ) : ZMod 4) +
        ((((n - 1) * (n - 1) * D.numCrossings +
          2 * ((n - 1) * D.numCircles fun _ => false) : ℕ) : ZMod 4) -
          ((2 * ((n : ℤ) - 1) : ℤ) : ZMod 4))) = 0 := by
  refine Eq.trans ?_
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (four_dvd_coloredJones_exponent hD h1 o n))
  push_cast [Nat.cast_sub hn]
  ring

/-- **The reduced coloured Jones polynomial of a knot is a Laurent polynomial in `q`.**  Let `D`
be a planar oriented code with one component and `n ≥ 1` a colour such that the sum
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`, the value of the round
circle, divides the Kauffman multi-bracket of `D` with the Chebyshev polynomial `S_{n-1}` in the
ring of Laurent polynomials in `A` with integer coefficients.  Then the reduced coloured Jones
polynomial of `D` is a Laurent polynomial in `A` with integer coefficients in which every
exponent is divisible by four, that is, a Laurent polynomial in `q = A ^ (-4)`. -/
theorem exists_coloredJonesRatio_eq_toRatFunc_of_dvd {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n)
    (hdiv : (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) : ℤ[T;T⁻¹]) ∣
      multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) :
    ∃ g : ℤ[T;T⁻¹], coloredJonesRatio D o n = toRatFunc g ∧
      ∀ k : ℤ, g.coeff k ≠ 0 → 4 ∣ k := by
  obtain ⟨e, he, hJ⟩ := coloredJones_eq_sign_mul_T_mul_multiBracket D o hn
  obtain ⟨c, hc⟩ := hdiv
  have hQ0 : toRatFunc (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ≠ 0 :=
    (qDegree_toRatFunc_sum_range_T n hn).1
  have hcm := mem_gradeBy_of_multiBracket_chebyshevS_eq hD h1 hn c hc
  have he0 : e ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) 0 := by
    have h1 : (1 : ℤ[T;T⁻¹]) ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) 0 :=
      SetLike.one_mem_graded _
    rcases he with rfl | rfl
    · exact h1
    · exact neg_mem h1
  have hP : e * (T (-((n : ℤ) ^ 2 - 1) * D.writhe o) * c) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 4)) 0 := by
    have h2 := SetLike.mul_mem_graded he0
      (SetLike.mul_mem_graded (T_mem_gradeBy_four (-((n : ℤ) ^ 2 - 1) * D.writhe o)) hcm)
    rwa [coloredJones_exponent_class hD h1 o hn] at h2
  refine ⟨e * (T (-((n : ℤ) ^ 2 - 1) * D.writhe o) * c), ?_,
    (mem_gradeBy_four_zero_iff _).1 hP⟩
  have hprod : coloredJones D o n = e * (T (-((n : ℤ) ^ 2 - 1) * D.writhe o) * c) *
      ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) := by
    rw [hJ, hc]
    ring
  rw [coloredJonesRatio_eq_div, hprod, map_mul, mul_div_cancel_right₀ _ hQ0]

/-- If a Laurent polynomial `M` is a multiple of the value of the Chebyshev polynomial `S_{n-1}`
at the value `-A ^ 2 - A ^ (-2)` of a circle of the Kauffman bracket, it is divisible by the sum
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`. -/
theorem sum_range_T_dvd_of_eq_mul_eval {M c : ℤ[T;T⁻¹]} (n : ℕ)
    (h : M = c * (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).eval StateSum.loopValue) :
    (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) : ℤ[T;T⁻¹]) ∣ M := by
  have h1 := neg_one_pow_mul_eval_chebyshevS_loop n
  have hX : (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) = StateSum.loopValue := by
    rw [unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow]
    rfl
  rw [hX] at h1
  refine ⟨(-1) ^ (n - 1) * c, ?_⟩
  rw [h, ← h1]
  have h2 : ((-1 : ℤ[T;T⁻¹]) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc c * (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).eval StateSum.loopValue
      = ((-1 : ℤ[T;T⁻¹]) ^ (n - 1) * (-1) ^ (n - 1)) *
          (c * (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).eval StateSum.loopValue) := by
        rw [h2, one_mul]
    _ = _ := by ring

/-- **The reduced coloured Jones polynomial of a knot is a Laurent polynomial in `q`**, from a
factorisation of the multi-bracket.  Let `D` be a planar oriented code with one component and
`n ≥ 1` a colour such that the Kauffman multi-bracket of `D` with the Chebyshev polynomial
`S_{n-1}` is a multiple, in the ring of Laurent polynomials in `A` with integer coefficients, of
the value of `S_{n-1}` at the value `-A ^ 2 - A ^ (-2)` of a circle.  Then the reduced coloured
Jones polynomial of `D` is a Laurent polynomial in `A` with integer coefficients in which every
exponent is divisible by four, that is, a Laurent polynomial in `q = A ^ (-4)`. -/
theorem exists_coloredJonesRatio_eq_toRatFunc_of_eq_mul_eval {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n) (c : ℤ[T;T⁻¹])
    (hc : (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) =
      c * (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).eval StateSum.loopValue) :
    ∃ g : ℤ[T;T⁻¹], coloredJonesRatio D o n = toRatFunc g ∧
      ∀ k : ℤ, g.coeff k ≠ 0 → 4 ∣ k :=
  exists_coloredJonesRatio_eq_toRatFunc_of_dvd hD h1 o hn (sum_range_T_dvd_of_eq_mul_eval n hc)

end LinkPoly
