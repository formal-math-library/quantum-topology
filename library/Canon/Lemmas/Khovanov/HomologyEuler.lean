/-
The graded Euler characteristic of the Khovanov homology of a planar diagram, from the chains.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.CubeEuler
import Canon.Lemmas.Khovanov.PoincareSeries

/-!
# Dimensions of Khovanov homology over a field

For an oriented diagram code `D` and a field `F` the Khovanov homology groups `H^{i,j}` are
subquotients of the space of functions on the enhanced states.  This file proves, for every code,
that they are finite-dimensional and that only finitely many are nonzero, and for a planar code
that the alternating sum of their graded dimensions is the state sum that defines the Jones
polynomial.

* `KhovanovB.finiteDimensional_homology`, `KhovanovB.finite_setOf_nontrivial_homology`,
  `KhovanovB.finite_support_finrank_bracketHomology`: finiteness.
* `KhovanovB.finsum_negOnePow_finrank_homology`: for a planar code, the alternating sum
  `∑ (-1) ^ i * q ^ j * dim H^{i,j}` as a sum over the states.
* `KhovanovB.finsum_negOnePow_finrank_homology_eq_jones`: for a planar code with a component it
  is `(q + q⁻¹) * V(D)` at `t ^ (1 / 2) = -q`.
* `KhovanovB.finsum_negOnePow_finrank_homology_eq_one`: it is `1` on a code without components.
* `KhovanovB.finsum_negOnePow_finrank_homology_eq_unnormalizedJones`: for a planar code it is the
  unnormalized Jones polynomial.
* `KhovanovB.finsum_negOnePow_finrank_bracketHomology_eq_qBracket`: for a planar code, the
  alternating sum for the bracket, without the shifts, is the Kauffman bracket in `q`.
* `KhovanovB.finrank_homology_eq_zero_of_height`: the groups outside the heights `-n₋, …, n₊` of
  the cube are zero.
* `KhovanovB.finrank_homology_of_forall_ne`: for a planar code, a group whose two neighbours in
  its degree have no generators has the dimension of its chain group.
* `KhovanovB.finrank_homology_eq_card_sub_finrank_map`,
  `KhovanovB.finrank_homology_eq_count_sub_finrank_map`: for a planar code, the dimension of a group
  is the number of enhanced states of its height and degree minus the ranks of the differential
  into and out of its chain group.
* `KhovanovB.one_le_finrank_map_differential`: an incidence number `1` or `-1` makes the rank of
  the differential at least one.
* `KhovanovB.eval₂_neg_one_finsum_finrank_homology`: the two-variable sum
  `∑ t ^ i * q ^ j * dim H^{i,j}` becomes the alternating sum at `t = -1`.

A diagram code without crossings consists of `k` loops.  Its only state has these loops as
circles, its enhanced states are the labellings of the loops, all of height `0`, and its
differential is zero, so its homology is the chain space.

* `KhovanovB.enhancedStateEquivOfCrossingless`: the enhanced states are the labellings of the
  loops.
* `KhovanovB.finrank_homology_of_crossingless`: `H^{i,j}` is zero for `i ≠ 0`, and the dimension
  of `H^{0,j}` is the number of labellings of degree `j`.
* `KhovanovB.finrank_homology_of_crossingless_loop`: one loop, the crossingless diagram of the
  unknot: `H^{0,1}` and `H^{0,-1}` have dimension `1`, all other groups are zero.
* `KhovanovB.finrank_homology_of_numComponents_eq_zero`: the empty diagram: `H^{0,0}` has
  dimension `1`, all other groups are zero.
* `KhovanovB.finsum_homology_of_crossingless_loop`,
  `KhovanovB.finsum_homology_of_numComponents_eq_zero`: sums over all bidegrees of terms depending
  on the dimensions, for these two diagrams.
-/

namespace KhovanovB

open LaurentPolynomial Module EulerPoincare

variable (F : Type*) [Field F] (D : Diagram.PD)

/-- The differential in coordinates: the coefficient of `y` in the differential of a chain `f`
is the sum over the enhanced states `x` of the coefficient of `x` in `f` times the incidence
number from `x` to `y`. -/
theorem differential_apply_eq_sum (f : EnhancedState D → F) (y : EnhancedState D) :
    differential F D f y = ∑ x, f x * ((incidence D x y : ℤ) : F) :=
  rfl

/-- The sum of the degrees of the labels of a labelling: the number of labels `1 = false` minus
the number of labels `x = true`. -/
theorem sum_labelDegree {K : Type*} [Fintype K] (ℓ : K → Bool) :
    ∑ k, (if ℓ k then (-1 : ℤ) else 1) =
      ((Finset.univ.filter fun k => ℓ k = false).card : ℤ) -
        ((Finset.univ.filter fun k => ℓ k = true).card : ℤ) := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have : (Finset.univ.filter fun k => ¬ ℓ k = true) = Finset.univ.filter fun k => ℓ k = false := by
    ext k
    simp
  rw [this]
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  ring

/-- The height of an enhanced state, in the terms of the abstract cube. -/
theorem height_equivSigma (x : EnhancedState D) :
    CubeDegree.height (EnhancedState.equivSigma D x) = x.height :=
  rfl

/-- The degree of an enhanced state, in the terms of the abstract cube. -/
theorem qDegree_equivSigma (x : EnhancedState D) :
    CubeDegree.qDegree (EnhancedState.equivSigma D x) = x.qDegree := by
  unfold CubeDegree.qDegree CubeDegree.labelSum EnhancedState.qDegree
  rw [sum_labelDegree]
  rfl

/-- The chains of height `i` and degree `j`, in the terms of the abstract cube. -/
theorem mem_bracketPiece_iff (i j : ℤ) (f : EnhancedState D → F) :
    f ∈ bracketPiece F D i j ↔
      ∀ x, f x ≠ 0 → CubeDegree.height (EnhancedState.equivSigma D x) = i ∧
        CubeDegree.qDegree (EnhancedState.equivSigma D x) = j := by
  simp only [height_equivSigma, qDegree_equivSigma]
  rfl

variable {D}

/-- Every Khovanov homology group of a diagram code over a field is finite-dimensional. -/
theorem finiteDimensional_homology (o : D.Orientation) (i j : ℤ) :
    FiniteDimensional F (homology F D o i j) :=
  finite_subquotient (differential F D) _ _

/-- The rank of the homology of the bracket depends only on the values of the two indices. -/
theorem finrank_bracketHomology_congr {i i' j j' : ℤ} (hi : i = i') (hj : j = j') :
    finrank F (bracketHomology F D i j) = finrank F (bracketHomology F D i' j') := by
  subst hi hj
  rfl

/-- Whether the homology of the bracket is nonzero depends only on the values of the two
indices. -/
theorem nontrivial_bracketHomology_congr {i i' j j' : ℤ} (hi : i = i') (hj : j = j')
    (h : Nontrivial (bracketHomology F D i j)) : Nontrivial (bracketHomology F D i' j') := by
  subst hi hj
  exact h

/-- Only finitely many Khovanov homology groups of a diagram code over a field are nonzero. -/
theorem finite_setOf_nontrivial_homology (o : D.Orientation) :
    {p : ℤ × ℤ | Nontrivial (homology F D o p.1 p.2)}.Finite := by
  have h := PlanarCube.finite_setOf_nontrivial (EnhancedState.equivSigma D) (differential F D)
    (bracketPiece F D) (mem_bracketPiece_iff F D)
    ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
    (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
  refine h.subset ?_
  intro p hp
  have hp' : Nontrivial (homology F D o p.1 p.2) := hp
  exact nontrivial_bracketHomology_congr F rfl (by ring) hp'

/-- Only finitely many Khovanov homology groups of a diagram code over a field have a nonzero
dimension. -/
theorem finite_support_finrank_homology (o : D.Orientation) :
    (Function.support fun p : ℤ × ℤ => finrank F (homology F D o p.1 p.2)).Finite := by
  refine (finite_setOf_nontrivial_homology F o).subset fun p hp => ?_
  have : FiniteDimensional F (homology F D o p.1 p.2) := finiteDimensional_homology F o p.1 p.2
  exact Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hp)

/-- Only finitely many homology groups of the bracket of a diagram code over a field have a
nonzero dimension. -/
theorem finite_support_finrank_bracketHomology (D : Diagram.PD) :
    (Function.support fun q : ℤ × ℤ => finrank F (bracketHomology F D q.1 q.2)).Finite := by
  refine (PlanarCube.finite_setOf_nontrivial (EnhancedState.equivSigma D) (differential F D)
    (bracketPiece F D) (mem_bracketPiece_iff F D) 0 0).subset fun q hq => ?_
  have hfd : FiniteDimensional F (bracketHomology F D q.1 q.2) :=
    finite_subquotient (differential F D) _ _
  have hnt : Nontrivial (bracketHomology F D q.1 q.2) :=
    Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hq)
  exact nontrivial_bracketHomology_congr F (add_zero _).symm (add_zero _).symm hnt

/-- The rank of a Khovanov homology group, in terms of the bracket. -/
theorem finrank_homology (o : D.Orientation) (i j : ℤ) :
    finrank F (homology F D o i j) =
      finrank F (bracketHomology F D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
        (j + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))) :=
  finrank_bracketHomology_congr F rfl (by ring)

/-- **The graded Euler characteristic of Khovanov homology as a state sum.**  For a planar
oriented code, the alternating sum of the graded dimensions of the Khovanov homology groups over
a field is the sum over the states `s` of `(-1) ^ (r - n₋) * q ^ (r + n₊ - 2 * n₋) * (q + q⁻¹) ^ k`,
where `s` has `r` crossings smoothed by `1` and `k` circles. -/
theorem finsum_negOnePow_finrank_homology (hD : D.IsPlanar) (o : D.Orientation) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank F (homology F D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) =
      ∑ s : D.State,
        (((((Finset.univ.filter fun c => s c = true).card : ℤ) -
            ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤˣ) : ℤ) •
          (T (((Finset.univ.filter fun c => s c = true).card : ℤ) -
              (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
                2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) *
            (T 1 + T (-1)) ^ D.numCircles s) := by
  have hinc : ∀ x y : EnhancedState D, incidence D x y =
      PlanarCube.incidence D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) :=
    incidence_eq_planarCube hD
  simp only [finrank_homology]
  exact PlanarCube.finsum_negOnePow_finrank_eq_sum hD (EnhancedState.equivSigma D)
    (differential F D)
    (fun f y => by
      rw [differential_apply_eq_sum]
      simp only [hinc])
    (bracketPiece F D) (mem_bracketPiece_iff F D) _ _

/-- **The graded Euler characteristic of Khovanov homology is the unnormalised Jones
polynomial.**  For a planar oriented code with at least one component, the alternating sum of the
graded dimensions of the Khovanov homology groups over a field is `q + q⁻¹` times the Jones
polynomial with `-q` substituted for `t ^ (1 / 2)`. -/
theorem finsum_negOnePow_finrank_homology_eq_jones (hD : D.IsPlanar) (o : D.Orientation)
    (hc : 0 < D.numComponentsB) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank F (homology F D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) =
      (T 1 + T (-1)) * eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  rw [finsum_negOnePow_finrank_homology F hD o, PlanarCube.sum_states_eq_jones D o hc]

/-- On a code without components the alternating sum of the graded dimensions of the Khovanov
homology groups over a field is `1`. -/
theorem finsum_negOnePow_finrank_homology_eq_one (hD : D.IsPlanar) (o : D.Orientation)
    (hc : D.numComponentsB = 0) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank F (homology F D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) = 1 := by
  rw [finsum_negOnePow_finrank_homology F hD o, PlanarCube.sum_states_eq_one D o hc]

/-- **The graded Euler characteristic of Khovanov homology is the unnormalized Jones
polynomial.**  For a planar oriented code, with or without components, the alternating sum of the
graded dimensions of the Khovanov homology groups over a field is the unnormalized Jones
polynomial of the code. -/
theorem finsum_negOnePow_finrank_homology_eq_unnormalizedJones (hD : D.IsPlanar)
    (o : D.Orientation) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank F (homology F D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) = LinkPoly.unnormalizedJones D o := by
  rw [finsum_negOnePow_finrank_homology F hD o, PlanarCube.sum_states_eq_unnormalizedJones D o]

/-- **The graded Euler characteristic of the bracket.**  For a planar code, the alternating sum
of the graded dimensions of the homology groups of the bracket over a field is the Kauffman
bracket of the code in the variable `q`. -/
theorem finsum_negOnePow_finrank_bracketHomology_eq_qBracket (hD : D.IsPlanar) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank F (bracketHomology F D p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) = LinkPoly.qBracket D := by
  have hinc : ∀ x y : EnhancedState D, incidence D x y =
      PlanarCube.incidence D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) :=
    incidence_eq_planarCube hD
  rw [← PlanarCube.sum_states_eq_qBracket D,
    ← PlanarCube.finsum_negOnePow_finrank_eq_sum hD (EnhancedState.equivSigma D)
      (differential F D)
      (fun f y => by
        rw [differential_apply_eq_sum]
        simp only [hinc])
      (bracketPiece F D) (mem_bracketPiece_iff F D) 0 0]
  refine finsum_congr fun p => ?_
  rw [finrank_bracketHomology_congr F (add_zero p.1).symm (add_zero p.2).symm]
  rfl

/-- A Khovanov homology group is zero when no enhanced state has its height and degree, the
shifts by the numbers of positive and negative crossings taken into account. -/
theorem finrank_homology_eq_zero_of_forall_ne (o : D.Orientation) (i j : ℤ)
    (h : ∀ x : EnhancedState D,
      ¬(x.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∧
        x.qDegree = j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) :
    finrank F (homology F D o i j) = 0 := by
  have hsub : Subsingleton (homology F D o i j) :=
    subsingleton_subquotient_of_generators (differential F D)
      (fun x : EnhancedState D => (x.height, x.qDegree)) _ _ _ _
      (fun f => forall₂_congr fun x _ => Prod.mk_inj.symm)
      (fun x hx => h x (Prod.mk_inj.1 hx))
  exact finrank_zero_of_subsingleton

/-- **Homology in an extreme bidegree.**  For a planar oriented code, if no enhanced state has
the degree of `H^{i,j}` together with the height one below or one above, the shifts by the numbers
of positive and negative crossings taken into account, then the dimension of `H^{i,j}` is the
number of enhanced states of its height and degree. -/
theorem finrank_homology_of_forall_ne (hD : D.IsPlanar) (o : D.Orientation) (i j : ℤ)
    (hlow : ∀ x : EnhancedState D,
      ¬(x.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) - 1 ∧
        x.qDegree = j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    (hhigh : ∀ x : EnhancedState D,
      ¬(x.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) + 1 ∧
        x.qDegree = j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) :
    finrank F (homology F D o i j) =
      Nat.card {x : EnhancedState D //
        x.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∧
          x.qDegree = j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)} := by
  refine finrank_subquotient_of_map_eq_zero (differential F D) _ _ _ (fun f => Iff.rfl)
    (fun f hf => ?_) (fun f hf => ?_)
  · have h1 := differential_mem_bracketPiece F hD hf
    funext y
    by_contra hy
    exact hhigh y (h1 y hy)
  · have h0 : f = 0 := by
      funext x
      by_contra hx
      exact hlow x (hf x hx)
    rw [h0, map_zero]

/-- The Khovanov homology of an oriented diagram with `n₊` positive and `n₋` negative crossings
is zero outside the heights from `-n₋` to `n₊`. -/
theorem finrank_homology_eq_zero_of_height (o : D.Orientation) (i j : ℤ)
    (h : i < -((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∨
      ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) < i) :
    finrank F (homology F D o i j) = 0 := by
  refine finrank_homology_eq_zero_of_forall_ne F o i j fun x hx => ?_
  have h0 : (0 : ℤ) ≤ x.height := Nat.cast_nonneg _
  have h1 : x.height ≤ (D.numCrossings : ℤ) := by
    unfold EnhancedState.height
    refine Nat.cast_le.2 ((Finset.card_le_univ _).trans_eq ?_)
    exact Fintype.card_fin _
  have h2 := LinkPoly.card_sign_add_card_sign D o
  rcases h with h | h
  · omega
  · omega

/-- **The dimension of a Khovanov homology group by ranks.**  For a planar oriented code, the
dimension of `H^{i,j}` is the number of enhanced states of its height and degree, the shifts by
the numbers of positive and negative crossings taken into account, minus the rank of the
differential on the chains of that bidegree and minus its rank on the chains one height below. -/
theorem finrank_homology_eq_card_sub_finrank_map (hD : D.IsPlanar) (o : D.Orientation) (i j : ℤ) :
    (finrank F (homology F D o i j) : ℤ) =
      Nat.card {x : EnhancedState D //
        x.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∧
          x.qDegree = j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)} -
        finrank F ((bracketPiece F D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
          (j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))).map
              (differential F D)) -
        finrank F ((bracketPiece F D
          (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) - 1)
          (j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))).map
              (differential F D)) := by
  have hfd := finiteDimensional_submodule_fun (bracketPiece F D
    (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
    (j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
  have h := finrank_subquotient (differential F D)
    (bracketPiece F D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
      (j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    (bracketPiece F D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) - 1)
      (j - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    (fun f _ => LinearMap.congr_fun (differential_comp_differential F hD) f)
    (fun f hf => by
      have h1 := differential_mem_bracketPiece F hD hf
      rwa [sub_add_cancel] at h1)
  rw [finrank_of_mem_iff_supported _ _ (fun f => Iff.rfl)] at h
  exact h

/-- The number of enhanced states of a given height and degree is the multiplicity of this pair
in the list of the heights and degrees of all enhanced states. -/
theorem card_height_qDegree (D : Diagram.PD) (i j : ℤ) :
    Nat.card {x : EnhancedState D // x.height = i ∧ x.qDegree = j} =
      Multiset.count (i, j)
        (Finset.univ.val.map fun x : EnhancedState D => (x.height, x.qDegree)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  refine congrArg _ (Multiset.filter_congr fun x _ => ?_)
  rw [Prod.mk_inj]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The dimension of a Khovanov homology group by ranks, for a planar oriented code with `p`
positive and `m` negative crossings whose enhanced states have the heights and degrees listed in
`M`: the dimension of `H^{i,j}` is the multiplicity of `(a, b) = (i + m, j - p + 2 * m)` in `M`,
minus the rank of the differential on the chains of height `a` and degree `b` and minus its rank
on the chains of height `a' = a - 1` and degree `b`. -/
theorem finrank_homology_eq_count_sub_finrank_map (hD : D.IsPlanar) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) (M : Multiset (ℤ × ℤ))
    (hM : (Finset.univ.val.map fun x : EnhancedState D => (x.height, x.qDegree)) = M)
    (i j a a' b : ℤ) (ha : a = i + m) (ha' : a' = a - 1) (hb : b = j - p + 2 * m) :
    (finrank F (homology F D o i j) : ℤ) =
      Multiset.count (a, b) M -
        finrank F ((bracketPiece F D a b).map (differential F D)) -
        finrank F ((bracketPiece F D a' b).map (differential F D)) := by
  subst hp hm hM ha ha' hb
  rw [finrank_homology_eq_card_sub_finrank_map F hD o i j, card_height_qDegree]

/-- The differential has rank at least one on the chains of a height and degree that contain an
enhanced state with an incidence number `1` or `-1`. -/
theorem one_le_finrank_map_differential (i j : ℤ)
    (h : ∃ x y : EnhancedState D, (x.height = i ∧ x.qDegree = j) ∧
      (incidence D x y = 1 ∨ incidence D x y = -1)) :
    1 ≤ finrank F ((bracketPiece F D i j).map (differential F D)) := by
  classical
  obtain ⟨x, y, hx, hxy⟩ := h
  have hxy' : ((incidence D x y : ℤ) : F) ≠ 0 := by
    rcases hxy with h1 | h1 <;> rw [h1] <;> simp
  have hfd := finiteDimensional_submodule_fun ((bracketPiece F D i j).map (differential F D))
  have hmem : Pi.single x (1 : F) ∈ bracketPiece F D i j := by
    intro z hz
    by_cases hzx : z = x
    · rw [hzx]
      exact hx
    · rw [Pi.single_eq_of_ne hzx] at hz
      exact absurd rfl hz
  have hne : differential F D (Pi.single x (1 : F)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 y
    rw [differential_apply, Finset.sum_eq_single x (fun z _ hzx => by
      rw [Pi.single_eq_of_ne hzx, zero_mul]) (fun hx' => absurd (Finset.mem_univ x) hx'),
      Pi.single_eq_same, one_mul] at h1
    exact hxy' h1
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.mem_map_of_mem hmem⟩, fun h0 => hne (congrArg Subtype.val h0)⟩)

/-- At `t = -1` the two-variable sum `∑ t ^ i * q ^ j * dim H^{i,j}` of the dimensions of the
Khovanov homology groups becomes their alternating sum `∑ (-1) ^ i * q ^ j * dim H^{i,j}`. -/
theorem eval₂_neg_one_finsum_finrank_homology (o : D.Orientation) :
    eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1)
        (∑ᶠ p : ℤ × ℤ, finrank F (homology F D o p.1 p.2) •
          (C (T p.2 : ℤ[T;T⁻¹]) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])) =
      ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank F (homology F D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) := by
  exact PoincareSeries.eval₂_neg_one_finsum (fun p => finrank F (homology F D o p.1 p.2))
    (finite_support_finrank_homology F o)

/-! ### Diagrams without crossings -/


/-- A diagram without crossings has no crossing. -/
theorem isEmpty_crossing (h : D.numCrossings = 0) : IsEmpty D.Crossing := by
  unfold Diagram.PD.Crossing
  rw [h]
  infer_instance

/-- The differential of a diagram without crossings is zero. -/
theorem differential_eq_zero_of_numCrossings_eq_zero (h : D.numCrossings = 0)
    (f : EnhancedState D → F) : differential F D f = 0 := by
  have hempty := isEmpty_crossing h
  funext y
  rw [differential_apply_eq_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have : incidence D x y = 0 := by
    unfold incidence cubeIncidence
    exact Finset.sum_eq_zero fun c _ => (hempty.false c).elim
  rw [this, Int.cast_zero, mul_zero]

/-- The Khovanov homology of a diagram without crossings: the dimension of `H^{i,j}` is the
number of enhanced states of height `i` and degree `j`. -/
theorem finrank_homology_of_numCrossings_eq_zero (h : D.numCrossings = 0) (o : D.Orientation)
    (i j : ℤ) :
    finrank F (homology F D o i j) =
      Nat.card {x : EnhancedState D // x.height = i ∧ x.qDegree = j} := by
  have hempty := isEmpty_crossing h
  have hfil : ∀ (p : D.Crossing → Prop) [DecidablePred p], (Finset.univ.filter p).card = 0 := by
    intro p _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => (hempty.false c).elim
  rw [finrank_homology, finrank_bracketHomology_congr F (D := D) (i' := i) (j' := j)
    (by simp only [hfil, Nat.cast_zero, add_zero])
    (by simp only [hfil, Nat.cast_zero, add_zero, neg_zero, mul_zero])]
  exact finrank_subquotient_of_map_eq_zero (differential F D) _ _ _ (fun f => Iff.rfl)
    (fun f _ => differential_eq_zero_of_numCrossings_eq_zero F h f)
    (fun f _ => differential_eq_zero_of_numCrossings_eq_zero F h f)

/-- The circles of the state of a diagram without crossings are its loops. -/
theorem loopCircle_bijective (h : D.numCrossings = 0) (s : D.State) :
    Function.Bijective (D.loopCircle s) := by
  have hempty := isEmpty_crossing h
  refine ⟨D.loopCircle_injective s, fun C => ?_⟩
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, -⟩ | ⟨l, rfl⟩
  · exact (hempty.false d.1).elim
  · exact ⟨l, rfl⟩

/-- The enhanced states of a diagram without crossings are the labellings of its loops. -/
noncomputable def enhancedStateEquivOfCrossingless (h : D.numCrossings = 0) :
    EnhancedState D ≃ (Fin D.loops → Bool) :=
  have hempty := isEmpty_crossing h
  have hstate : Unique D.State := Pi.uniqueOfIsEmpty _
  { toFun := fun x l => x.label (D.loopCircle x.state l)
    invFun := fun ℓ =>
      ⟨default, fun C => ℓ ((Equiv.ofBijective _ (loopCircle_bijective h default)).symm C)⟩
    left_inv := by
      rintro ⟨s, lab⟩
      obtain rfl : s = default := Subsingleton.elim _ _
      have hlab : (fun C => lab (D.loopCircle default
          ((Equiv.ofBijective _ (loopCircle_bijective h default)).symm C))) = lab := by
        funext C
        exact congrArg lab
          ((Equiv.ofBijective _ (loopCircle_bijective h default)).apply_symm_apply C)
      exact congrArg (EnhancedState.mk default) hlab
    right_inv := by
      intro ℓ
      funext l
      exact congrArg ℓ
        ((Equiv.ofBijective _ (loopCircle_bijective h default)).symm_apply_apply l) }

/-- Every enhanced state of a diagram without crossings has height `0`. -/
theorem height_of_numCrossings_eq_zero (h : D.numCrossings = 0) (x : EnhancedState D) :
    x.height = 0 := by
  have hempty := isEmpty_crossing h
  unfold EnhancedState.height
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun c => (hempty.false c).elim

/-- The degree of an enhanced state of a diagram without crossings: the number of loops labelled
`1` minus the number of loops labelled `x`, as a sum over the loops. -/
theorem qDegree_of_numCrossings_eq_zero (h : D.numCrossings = 0) (x : EnhancedState D) :
    x.qDegree =
      ∑ l, (if enhancedStateEquivOfCrossingless h x l then (-1 : ℤ) else 1) := by
  rw [← qDegree_equivSigma, CubeDegree.qDegree, height_equivSigma,
    height_of_numCrossings_eq_zero h, add_zero]
  exact (Fintype.sum_equiv (Equiv.ofBijective _ (loopCircle_bijective h x.state)) _ _
    fun l => rfl).symm

/-- **The Khovanov homology of a diagram without crossings.**  `H^{i,j}` is zero for `i ≠ 0`, and
the dimension of `H^{0,j}` is the number of labellings of the loops by `1` and `x` in which the
loops labelled `1` are `j` more than the loops labelled `x`. -/
theorem finrank_homology_of_crossingless (h : D.numCrossings = 0) (o : D.Orientation) (i j : ℤ) :
    finrank F (homology F D o i j) =
      if i = 0 then
        Nat.card {ℓ : Fin D.loops → Bool // ∑ l, (if ℓ l then (-1 : ℤ) else 1) = j}
      else 0 := by
  rw [finrank_homology_of_numCrossings_eq_zero F h o i j]
  split_ifs with hi
  · subst hi
    refine Nat.card_congr ((enhancedStateEquivOfCrossingless h).subtypeEquiv fun x => ?_)
    rw [height_of_numCrossings_eq_zero h, qDegree_of_numCrossings_eq_zero h]
    simp
  · have : IsEmpty {x : EnhancedState D // x.height = i ∧ x.qDegree = j} :=
      ⟨fun x => hi (by rw [← x.2.1, height_of_numCrossings_eq_zero h])⟩
    exact Nat.card_of_isEmpty

/-- The labellings of one loop by degree: one of degree `1`, one of degree `-1`. -/
theorem card_labellings_one (k : ℕ) (hk : k = 1) (j : ℤ) :
    Nat.card {ℓ : Fin k → Bool // ∑ l, (if ℓ l then (-1 : ℤ) else 1) = j} =
      if j = 1 ∨ j = -1 then 1 else 0 := by
  subst hk
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Fin.sum_univ_one]
  by_cases h1 : j = 1
  · subst h1
    decide
  · by_cases h2 : j = -1
    · subst h2
      decide
    · rw [if_neg (by tauto), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ℓ _
      cases ℓ 0
      · simpa using Ne.symm h1
      · simpa using Ne.symm h2

/-- The only labelling of no loop has degree `0`. -/
theorem card_labellings_zero (k : ℕ) (hk : k = 0) (j : ℤ) :
    Nat.card {ℓ : Fin k → Bool // ∑ l, (if ℓ l then (-1 : ℤ) else 1) = j} =
      if j = 0 then 1 else 0 := by
  subst hk
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  by_cases h0 : j = 0
  · subst h0
    decide
  · rw [if_neg h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ℓ _
    exact Ne.symm h0

/-- **The Khovanov homology of the crossingless diagram of the unknot.**  For a diagram without
crossings and with one loop, `H^{0,1}` and `H^{0,-1}` have dimension `1` and all other groups
are zero. -/
theorem finrank_homology_of_crossingless_loop (h0 : D.numCrossings = 0) (h1 : D.loops = 1)
    (o : D.Orientation) (i j : ℤ) :
    finrank F (homology F D o i j) = if i = 0 ∧ (j = 1 ∨ j = -1) then 1 else 0 := by
  rw [finrank_homology_of_crossingless F h0 o i j, card_labellings_one D.loops h1 j]
  by_cases hi : i = 0 <;> simp [hi]

/-- **The Khovanov homology of the empty diagram.**  For a diagram without components, `H^{0,0}`
has dimension `1` and all other groups are zero. -/
theorem finrank_homology_of_numComponents_eq_zero (hc : D.numComponentsB = 0)
    (o : D.Orientation) (i j : ℤ) :
    finrank F (homology F D o i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨h0, hl⟩ := (D.numComponents_eq_zero_iff).1 hc
  rw [finrank_homology_of_crossingless F h0 o i j, card_labellings_zero D.loops hl j]
  by_cases hi : i = 0 <;> simp [hi]

/-- A sum over all bidegrees of terms that vanish with the dimension of the homology group, on
the crossingless diagram of the unknot: only the terms of `H^{0,1}` and `H^{0,-1}`, both of
dimension `1`, remain. -/
theorem finsum_homology_of_crossingless_loop {M : Type*} [AddCommMonoid M]
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) (o : D.Orientation) (g : ℤ × ℤ → ℕ → M)
    (hg : ∀ p, g p 0 = 0) :
    ∑ᶠ p : ℤ × ℤ, g p (finrank F (homology F D o p.1 p.2)) = g (0, 1) 1 + g (0, -1) 1 := by
  rw [finsum_eq_sum_of_support_subset (s := {(0, 1), (0, -1)})]
  · rw [Finset.sum_pair (by decide)]
    simp [finrank_homology_of_crossingless_loop F h0 h1 o]
  · intro p hp
    rw [Function.mem_support, finrank_homology_of_crossingless_loop F h0 h1 o] at hp
    by_cases hc : p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1)
    · obtain ⟨hp1, hp2⟩ := hc
      rcases hp2 with hp2 | hp2
      · simp [Prod.ext_iff, hp1, hp2]
      · simp [Prod.ext_iff, hp1, hp2]
    · rw [if_neg hc] at hp
      exact absurd (hg p) hp

/-- A sum over all bidegrees of terms that vanish with the dimension of the homology group, on
a diagram without components: only the term of `H^{0,0}`, of dimension `1`, remains. -/
theorem finsum_homology_of_numComponents_eq_zero {M : Type*} [AddCommMonoid M]
    (hc : D.numComponentsB = 0) (o : D.Orientation) (g : ℤ × ℤ → ℕ → M) (hg : ∀ p, g p 0 = 0) :
    ∑ᶠ p : ℤ × ℤ, g p (finrank F (homology F D o p.1 p.2)) = g (0, 0) 1 := by
  rw [finsum_eq_single _ (0, 0)]
  · simp [finrank_homology_of_numComponents_eq_zero F hc o]
  · intro p hp
    rw [finrank_homology_of_numComponents_eq_zero F hc o, if_neg, hg]
    exact fun h => hp (Prod.ext h.1 h.2)

end KhovanovB
