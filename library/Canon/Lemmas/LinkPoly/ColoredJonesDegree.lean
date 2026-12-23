/-
Degrees of the reduced coloured Jones polynomials from the extreme coefficients of the
multi-bracket.
-/
import Canon.Diagram.Adequate
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.StateSumBridge
import Canon.Lemmas.Algebra.ChebyshevFamily
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.LinkPoly.ChebyshevCoeff
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.CableBound
import Canon.Lemmas.Diagram.Adequate

/-!
# Degrees of the coloured Jones ratio from the extreme coefficients of the multi-bracket

The reduced coloured Jones polynomial `J(n)` of an oriented diagram is, up to a sign and a power
of `A` given by the writhe, the Kauffman multi-bracket `⟨S_{n-1}, …, S_{n-1}⟩` of the diagram
divided by that of the round circle.  This file turns bounds on the exponents of the multi-bracket
and facts on its two extreme coefficients into the statements on the lowest and the highest power
of `q` in `J(n)`.

## Main results

* `StateSum.exists_extremes_of_ne_zero`: a non-zero Laurent polynomial has a least and a greatest
  exponent.
* `LinkPoly.coloredJones_eq_sign_mul_T_mul_multiBracket`: the coloured Jones polynomial is, up to
  sign, the multi-bracket times `A ^ (-(n² - 1) w)`, with `w` the writhe.
* `LinkPoly.qDegree_coloredJonesRatio_of_ne_zero`: the degrees of `J(n)` for one colour.
* `LinkPoly.qDegree_coloredJonesRatio_of_multiBracket`: the passage from the multi-bracket to the
  degrees of `J(n)`.
* `LinkPoly.coeff_multiBracket_chebyshevS_eq_zero_of_lt`,
  `LinkPoly.coeff_multiBracket_chebyshevS_top`: the exponents of the multi-bracket with `S_N` on
  every component are bounded by those of the brackets of the cables, and its top coefficient is
  that of the cable with `N` copies of every component.
* `LinkPoly.multiBracket_chebyshevS_ne_zero`: the multi-bracket with `S_N` of a knot diagram does
  not vanish.
* `LinkPoly.coeff_multiBracket_chebyshevS_mirror`: the multi-bracket with `S_N` of the mirror
  image.
* `LinkPoly.coeff_multiBracket_chebyshevS_eq_zero_of_top_lt`: the multi-bracket with `S_N` of a
  diagram with `c` crossings and `v_A` circles in its all-`A` state has no exponent above
  `c N ^ 2 + 2 N v_A`.
* `LinkPoly.coeff_multiBracket_chebyshevS_top_ne_zero`,
  `LinkPoly.coeff_multiBracket_chebyshevS_top_eq_zero`: the coefficient at that exponent does not
  vanish for an `A`-adequate diagram, and vanishes for a planar diagram that is not `A`-adequate
  when `N ≥ 2`.
-/

namespace StateSum

open LaurentPolynomial

/-- A non-zero Laurent polynomial has a least and a greatest exponent. -/
theorem exists_extremes_of_ne_zero {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) : ∃ a b : ℤ, Extremes f a b := by
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hf
    ext k
    simp [h0]
  refine ⟨f.coeff.support.min' hs, f.coeff.support.max' hs, ?_, ?_, ?_⟩
  · exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs)
  · exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs)
  · intro k hk
    have hk' : k ∈ f.coeff.support := Finsupp.mem_support_iff.2 hk
    exact ⟨Finset.min'_le _ k hk', Finset.le_max' _ k hk'⟩

end StateSum

namespace LinkPoly

open Diagram LaurentPolynomial

/-- An integer power of an element of a group whose square is one is one or the element
itself. -/
theorem zpow_eq_one_or_self_of_mul_self {G : Type*} [Group G] {x : G} (hx : x * x = 1) (k : ℤ) :
    x ^ k = 1 ∨ x ^ k = x := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_two, hx, one_zpow]
  · right
    rw [zpow_add, zpow_one, zpow_mul, zpow_two, hx, one_zpow, one_mul]

/-- The coloured Jones polynomial of an oriented diagram for a colour `n ≥ 1` is, up to a sign,
the multi-bracket of the diagram with `S_{n-1}` on every component times the power of `A` with
exponent `-(n² - 1) w`, where `w` is the writhe. -/
theorem coloredJones_eq_sign_mul_T_mul_multiBracket (D : PD) (o : D.Orientation) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ e : ℤ[T;T⁻¹], (e = 1 ∨ e = -1) ∧ coloredJones D o n =
      e * (T (-((n : ℤ) ^ 2 - 1) * D.writhe o) *
        multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) := by
  have hxx : ((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) * ((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hx1 : ((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) = 1 ∨ ((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) = -1 :=
    neg_one_pow_eq_or _ _
  have hxw : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 ∨
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -1 := by
    rcases zpow_eq_one_or_self_of_mul_self hxx (D.writhe o) with h | h
    · left
      rw [h, Units.val_one]
    · rcases hx1 with h1 | h1
      · left
        rw [h, h1, Units.val_one]
      · right
        rw [h, h1, Units.val_neg, Units.val_one]
  have hcast : (((n ^ 2 - 1 : ℕ) : ℤ)) = (n : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hn)]
    push_cast
    ring
  have hu : ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = T (-((n : ℤ) ^ 2 - 1) * D.writhe o) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_mul, hcast,
      LaurentPolynomial.val_unit_T_zpow]
  have hm : ((-1 : ℤ[T;T⁻¹]) ^ ((n - 1) * Fintype.card D.Component)) = 1 ∨
      ((-1 : ℤ[T;T⁻¹]) ^ ((n - 1) * Fintype.card D.Component)) = -1 := neg_one_pow_eq_or _ _
  refine ⟨((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      (-1) ^ ((n - 1) * Fintype.card D.Component), ?_, ?_⟩
  · rcases hxw with h | h <;> rcases hm with h' | h' <;> rw [h, h'] <;> simp
  · rw [coloredJones_eq_multiBracket, mul_zpow, Units.val_mul, hu]
    ring

/-- The least and the greatest exponent of the coloured Jones polynomial for a colour `n ≥ 1`
are those of the multi-bracket with `S_{n-1}` on every component, shifted by `-(n² - 1) w`,
where `w` is the writhe. -/
theorem extremes_coloredJones (D : PD) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n) {a b : ℤ}
    (h : StateSum.Extremes
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) a b) :
    StateSum.Extremes (coloredJones D o n) (a + -((n : ℤ) ^ 2 - 1) * D.writhe o)
      (b + -((n : ℤ) ^ 2 - 1) * D.writhe o) := by
  obtain ⟨e, he, hP⟩ := coloredJones_eq_sign_mul_T_mul_multiBracket D o hn
  rw [hP]
  rcases he with rfl | rfl
  · rw [one_mul]
    exact h.T_mul _
  · rw [neg_one_mul]
    exact (h.T_mul _).neg

/-- The degrees of the reduced coloured Jones polynomial for one colour `n ≥ 1`, when the
multi-bracket `M` with `S_{n-1}` on every component is not zero and has its exponents between
`-(c N² + 2 N v_B)` and `c N² + 2 N v_A`, where `N = n - 1` and `c = c₊ + c₋` is the number of
crossings: the reduced polynomial is not zero, twice its lowest power of `q` minus `N` is at
least `-c₋ n² + (c - v_A) n + v_A - c₊`, with equality exactly when the coefficient of `M` at
the upper end is not zero, and twice its highest power of `q` plus `N` is at most
`c₊ n² + (v_B - c) n + c₋ - v_B`, with equality exactly when the coefficient of `M` at the lower
end is not zero. -/
theorem qDegree_coloredJonesRatio_of_ne_zero (D : PD) (o : D.Orientation) (cp cm vA vB : ℕ)
    (hcp : cp = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
    (hcm : cm = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    {n : ℕ} (hn : 1 ≤ n)
    (hsupp : StateSum.SupportedIn
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1))
      (-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB))
      ((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA))
    (hM : (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) ≠ 0) :
    coloredJonesRatio D o n ≠ 0 ∧
    (-(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp ≤
      2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2)) ∧
    ((multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff
        ((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA) ≠ 0 ↔
      2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
        -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp) ∧
    (2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) ≤
      (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
    ((multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff
        (-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB)) ≠ 0 ↔
      2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
        (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) := by
  obtain ⟨a, b, hab⟩ := StateSum.exists_extremes_of_ne_zero hM
  obtain ⟨hlo, hhi⟩ := hab.le_of_supportedIn hsupp
  obtain ⟨h0, hmax, hmin⟩ :=
    qDegree_coloredJonesRatio_of_extremes D o hn (extremes_coloredJones D o hn hab)
  have hc : (D.numCrossings : ℚ) = (cp : ℚ) + cm := by
    rw [hcp, hcm]
    exact_mod_cast (card_sign_add_card_sign D o).symm
  have hw : ((D.writhe o : ℤ) : ℚ) = (cp : ℚ) - cm := by
    rw [hcp, hcm, writhe_eq_sub]
    push_cast
    ring
  have hloQ : -(((cp : ℚ) + cm) * ((n : ℚ) - 1) ^ 2 + 2 * ((n : ℚ) - 1) * vB) ≤ (a : ℚ) := by
    have h : ((-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB) : ℤ) : ℚ)
        ≤ (a : ℚ) := by exact_mod_cast hlo
    push_cast at h
    rw [hc] at h
    exact h
  have hhiQ : (b : ℚ) ≤ ((cp : ℚ) + cm) * ((n : ℚ) - 1) ^ 2 + 2 * ((n : ℚ) - 1) * vA := by
    have h : (b : ℚ) ≤
        (((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA : ℤ) : ℚ) := by
      exact_mod_cast hhi
    push_cast at h
    rw [hc] at h
    exact h
  rw [hmin, hmax, hc]
  push_cast
  rw [hw]
  refine ⟨h0, by linarith, ⟨fun h => ?_, fun h => ?_⟩, by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hb : b = (D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA :=
      le_antisymm hhi (hab.2.2 _ h).2
    have hbQ : (b : ℚ) = ((cp : ℚ) + cm) * ((n : ℚ) - 1) ^ 2 + 2 * ((n : ℚ) - 1) * vA := by
      rw [hb]
      push_cast
      rw [hc]
    rw [hbQ]
    ring
  · have hbQ : (b : ℚ) = ((cp : ℚ) + cm) * ((n : ℚ) - 1) ^ 2 + 2 * ((n : ℚ) - 1) * vA := by
      linarith
    have hb : b = (D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA := by
      have h' : (b : ℚ) =
          (((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA : ℤ) : ℚ) := by
        push_cast
        rw [hc]
        exact hbQ
      exact_mod_cast h'
    rw [← hb]
    exact hab.2.1
  · have ha : a = -((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB) :=
      le_antisymm (hab.2.2 _ h).1 hlo
    have haQ : (a : ℚ) = -(((cp : ℚ) + cm) * ((n : ℚ) - 1) ^ 2 + 2 * ((n : ℚ) - 1) * vB) := by
      rw [ha]
      push_cast
      rw [hc]
    rw [haQ]
    ring
  · have haQ : (a : ℚ) = -(((cp : ℚ) + cm) * ((n : ℚ) - 1) ^ 2 + 2 * ((n : ℚ) - 1) * vB) := by
      linarith
    have ha : a = -((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB) := by
      have h' : (a : ℚ) =
          ((-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB) : ℤ) : ℚ) := by
        push_cast
        rw [hc]
        exact haQ
      exact_mod_cast h'
    rw [← ha]
    exact hab.1

/-- **From the multi-bracket to the degrees of the coloured Jones ratio.**  Let `D` be an oriented
diagram with `c₊` positive and `c₋` negative crossings and let `v_A`, `v_B` be natural numbers.
Suppose that for every `n ≥ 1`, with `N = n - 1`, every exponent of the multi-bracket
`M(n) = ⟨S_N, …, S_N⟩` of `D` lies between `-(c N² + 2 N v_B)` and `c N² + 2 N v_A`; that the
coefficient at the upper end is non-zero when `D` is `A`-adequate, and the coefficient at the
lower end is non-zero when `D` is `B`-adequate; and, for `D` with one component, that `M(n) ≠ 0`,
that the coefficient at the upper end vanishes for `n ≥ 3` when `D` is not `A`-adequate, and the
coefficient at the lower end vanishes for `n ≥ 3` when `D` is not `B`-adequate.  Then the lowest
and highest powers of `q` in the reduced coloured Jones polynomials of `D` satisfy the bounds and
equalities of the degree lemma for adequate diagrams. -/
theorem qDegree_coloredJonesRatio_of_multiBracket (D : Diagram.PD) (o : D.Orientation)
    (cp cm vA vB : ℕ)
    (hcp : cp = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
    (hcm : cm = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (hsupp : ∀ n : ℕ, 1 ≤ n → StateSum.SupportedIn
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1))
      (-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB))
      ((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA))
    (htop : D.IsAAdequate → ∀ n : ℕ, 1 ≤ n →
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff
        ((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA) ≠ 0)
    (hbot : D.IsBAdequate → ∀ n : ℕ, 1 ≤ n →
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff
        (-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB)) ≠ 0)
    (hne : D.numComponentsB = 1 → ∀ n : ℕ, 1 ≤ n →
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) ≠ 0)
    (htop' : D.numComponentsB = 1 → ¬ D.IsAAdequate → ∀ n : ℕ, 3 ≤ n →
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff
        ((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vA) = 0)
    (hbot' : D.numComponentsB = 1 → ¬ D.IsBAdequate → ∀ n : ℕ, 3 ≤ n →
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)).coeff
        (-((D.numCrossings : ℤ) * ((n : ℤ) - 1) ^ 2 + 2 * ((n : ℤ) - 1) * vB)) = 0) :
    (D.IsAAdequate → (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n →
        |minQDegree (coloredJonesRatio D o n) + (cm : ℚ) / 2 * (n : ℚ) ^ 2| ≤ C * n) ∧
    (D.IsBAdequate → (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n →
        |maxQDegree (coloredJonesRatio D o n) - (cp : ℚ) / 2 * (n : ℚ) ^ 2| ≤ C * n) ∧
    (D.numComponentsB = 1 →
      (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp ≤
          2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2)) ∧
      (D.IsAAdequate → ∀ n : ℕ, 1 ≤ n →
        2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
          -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
          -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp →
        D.IsAAdequate) ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) ≤
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
      (D.IsBAdequate → ∀ n : ℕ, 1 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB →
        D.IsBAdequate)) := by
  have key := fun (n : ℕ) (hn : 1 ≤ n)
      (hM : (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) ≠ 0) =>
    qDegree_coloredJonesRatio_of_ne_zero D o cp cm vA vB hcp hcm hn (hsupp n hn) hM
  have ne_of_coeff : ∀ {f : ℤ[T;T⁻¹]} {k : ℤ}, f.coeff k ≠ 0 → f ≠ 0 := by
    rintro f k h rfl
    exact h (by simp)
  have hc0 : (0 : ℚ) ≤ D.numCrossings := Nat.cast_nonneg _
  have hp0 : (0 : ℚ) ≤ cp := Nat.cast_nonneg _
  have hm0 : (0 : ℚ) ≤ cm := Nat.cast_nonneg _
  have hA0 : (0 : ℚ) ≤ vA := Nat.cast_nonneg _
  have hB0 : (0 : ℚ) ≤ vB := Nat.cast_nonneg _
  refine ⟨fun hA => ?_, fun hB => ?_, fun h1 => ?_⟩
  · refine ⟨fun n hn => (key n hn (ne_of_coeff (htop hA n hn))).1,
      (D.numCrossings : ℚ) + vA + cp + 1, fun n hn => ?_⟩
    have h := (key n hn (ne_of_coeff (htop hA n hn))).2.2.1.1 (htop hA n hn)
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hx : minQDegree (coloredJonesRatio D o n) + (cm : ℚ) / 2 * (n : ℚ) ^ 2 =
        (((D.numCrossings : ℚ) - vA + 1) * n + vA - cp - 1) / 2 := by linarith
    have e1 : (vA : ℚ) ≤ vA * n := le_mul_of_one_le_right hA0 hn'
    have e2 : (cp : ℚ) ≤ cp * n := le_mul_of_one_le_right hp0 hn'
    have e3 : (0 : ℚ) ≤ D.numCrossings * n := mul_nonneg hc0 (by linarith)
    rw [hx, abs_le]
    constructor <;> linarith
  · refine ⟨fun n hn => (key n hn (ne_of_coeff (hbot hB n hn))).1,
      (D.numCrossings : ℚ) + vB + cm + 1, fun n hn => ?_⟩
    have h := (key n hn (ne_of_coeff (hbot hB n hn))).2.2.2.2.1 (hbot hB n hn)
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hx : maxQDegree (coloredJonesRatio D o n) - (cp : ℚ) / 2 * (n : ℚ) ^ 2 =
        (((vB : ℚ) - D.numCrossings - 1) * n + cm - vB + 1) / 2 := by linarith
    have e1 : (vB : ℚ) ≤ vB * n := le_mul_of_one_le_right hB0 hn'
    have e2 : (cm : ℚ) ≤ cm * n := le_mul_of_one_le_right hm0 hn'
    have e3 : (0 : ℚ) ≤ D.numCrossings * n := mul_nonneg hc0 (by linarith)
    rw [hx, abs_le]
    constructor <;> linarith
  · refine ⟨fun n hn => (key n hn (hne h1 n hn)).1, fun n hn => (key n hn (hne h1 n hn)).2.1,
      fun hA n hn => (key n hn (hne h1 n hn)).2.2.1.1 (htop hA n hn), fun n hn heq => ?_,
      fun n hn => (key n hn (hne h1 n hn)).2.2.2.1,
      fun hB n hn => (key n hn (hne h1 n hn)).2.2.2.2.1 (hbot hB n hn), fun n hn heq => ?_⟩
    · by_contra hA
      have hn1 : 1 ≤ n := by omega
      exact (key n hn1 (hne h1 n hn1)).2.2.1.2 heq (htop' h1 hA n hn)
    · by_contra hB
      have hn1 : 1 ≤ n := by omega
      exact (key n hn1 (hne h1 n hn1)).2.2.2.2.2 heq (hbot' h1 hB n hn)

end LinkPoly

namespace LinkPoly

open Diagram LaurentPolynomial

/-! ### Extreme exponents of the multi-bracket with Chebyshev polynomials -/

/-- Every exponent of the Kauffman bracket of a diagram with `c` crossings lies between
`-(c + 2 v_B)` and `c + 2 v_A`, where `v_A` and `v_B` are the numbers of circles of the all-`A`
and the all-`B` state. -/
theorem supportedIn_kauffmanBracket (E : PD) :
    StateSum.SupportedIn (kauffmanBracket E)
      (-(E.numCrossings : ℤ) - 2 * (E.numCircles fun _ => true : ℤ))
      ((E.numCrossings : ℤ) + 2 * (E.numCircles fun _ => false : ℤ)) := by
  have h := StateSum.stateSum_supportedIn E.lipschitz_numCircles
  rw [← kauffmanBracket_eq_stateSum, stateOf_empty, stateOf_univ, Fintype.card_fin] at h
  exact h

/-- The coefficients of the Chebyshev polynomial `S_N` over the Laurent polynomials are the
integer coefficients of `S_N`. -/
theorem coeff_chebyshevS_laurent (N j : ℕ) :
    (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff j =
      (((Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff j : ℤ) : ℤ[T;T⁻¹]) := by
  rw [← Polynomial.Chebyshev.map_S (Int.castRingHom ℤ[T;T⁻¹]), Polynomial.coeff_map]
  rfl

/-- The multi-bracket of a diagram with the Chebyshev polynomial `S_N` on every component is the
sum, over the cables with at most `N` copies of every component, of the products of the integer
coefficients of `S_N` times the Kauffman brackets of the cables. -/
theorem multiBracket_chebyshevS_eq_sum (D : PD) (N : ℕ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      ∑ m ∈ Fintype.piFinset fun _ : D.Component => Finset.range (N + 1),
        ((∏ i, (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff (m i) : ℤ) : ℤ[T;T⁻¹]) *
          kauffmanBracket (D.cable m) := by
  unfold multiBracket kauffmanBracket
  rw [← multiBracketAt_of_subset _ D _ fun _ => Finset.range (N + 1)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun i _ => coeff_chebyshevS_laurent N (m i)
  · intro i j hj
    rw [Polynomial.mem_support_iff, coeff_chebyshevS_laurent] at hj
    rw [Finset.mem_range]
    by_contra hlt
    exact hj (by rw [coeff_chebyshevS_eq_zero_of_lt N j (by omega), Int.cast_zero])

/-- The coefficients of the multi-bracket of a diagram with the Chebyshev polynomial `S_N` on
every component, as sums over the cables with at most `N` copies of every component. -/
theorem coeff_multiBracket_chebyshevS_eq_sum (D : PD) (N : ℕ) (k : ℤ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff k =
      ∑ m ∈ Fintype.piFinset fun _ : D.Component => Finset.range (N + 1),
        (∏ i, (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff (m i)) *
          (kauffmanBracket (D.cable m)).coeff k := by
  rw [multiBracket_chebyshevS_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- The term of a cable in a coefficient of the Chebyshev multi-bracket vanishes when the numbers
of copies do not all have the parity of `N`, and when the exponent is larger than the number of
crossings plus twice the number of all-`A` circles of the cable. -/
theorem prod_coeff_chebyshevS_mul_coeff_eq_zero (D : PD) (N : ℕ) (m : D.Component → ℕ)
    (hm : ∀ i, m i ≤ N) (k : ℤ)
    (h : (∀ i, Even (N - m i)) →
      ((D.cable m).numCrossings : ℤ) + 2 * ((D.cable m).numCircles fun _ => false : ℤ) < k) :
    (∏ i, (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff (m i)) *
      (kauffmanBracket (D.cable m)).coeff k = 0 := by
  by_cases hpar : ∀ i, Even (N - m i)
  · rw [(supportedIn_kauffmanBracket (D.cable m)).coeff_eq_zero_of_lt (h hpar), mul_zero]
  · obtain ⟨i, hi⟩ := not_forall.1 hpar
    have hodd : Odd (N + m i) := by
      rcases Nat.even_or_odd (N + m i) with ⟨r, hr⟩ | ho
      · exact absurd ⟨r - m i, by have := hm i; omega⟩ hi
      · exact ho
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (coeff_chebyshevS_eq_zero_of_odd N (m i) hodd),
      zero_mul]

/-- **Upper bound for the exponents of a Chebyshev multi-bracket.**  If `B` bounds the number of
crossings plus twice the number of all-`A` circles of every cable of `D` whose numbers of copies
are at most `N` and of the parity of `N`, then the multi-bracket of `D` with the Chebyshev
polynomial `S_N` on every component has no exponent above `B`. -/
theorem coeff_multiBracket_chebyshevS_eq_zero_of_lt (D : PD) (N : ℕ) (B : ℤ)
    (hB : ∀ m : D.Component → ℕ, (∀ i, m i ≤ N) → (∀ i, Even (N - m i)) →
      ((D.cable m).numCrossings : ℤ) + 2 * ((D.cable m).numCircles fun _ => false : ℤ) ≤ B)
    (k : ℤ) (hk : B < k) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff k = 0 := by
  rw [coeff_multiBracket_chebyshevS_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm' : ∀ i, m i ≤ N := fun i =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
  exact prod_coeff_chebyshevS_mul_coeff_eq_zero D N m hm' k fun hpar =>
    lt_of_le_of_lt (hB m hm' hpar) hk

/-- **The top coefficient of a Chebyshev multi-bracket.**  If the number of crossings plus twice
the number of all-`A` circles is smaller than `B` for every cable of `D` whose numbers of copies
are at most `N` and of the parity of `N`, except the cable with `N` copies of every component,
then the coefficient of `A ^ B` in the multi-bracket with `S_N` on every component is its
coefficient in the Kauffman bracket of the cable with `N` copies of every component. -/
theorem coeff_multiBracket_chebyshevS_top (D : PD) (N : ℕ) (B : ℤ)
    (hB : ∀ m : D.Component → ℕ, (∀ i, m i ≤ N) → (∀ i, Even (N - m i)) →
      m ≠ (fun _ => N) →
      ((D.cable m).numCrossings : ℤ) + 2 * ((D.cable m).numCircles fun _ => false : ℤ) < B) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff B =
      (kauffmanBracket (D.cable fun _ => N)).coeff B := by
  rw [coeff_multiBracket_chebyshevS_eq_sum, Finset.sum_eq_single fun _ => N]
  · rw [Finset.prod_congr rfl fun i _ => coeff_chebyshevS_self N, Finset.prod_const_one, one_mul]
  · intro m hm hne
    have hm' : ∀ i, m i ≤ N := fun i =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i))
    exact prod_coeff_chebyshevS_mul_coeff_eq_zero D N m hm' B fun hpar => hB m hm' hpar hne
  · intro hN
    exact absurd (Fintype.mem_piFinset.2 fun _ => Finset.mem_range.2 (Nat.lt_succ_self N)) hN

/-- The Kauffman state sum of a diagram at `A = -1` over the integers is `(-2)` to the number of
components. -/
theorem bracketAt_neg_one (E : PD) : bracketAt (-1 : ℤˣ) E = (-2) ^ E.numComponentsB := by
  unfold bracketAt
  have hterm : ∀ s : E.State,
      (((-1 : ℤˣ) : ℤ)) ^ (Finset.univ.filter fun c => s c = false).card *
        ((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(((-1 : ℤˣ) : ℤ)) ^ 2 - ((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)) ^ 2) ^ E.numCircles s =
      (-1) ^ E.numCrossings * (-2) ^ E.numCircles s := by
    intro s
    have hcard : (Finset.univ.filter fun c => s c = false).card +
        (Finset.univ.filter fun c => s c = true).card = E.numCrossings := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E.Crossing))
        (p := fun c => s c = false)
      have h2 : (Finset.univ.filter fun c => ¬s c = false) =
          Finset.univ.filter fun c => s c = true :=
        Finset.filter_congr fun c _ => by simp
      rw [Finset.card_univ, Fintype.card_fin, h2] at h
      exact h
    rw [inv_neg_one, Units.val_neg, Units.val_one, ← pow_add, hcard]
    norm_num
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum, E.sum_neg_two_pow_numCircles,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- **The Chebyshev multi-bracket of a knot diagram does not vanish.**  For a diagram with one
component whose cable with `k` copies has `k` components for every `k`, the multi-bracket with
`S_N` takes the value `S_N(-2) = (-1) ^ N * (N + 1)` at `A = -1`. -/
theorem multiBracket_chebyshevS_ne_zero (D : PD) (N : ℕ) (hD : D.numComponentsB = 1)
    (hcomp : ∀ k : ℕ, (D.cable fun _ => k).numComponentsB = k) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) ≠ 0 := by
  intro h0
  have hu : Nonempty (Unique D.Component) := by
    rw [← Fintype.card_eq_one_iff_nonempty_unique, D.card_component, hD]
  obtain ⟨_⟩ := hu
  have h1 := eval₂_multiBracket (-1 : ℤˣ) D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)
  rw [h0, map_zero] at h1
  simp only [Polynomial.Chebyshev.map_S] at h1
  rw [multiBracketAt_of_unique] at h1
  have h2 : ∑ k ∈ (Polynomial.Chebyshev.S ℤ (N : ℤ)).support,
      (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff k * bracketAt (-1 : ℤˣ) (D.cable fun _ => k) =
      (Polynomial.Chebyshev.S ℤ (N : ℤ)).eval (-2) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bracketAt_neg_one, hcomp]
  rw [h2, Polynomial.Chebyshev.S_eval_neg_two] at h1
  rcases mul_eq_zero.1 h1.symm with h | h
  · have hu := Int.isUnit_iff.1 (Int.negOnePow N).isUnit
    rcases hu with hu | hu <;> rw [hu] at h <;> norm_num at h
  · have : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    push_cast at h
    omega

/-- **The Chebyshev multi-bracket of the mirror image.**  The multi-bracket of the mirror image
is the multi-bracket of the diagram with `A` replaced by `A⁻¹`. -/
theorem coeff_multiBracket_chebyshevS_mirror (D : PD) (N : ℕ) (k : ℤ) :
    (multiBracket D.mirror fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff k =
      (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff (-k) := by
  have h : (multiBracket D.mirror fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      invert (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) := by
    have h1 := map_multiBracketAt
      ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) (isUnit_T 1).unit D
      fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)
    simp only [Polynomial.Chebyshev.map_S] at h1
    have h2 := multiBracketAt_mirror (isUnit_T 1).unit D
      fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)
    rw [← map_invert_unit_T] at h2
    exact h2.trans h1.symm
  rw [h, LaurentPolynomial.invert_apply]

end LinkPoly

/-! ### The extreme exponents of the Chebyshev multi-bracket -/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **No exponent above the top.**  The multi-bracket of a diagram with `c` crossings and `v_A`
circles in its all-`A` state, with the Chebyshev polynomial `S_N` on every component, has no
exponent above `c N ^ 2 + 2 N v_A`. -/
theorem coeff_multiBracket_chebyshevS_eq_zero_of_top_lt (D : PD) (N : ℕ) (k : ℤ)
    (hk : (D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
      2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ) < k) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff k = 0 := by
  refine coeff_multiBracket_chebyshevS_eq_zero_of_lt D N _ (fun m hm hpar => ?_) k hk
  have h := D.numCrossings_cable_add_le N m hm hpar
  have h' : (((D.cable m).numCrossings : ℕ) : ℤ) +
      2 * (((D.cable m).numCircles fun _ => false : ℕ) : ℤ) ≤
      (N : ℤ) * N * D.numCrossings + 2 * ((N : ℤ) * (D.numCircles fun _ => false : ℕ)) := by
    exact_mod_cast h
  linarith

/-- **The top coefficient is that of the full cable.**  The coefficient of
`A ^ (c N ^ 2 + 2 N v_A)` in the multi-bracket with `S_N` on every component is the coefficient
of the highest possible exponent in the Kauffman bracket of the cable with `N` copies of every
component. -/
theorem coeff_multiBracket_chebyshevS_top_eq_cable (D : PD) (N : ℕ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff
        ((D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
          2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ)) =
      (kauffmanBracket (D.cable fun _ => N)).coeff
        (((D.cable fun _ => N).numCrossings : ℤ) +
          2 * ((D.cable fun _ => N).numCircles (fun _ => false) : ℤ)) := by
  have e : (((D.cable fun _ => N).numCrossings : ℤ) +
      2 * ((D.cable fun _ => N).numCircles (fun _ => false) : ℤ)) =
      (D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
        2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ) := by
    rw [D.numCrossings_cable_const, D.numCircles_cable_const]
    push_cast
    ring
  rw [e]
  refine coeff_multiBracket_chebyshevS_top D N _ (fun m hm hpar hne => ?_)
  have h := D.numCrossings_cable_add_lt N m hm hpar hne
  have h' : (((D.cable m).numCrossings : ℕ) : ℤ) +
      2 * (((D.cable m).numCircles fun _ => false : ℕ) : ℤ) <
      (N : ℤ) * N * D.numCrossings + 2 * ((N : ℤ) * (D.numCircles fun _ => false : ℕ)) := by
    exact_mod_cast h
  linarith

/-- **The top coefficient for an `A`-adequate diagram.**  If `D` is `A`-adequate, the
multi-bracket with `S_N` on every component has a nonzero coefficient at the exponent
`c N ^ 2 + 2 N v_A`. -/
theorem coeff_multiBracket_chebyshevS_top_ne_zero (D : PD) (hD : D.IsAAdequate) (N : ℕ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff
        ((D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
          2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ)) ≠ 0 := by
  rw [coeff_multiBracket_chebyshevS_top_eq_cable]
  exact PD.coeff_kauffmanBracket_top_ne_zero _
    (D.dartCircle_cable_ne N (D.isAAdequate_iff_dartCircle_ne.mp hD))

/-- **The top coefficient for a planar diagram that is not `A`-adequate.**  If the planar
diagram `D` is not `A`-adequate and `N ≥ 2`, the multi-bracket with `S_N` on every component has
no term of exponent `c N ^ 2 + 2 N v_A`. -/
theorem coeff_multiBracket_chebyshevS_top_eq_zero (D : PD) (hD : D.IsPlanar)
    (hA : ¬ D.IsAAdequate) (N : ℕ) (hN : 2 ≤ N) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff
        ((D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
          2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ)) = 0 := by
  rw [coeff_multiBracket_chebyshevS_top_eq_cable]
  rw [D.isAAdequate_iff_dartCircle_ne] at hA
  obtain ⟨c, hc⟩ := not_forall.mp hA
  rw [not_not] at hc
  exact D.coeff_kauffmanBracket_cable_top_eq_zero hD N hN c hc

/-- The coefficients of negative exponents of a Chebyshev multi-bracket are the coefficients of
the multi-bracket of the mirror image, whose all-`A` state is the all-`B` state of the
diagram. -/
theorem coeff_multiBracket_chebyshevS_neg (D : PD) (N : ℕ) (k : ℤ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff (-k) =
      (multiBracket D.mirror fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff k :=
  (coeff_multiBracket_chebyshevS_mirror D N k).symm

end LinkPoly
