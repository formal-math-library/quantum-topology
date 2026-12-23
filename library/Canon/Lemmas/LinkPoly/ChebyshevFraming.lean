import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.HopfCable
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.WRT.HopfLevelThree
import Canon.Lemmas.WRT.KnotSurgery
import Canon.Lemmas.WRT.OrientationChange

/-!
# Framing factors of Chebyshev colours

A curl of a strand that carries the Chebyshev polynomial `S_n` multiplies the Kauffman bracket by
`(-1) ^ n * A ^ (n ^ 2 + 2 * n)` or by its inverse.  This file collects the facts about these
factors that are used to evaluate link polynomials with a Chebyshev polynomial on every
component: the integer powers of the factor as Laurent polynomials, the brackets of the two
diagrams of the unknot with one crossing and of the Hopf link, and the writhes of the components
of these diagrams.

## Main statements

* `LinkPoly.val_neg_one_pow_mul_unit_T_pow_zpow`: the powers of `(-1) ^ n * A ^ m`;
* `LinkPoly.multiBracket_kinkCode_chebyshevS_eq`: the brackets of the diagrams of the unknot with
  one crossing, for every Chebyshev polynomial;
* `LinkPoly.multiBracket_hopfCode_chebyshevS_X`: the bracket of the Hopf link with a Chebyshev
  polynomial on one component and the variable on the other;
* `Diagram.PD.linking_kinkCode`, `Diagram.PD.linking_hopfCode_self`: the writhes of the
  components of these diagrams, for every orientation.
-/

open Diagram LaurentPolynomial Polynomial

namespace Diagram.PD

/-- The diagram of the unknot with one crossing has one component. -/
theorem card_component_kinkCode (b : Bool) : Fintype.card (Example.kinkCode b).Component = 1 := by
  rw [PD.card_component, LinkPoly.numComponents_kinkCode]

/-- The writhe of the component of the diagram of the unknot with one crossing: `1` if the strand
through the darts `1`, `3` passes over and `-1` otherwise, for every orientation. -/
theorem linking_kinkCode (b : Bool) (o : (Example.kinkCode b).Orientation)
    (k l : (Example.kinkCode b).Component) :
    (Example.kinkCode b).linking o k l = if b then 1 else -1 := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (card_component_kinkCode b)
  rw [Subsingleton.elim l k, linking_self_eq (Example.kinkCodeOrientation b) o,
    linking_eq_writhe_of_subsingleton]
  cases b
  · exact Example.writhe_kinkCode.2
  · exact Example.writhe_kinkCode.1

/-- Each component of the standard diagram of the Hopf link has writhe `0`, for every
orientation of the diagram. -/
theorem linking_hopfCode_self (o : Example.hopfCode.Orientation) (k : Example.hopfCode.Component) :
    Example.hopfCode.linking o k k = 0 := by
  rw [linking_self_eq Example.hopfCodeOrientation o, WRT.linking_hopfCode, if_pos rfl]

end Diagram.PD

namespace LinkPoly

/-- A product of integer powers of one element of a commutative group is the power by the sum of
the exponents. -/
theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (b : G) (f : ι → ℤ) :
    ∏ i ∈ s, b ^ f i = b ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- The integer powers of the unit `(-1) ^ n * A ^ m` of the ring of Laurent polynomials in `A`:
the power with the exponent `z` is `(-1) ^ (n * |z|) * A ^ (m * z)`. -/
theorem val_neg_one_pow_mul_unit_T_pow_zpow (n m : ℕ) (z : ℤ) :
    ((((-1) ^ n * (isUnit_T (R := ℤ) 1).unit ^ m) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ (n * z.natAbs) * T ((m : ℤ) * z) := by
  have h1 : ((-1 : ℤ[T;T⁻¹]ˣ) ^ n) ^ z = (-1) ^ (n * z.natAbs) := by
    obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
    · rw [zpow_natCast, Int.natAbs_natCast, pow_mul]
    · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, ← inv_pow,
        inv_neg_one, pow_mul]
  have h2 : ((isUnit_T (R := ℤ) 1).unit ^ m) ^ z = (isUnit_T (R := ℤ) 1).unit ^ ((m : ℤ) * z) := by
    rw [zpow_mul, zpow_natCast]
  rw [mul_zpow, h1, h2, Units.val_mul, val_unit_T_zpow, one_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- **The diagrams of the unknot with one crossing and the Chebyshev polynomials.**  The bracket
of the diagram with one crossing cabled by `S_n` is the bracket
`(-1) ^ n * (A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n))` of the round circle times the
factor of the curl: `(-1) ^ n * A ^ (n ^ 2 + 2 * n)` if the strand through the darts `1`, `3`
passes over, and `(-1) ^ n * A ^ (-(n ^ 2 + 2 * n))` otherwise. -/
theorem multiBracket_kinkCode_chebyshevS_eq (b : Bool) (n : ℕ) :
    multiBracket (Example.kinkCode b) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (-1) ^ n * T (if b then (n : ℤ) ^ 2 + 2 * n else -((n : ℤ) ^ 2 + 2 * n)) *
        ((-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ))) := by
  obtain ⟨hpos, hneg⟩ := multiBracket_kinkCode_chebyshevS n (multiBracket_kinkCode_mul_kinkCode n)
  rw [← eval_chebyshevS_loopValue]
  cases b
  · exact hneg
  · exact hpos

/-- The quantum integer `[2 * n + 2]` is `[2]` times the quantum integer `[n + 1]` in the square
of the variable: `(A ^ 2 + A ^ (-2)) * (A ^ (4 * n) + A ^ (4 * n - 8) + ⋯ + A ^ (-4 * n))` is
`A ^ (4 * n + 2) + A ^ (4 * n - 2) + ⋯ + A ^ (-(4 * n + 2))`. -/
theorem T_two_add_mul_sum_T (n : ℕ) :
    (T 2 + T (-2) : ℤ[T;T⁻¹]) * ∑ j ∈ Finset.range (n + 1), T (4 * (n : ℤ) - 8 * (j : ℤ)) =
      ∑ j ∈ Finset.range (2 * n + 2), T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) := by
  have hsplit : ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m), (T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) :
      ℤ[T;T⁻¹]) = ∑ j ∈ Finset.range m, (T (2 * (2 * (n : ℤ) + 1) - 4 * ((2 * j : ℕ) : ℤ)) +
        T (2 * (2 * (n : ℤ) + 1) - 4 * ((2 * j + 1 : ℕ) : ℤ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, add_assoc]
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, ← T_add, ← T_add]
  congr 2 <;> push_cast <;> ring

/-- The value of the Chebyshev polynomial `S_n` at `-A ^ 4 - A ^ (-4)`, the factor of a circle
around a strand: `(-1) ^ n * (A ^ (4 * n) + A ^ (4 * n - 8) + ⋯ + A ^ (-4 * n))`. -/
theorem aeval_chebyshevS_encircle (n : ℕ) :
    aeval (-T 4 - T (-4) : ℤ[T;T⁻¹]) (Chebyshev.S ℤ (n : ℤ)) =
      (-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (4 * (n : ℤ) - 8 * (j : ℤ)) := by
  have h := congrArg (RingHom.toIntAlgHom
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 2).unit)) (aeval_chebyshevS_loop n)
  rw [← Polynomial.aeval_algHom_apply] at h
  simp only [RingHom.toIntAlgHom_apply, map_sub, map_neg, map_mul, map_pow, map_one, map_sum,
    eval₂_T, val_unit_T_zpow] at h
  rw [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * -2 = -4 by norm_num] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

open LinkPoly.HomflyExample in
/-- **The Hopf link with a Chebyshev polynomial on one component.**  The bracket of the standard
diagram of the Hopf link with `S_n` on one component and the variable on the other is
`(-1) ^ (n + 1) * (A ^ (4 * n + 2) + A ^ (4 * n - 2) + ⋯ + A ^ (-(4 * n + 2)))`, a sign times the
quantum integer `[2 * (n + 1)]` that belongs to the product of the two colours. -/
theorem multiBracket_hopfCode_chebyshevS_X (n : ℕ) :
    multiBracket Example.hopfCode
        (fun k => if k = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) else X) =
      (-1) ^ (n + 1) *
        ∑ j ∈ Finset.range (2 * n + 2), T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) := by
  have hne : hopf.componentOf (hopfCrossing 0, 1) ≠ hopf.componentOf (hopfCrossing 0, 0) :=
    hopf_component.1.symm
  have hA : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hA' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [← zpow_neg_one, val_unit_T_zpow]
    norm_num
  have key : multiBracketAt (isUnit_T (R := ℤ) 1).unit hopf
      (fun k : hopf.Component => if k = hopf.componentOf (hopfCrossing 0, 0)
        then Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) else X) =
      (-1) ^ (n + 1) *
        ∑ j ∈ Finset.range (2 * n + 2), T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) := by
    rw [multiBracketAt_hopf_of_support_subset_one]
    · rw [if_pos rfl, if_neg hne, eval_X, hA, hA', T_pow, T_pow, T_pow, T_pow,
        ← Chebyshev.aeval_S (R := ℤ), show ((4 : ℕ) : ℤ) * 1 = 4 by norm_num,
        show ((4 : ℕ) : ℤ) * -1 = -4 by norm_num, show ((2 : ℕ) : ℤ) * 1 = 2 by norm_num,
        show ((2 : ℕ) : ℤ) * -1 = -2 by norm_num, aeval_chebyshevS_encircle,
        ← T_two_add_mul_sum_T, pow_succ]
      ring
    · rw [if_neg hne]
      exact support_X.subset
  exact key

end LinkPoly
