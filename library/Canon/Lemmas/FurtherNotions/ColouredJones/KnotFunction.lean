/-
The coloured Jones function of a knot in terms of the normalised coloured Jones polynomials.
-/
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.OfLink

/-!
# The coloured Jones function and the coloured Jones polynomials of a knot

The coloured Jones function of a knot sends `n` to the coloured Jones polynomial with the value
`(t ^ (2 n) - t ^ (-2 n)) / (t ^ 2 - t ^ (-2))` on the unknot.  So its values are these numbers times
the polynomials with the value `1` on the unknot.

## Main result

* `FurtherNotions.ColouredJones.isJonesFunction_iff_forall_mul_eq`
-/

open LaurentPolynomial ColoredJones
open scoped Manifold

namespace FurtherNotions.ColouredJones

variable {R : Type*} [CommRing R]
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The coloured Jones function** of a knot is, up to the constant factor `t² - t⁻²`, the function
`n ↦ (q ^ (n / 2) - q ^ (-n / 2)) J_n(K; q)` with `q = t ^ 4`, where `J_n(K; q)` is the coloured
Jones polynomial with the value `1` on the unknot. -/
theorem isJonesFunction_iff_forall_mul_eq [IsDomain R] {J : ℤ → R[T;T⁻¹]} :
    IsJonesFunction K J ↔ ∀ n : ℤ, (T 2 - T (-2)) * J n = (T (2 * n) - T (-(2 * n))) *
      eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (ofLink K n.natAbs) := by
  have hT (k : ℤ) : eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (T k) = T k := by
    have h : (isUnit_T (R := R) 1).unit =
        (AddMonoidAlgebra.of R ℤ).toHomUnits (Multiplicative.ofAdd 1) := Units.ext rfl
    rw [eval₂_T, h, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  have h1 : (isUnit_T (-1)).unit = ((isUnit_T (R := R) 1).unit)⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext (T_add (-1) 1).symm)
  have key {J : ℤ → R[T;T⁻¹]} (h : IsJonesFunction K J) (n : ℤ) :
      (T 2 - T (-2)) * J n = (T (2 * n) - T (-(2 * n))) *
        eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (ofLink K n.natAbs) := by
    obtain ⟨K₀, m, w, hK, hw, rfl⟩ := h
    have hm : m ≠ 0 := by
      obtain ⟨f, -⟩ := hw
      exact (f 0).pos.ne'
    have h2 (N : ℕ) : (T 2 - T (-2)) *
        eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (unnormalized N m w) =
          (T (2 * N) - T (-(2 * N))) *
            eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (ofLink K N) := by
      rw [ofLink_eq_invert_normalized (Braid.ClosedBraid.isClosure_of_isClosedBraid hw) hK.symm, h1,
        ← eval₂_invert, unnormalized_of_ne_zero N hm, map_mul, map_mul, invert_qInt, ← mul_assoc]
      congr 1
      rw [← hT 2, ← hT (-2), ← map_sub, ← map_mul, ← brace_eq_qInt, brace, map_sub, hT, hT]
    rw [wordFunction, mul_smul_comm, h2]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [Int.sign_eq_neg_one_of_neg hn, Int.ofNat_natAbs_of_nonpos hn.le, mul_neg, neg_neg,
        neg_smul, one_smul, ← neg_mul, neg_sub]
    · simp
    · rw [Int.sign_eq_one_of_pos hn, Int.natAbs_of_nonneg hn.le, one_smul]
  refine ⟨key, fun h => ?_⟩
  obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have hJ := isJonesFunction_wordFunction (R := R) hK hw
  have h0 : (T 2 - T (-2) : R[T;T⁻¹]) ≠ 0 := fun h => by
    have h3 := congrArg degree (sub_eq_zero.1 h)
    rw [degree_T, degree_T] at h3
    exact absurd (WithBot.coe_inj.1 h3) (by decide)
  rwa [funext fun n => mul_left_cancel₀ h0 ((h n).trans (key hJ n).symm)]

end FurtherNotions.ColouredJones
