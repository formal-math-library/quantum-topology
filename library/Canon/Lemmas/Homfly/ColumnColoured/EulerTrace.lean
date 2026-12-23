/-
The framed HOMFLY trace of a braid at the Euler characteristic of triply graded homology.
-/
import Canon.Homfly.TwoVariableField
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.Homfly.SymmetricColoured.WritheScaling
import Canon.Lemmas.Soergel.EulerHomfly
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The Euler characteristic of a braid as a framed HOMFLY trace

Let `ι` carry Laurent series in `q` with coefficients Laurent polynomials in `a` injectively into a
field, `A` and `Q` being the images of `a` and `q`.  Then the Euler characteristic of the triply
graded homology of a braid `β` of exponent sum `e`, times `A ^ e`, is the framed HOMFLY trace of
`β` at `x = 1`, `v = A⁻¹`, `s = Q`.  The field `ℚ(a, q)` maps to the field by `a ↦ A`, `q ↦ Q`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.ColumnColoured.skeinTrace_ofBraid_eq_braidEuler`: the trace of a braid.
* `Homfly.ColumnColoured.exists_ringHom_aqField`: the map of `ℚ(a, q)`.
-/

noncomputable section

namespace Homfly.ColumnColoured

open Braid LaurentPolynomial Soergel Homfly.SymColour

variable {F : Type*} [Field F] {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} {A Q : Fˣ}

/-- The inverse of the image of `q`. -/
theorem map_single_neg_one (hQ : (Q : F) = ι (HahnSeries.single 1 1)) :
    ι (HahnSeries.single (-1) 1) = (Q : F)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [hQ, ← map_mul, HahnSeries.single_mul_single]
  simp

/-- The inverse of the image of `a`. -/
theorem map_C_T_neg_one (hA : (A : F) = ι (HahnSeries.C (T 1))) :
    ι (HahnSeries.C (T (-1))) = (A : F)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [hA, ← map_mul, ← map_mul, ← T_add]
  simp

/-- `Q - Q⁻¹` is not zero. -/
theorem sub_inv_ne_zero_of_injective (hι : Function.Injective ι)
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) : (Q : F) - (Q : F)⁻¹ ≠ 0 := by
  rw [← map_single_neg_one hQ, hQ, ← map_sub, Ne, map_eq_zero_iff ι hι]
  intro h
  have h1 := congrArg (fun f : LaurentSeries (LaurentPolynomial ℤ) => f.coeff 1) h
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne (by norm_num), sub_zero, HahnSeries.coeff_zero] at h1
  exact one_ne_zero h1

/-- `A - A⁻¹` is not zero. -/
theorem sub_inv_a_ne_zero_of_injective (hι : Function.Injective ι)
    (hA : (A : F) = ι (HahnSeries.C (T 1))) : (A : F) - (A : F)⁻¹ ≠ 0 := by
  rw [← map_C_T_neg_one hA, hA, ← map_sub, ← map_sub, Ne, map_eq_zero_iff ι hι]
  apply HahnSeries.C_ne_zero
  intro h
  have h2 : (T 2 : LaurentPolynomial ℤ) = T 0 := by
    have h3 : (T (1 : ℤ) : LaurentPolynomial ℤ) * T 1 = T (-1) * T 1 := by
      rw [sub_eq_zero.mp h]
    rw [← T_add, ← T_add] at h3
    simpa using h3
  have h4 := congrArg LaurentPolynomial.degree h2
  rw [degree_T, degree_T] at h4
  exact absurd (WithBot.coe_injective h4) (by norm_num)

/-- **The trace of a braid is its Euler characteristic.** -/
theorem skeinTrace_ofBraid_eq_braidEuler (hι : Function.Injective ι)
    (hA : (A : F) = ι (HahnSeries.C (T 1))) (hQ : (Q : F) = ι (HahnSeries.single 1 1))
    {n : ℕ} (hn : 1 ≤ n) (β : BraidGroup n) :
    skeinTrace 1 A⁻¹ Q n (SkeinAlgebra.ofBraid _ _ β) =
      (A : F) ^ braidExp β * ι (braidEuler ⟨n, β⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let _ : Invertible (1 : F) := invertibleOne
  set v : F := ((A⁻¹ : Fˣ) : F) with hvdef
  set z : F := (Q : F) - (Q : F)⁻¹ with hzdef
  have hz : z ≠ 0 := sub_inv_ne_zero_of_injective hι hQ
  have hd := sub_inv_a_ne_zero_of_injective hι hA
  have hA0 : (A : F) ≠ 0 := A.ne_zero
  have hv : v ≠ 0 := Units.ne_zero _
  have hvA : v = (A : F)⁻¹ := Units.val_inv_eq_inv_val A
  have hv1 : 1 - v ^ 2 ≠ 0 := by
    intro h
    apply hd
    rw [hvA, inv_pow] at h
    field_simp at h ⊢
    linear_combination h
  have hτ : z / (1 - v ^ 2) * (1 - v ^ 2) = z := div_mul_cancel₀ z hv1
  have htr : HeckeAlgebraB.IsOcneanuTrace z 1 (z / (1 - v ^ 2))
      (HeckeAlgebraB.Induced.family (z / (1 - v ^ 2))) :=
    HeckeAlgebraB.IsOcneanuTrace.mk (HeckeAlgebraB.Induced.family_one _)
      (HeckeAlgebraB.Induced.family_incl _) (HeckeAlgebraB.Induced.family_comm _)
      (HeckeAlgebraB.Induced.family_mid _)
  set c : F := z / ((A : F) - (A : F)⁻¹) with hc
  have key := HeckeAlgebraB.eq_ocneanuTrace_of_skein_of_markovEquiv
    (P := fun x => c * ι (braidEuler x)) hv hz hτ
    (fun x y h => by rw [braidEuler_eq_of_markovEquiv h])
    (fun k x y i => by
      have h := congrArg ι (braidEuler_skein k x y i)
      rw [map_sub, map_mul, map_mul, map_mul, map_sub, map_single_neg_one hQ, map_C_T_neg_one hA,
        ← hA, ← hQ, ← hzdef] at h
      rw [hvA, inv_inv]
      linear_combination c * h)
    (by
      have h := congrArg ι braidEuler_one
      rw [map_mul, map_sub, map_single_neg_one hQ, ← hQ, ← hzdef, map_sub, map_sub,
        map_C_T_neg_one hA, ← hA] at h
      rw [hc, div_mul_eq_mul_div, h, div_self hd])
    htr m β
  rw [skeinTrace_ofBraid 1 A⁻¹ Q htr, Units.val_one, one_zpow, mul_one]
  refine mul_left_cancel₀ (show c ≠ 0 from div_ne_zero hz hd) ?_
  rw [mul_left_comm c ((A : F) ^ braidExp β), key]
  have hδ : circleValue A⁻¹ Q = (v * (z / (1 - v ^ 2)))⁻¹ := by
    rw [circleValue, ← hvdef, ← hzdef]
    field_simp
  have hcd : c * circleValue A⁻¹ Q = 1 := by
    rw [circleValue, ← hvdef, hvA, inv_inv, ← hzdef, hc, div_mul_div_cancel₀' hz, div_self hd]
  have hpow : (A : F) ^ braidExp β *
      v ^ (Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β) - (m : ℤ)) = (v ^ m)⁻¹ := by
    rw [zpow_sub₀ hv, zpow_natCast, hvA, inv_zpow, braidExp]
    field_simp
  rw [pow_succ', ← mul_assoc, ← mul_assoc, hcd, one_mul, ← mul_assoc, ← mul_assoc, hpow, hδ,
    mul_inv, mul_pow, inv_pow, inv_pow]

/-- The images of `a` and `q` have no algebraic relation over `ℤ`. -/
theorem injective_eval₂_laurent : Function.Injective
    (MvPolynomial.eval₂Hom (Int.castRingHom (LaurentSeries (LaurentPolynomial ℤ)))
      ![HahnSeries.C (T 1), HahnSeries.single 1 1]) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom (LaurentSeries (LaurentPolynomial ℤ)))
    ![HahnSeries.C (T 1 : LaurentPolynomial ℤ), HahnSeries.single 1 1] with hφ
  have hmon : ∀ (d : Fin 2 →₀ ℕ) (c : ℤ), φ (MvPolynomial.monomial d c) =
      HahnSeries.single (d 1 : ℤ) (LaurentPolynomial.C c * T (d 0)) := by
    intro d c
    rw [hφ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    show Int.castRingHom _ c * (HahnSeries.C (T 1) ^ d 0 * HahnSeries.single 1 1 ^ d 1) = _
    rw [← map_pow, T_pow, mul_one, HahnSeries.single_pow, one_pow, eq_intCast,
      ← map_intCast (HahnSeries.C (Γ := ℤ) (R := LaurentPolynomial ℤ)), ← mul_assoc, ← map_mul,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one, nsmul_eq_mul, mul_one]
    simp
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  have h : (φ p).coeff (d 1 : ℤ) = ∑ e ∈ p.support,
      if (e 1 : ℤ) = d 1 then LaurentPolynomial.C (p.coeff e) * T (e 0) else 0 := by
    conv_lhs => rw [p.as_sum, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hmon, HahnSeries.coeff_single]
    by_cases h : (e 1 : ℤ) = d 1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [hp, HahnSeries.coeff_zero] at h
  have h2 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (d 0 : ℤ)) h
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h2
  by_contra hd
  rw [MvPolynomial.coeff_zero] at hd
  rw [Finset.sum_eq_single d] at h2
  · rw [if_pos rfl, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at h2
    exact hd h2.symm
  · intro e _ hne
    by_cases he : (e 1 : ℤ) = d 1
    · rw [if_pos he, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg]
      intro e0
      have h0 : e 0 = d 0 := by omega
      have h1 : e 1 = d 1 := by omega
      exact hne (Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    · rw [if_neg he]
      rfl
  · intro hmem
    exact absurd (MvPolynomial.mem_support_iff.2 hd) hmem

/-- **The field `ℚ(a, q)` maps to the field of the series** by `a ↦ A`, `q ↦ Q`. -/
theorem exists_ringHom_aqField [CharZero F] (hι : Function.Injective ι)
    (hA : (A : F) = ι (HahnSeries.C (T 1))) (hQ : (Q : F) = ι (HahnSeries.single 1 1)) :
    ∃ Ψ : AQField →+* F, Ψ AQField.a = A ∧ Ψ AQField.q = Q := by
  set g : MvPolynomial (Fin 2) ℚ →+* F :=
    MvPolynomial.eval₂Hom (algebraMap ℚ F) ![(A : F), (Q : F)] with hg
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom (LaurentSeries (LaurentPolynomial ℤ)))
    ![HahnSeries.C (T 1 : LaurentPolynomial ℤ), HahnSeries.single 1 1] with hφ
  have hcomp : g.comp (MvPolynomial.map (Int.castRingHom ℚ)) = ι.comp φ := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [hg, hφ]) fun i => ?_
    fin_cases i <;> simp [hg, hφ, hA, hQ]
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨⟨b, hb⟩, hbp⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) p.support
      fun d => p.coeff d
    have hP : ∃ P : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C ((b : ℤ) : ℚ) * p := by
      refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
      by_cases hd : d ∈ p.support
      · obtain ⟨j, hj⟩ := hbp d hd
        exact ⟨j, by rw [MvPolynomial.coeff_C_mul]; simpa using hj⟩
      · exact ⟨0, by rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.1 hd]; simp⟩
    obtain ⟨P, hP⟩ := hP
    have h0 : ι (φ P) = 0 := by
      rw [← RingHom.comp_apply, ← hcomp, RingHom.comp_apply, hP, map_mul, hp, mul_zero]
    have hP0 : P = 0 := injective_eval₂_laurent
      ((hι (h0.trans (map_zero ι).symm)).trans (map_zero _).symm)
    rw [hP0, map_zero, eq_comm, mul_eq_zero] at hP
    refine hP.resolve_left fun h => nonZeroDivisors.ne_zero hb ?_
    exact_mod_cast MvPolynomial.C_eq_zero.1 h
  refine ⟨IsFractionRing.lift (A := MvPolynomial (Fin 2) ℚ) (g := g) hinj, ?_, ?_⟩
  · show IsFractionRing.lift hinj (algebraMap _ AQField (MvPolynomial.X 0)) = _
    rw [IsFractionRing.lift_algebraMap, hg]
    simp
  · show IsFractionRing.lift hinj (algebraMap _ AQField (MvPolynomial.X 1)) = _
    rw [IsFractionRing.lift_algebraMap, hg]
    simp

end Homfly.ColumnColoured
