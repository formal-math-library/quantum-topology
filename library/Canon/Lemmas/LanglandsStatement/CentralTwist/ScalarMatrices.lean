import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.Hopf.GeneralLinearTwoCentre

/-!
# The centre of `GL₂` is the group of the scalar matrices

Restriction of functions on `GL₂` to the scalar matrices is a map of Hopf algebras to the functions
on the multiplicative group. It is the inclusion of the centre, a subgroup that is neither trivial
nor the whole group.

## Main definitions and results

* `MainEquivalence.scalarMatrices k`: the restriction of functions to the scalar matrices.
* `MainEquivalence.isCentreInclusion_scalarMatrices`: it is the inclusion of the centre.
-/

open HopfPoint HopfPoint.GLTwo LanglandsStatement

open scoped LaurentPolynomial TensorProduct

noncomputable section

universe u

namespace MainEquivalence

variable (k : Type u) [Field k]

/-- The value of a function on `GL₂` at the scalar matrix with the entry `T`. -/
def scalarMatricesAlgHom : GLTwo k →ₐ[k] k[T;T⁻¹] :=
  lift (fun i j => if i = j then LaurentPolynomial.T 1 else 0) (by
    simpa using (LaurentPolynomial.isUnit_T (R := k) 1).mul (LaurentPolynomial.isUnit_T 1))

theorem scalarMatricesAlgHom_x (i j : Fin 2) :
    scalarMatricesAlgHom k (x i j) = if i = j then LaurentPolynomial.T 1 else 0 :=
  lift_x _ _ i j

/-- The restriction of functions on `GL₂` to the subgroup of the scalar matrices, a map of Hopf
algebras to the functions on the multiplicative group. -/
def scalarMatrices : GLTwo k →ₐc[k] k[T;T⁻¹] :=
  BialgHom.ofAlgHom (scalarMatricesAlgHom k)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, scalarMatricesAlgHom_x, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, counit_x]
      split_ifs <;> simp)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, comul_x, scalarMatricesAlgHom_x]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, scalarMatricesAlgHom_x])

/-- A function on `GL₂` vanishes at the scalar matrices exactly if it lies in the ideal of the
centre. -/
theorem ker_scalarMatrices :
    RingHom.ker (scalarMatrices k : GLTwo k →ₐ[k] k[T;T⁻¹]) = scalarIdeal k := by
  refine le_antisymm (fun a ha => ?_)
    ((forall_mem_scalarIdeal_iff (scalarMatricesAlgHom k)).2 (by simp [scalarMatricesAlgHom_x]))
  let q := Ideal.Quotient.mkₐ k (scalarIdeal k)
  have hq {b : GLTwo k} (hb : b ∈ scalarIdeal k) : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb
  have h01 := hq x_zero_one_mem_scalarIdeal
  have h10 := hq x_one_zero_mem_scalarIdeal
  have h11 : q (x 0 0) = q (x 1 1) := sub_eq_zero.1 ((map_sub q _ _).symm.trans
    (hq x_sub_x_mem_scalarIdeal))
  have hu : q (x 0 0) * (q (x 1 1) * q dinv) = 1 := by
    have h := congrArg q (det_mul_dinv (k := k))
    rwa [map_mul, map_sub, map_mul, map_mul, h01, zero_mul, sub_zero, map_one, mul_assoc] at h
  let e : k[T;T⁻¹] →+* GLTwo k ⧸ scalarIdeal k :=
    LaurentPolynomial.eval₂ (algebraMap k _) (Units.mkOfMulEqOne _ _ hu)
  have he : e.comp (scalarMatricesAlgHom k : GLTwo k →+* k[T;T⁻¹]) = q := by
    refine ringHom_ext (fun c => ?_) fun i j => ?_
    · change e (scalarMatricesAlgHom k (algebraMap k _ c)) = q (algebraMap k _ c)
      rw [AlgHom.commutes, AlgHom.commutes, ← LaurentPolynomial.C_eq_algebraMap]
      exact LaurentPolynomial.eval₂_C _ _ c
    · change e (scalarMatricesAlgHom k (x i j)) = q (x i j)
      have hT : e (LaurentPolynomial.T 1) = q (x 0 0) :=
        (LaurentPolynomial.eval₂_T _ _ 1).trans (by simp)
      rw [scalarMatricesAlgHom_x]
      fin_cases i <;> fin_cases j <;> simp [hT, h01, h10, h11]
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.congr_fun he a).symm.trans
    ((congrArg e ha).trans (map_zero e)))

theorem scalarMatrices_surjective : Function.Surjective (scalarMatrices k) := fun f => by
  have hx : scalarMatricesAlgHom k (x 0 0) = LaurentPolynomial.T 1 := scalarMatricesAlgHom_x k 0 0
  have hd : scalarMatricesAlgHom k (x 0 0 * dinv) = LaurentPolynomial.T (-1) := by
    have h := congrArg (scalarMatricesAlgHom k) (det_mul_dinv (k := k))
    simp only [map_mul, map_sub, scalarMatricesAlgHom_x, map_one] at h ⊢
    simp only [Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false, mul_zero, sub_zero] at h ⊢
    calc _ = LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 * LaurentPolynomial.T 1 *
          scalarMatricesAlgHom k dinv) := by
            rw [← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, one_mul]
      _ = _ := by rw [h, mul_one]
  have hT (n : ℤ) : ∃ a, scalarMatricesAlgHom k a = LaurentPolynomial.T n := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨x 0 0 ^ m, by rw [map_pow, hx, LaurentPolynomial.T_pow, mul_one]⟩
    · exact ⟨(x 0 0 * dinv) ^ m, by rw [map_pow, hd, LaurentPolynomial.T_pow, mul_neg_one]⟩
  change ∃ a, scalarMatricesAlgHom k a = f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | C_mul_T n c =>
    obtain ⟨a, ha⟩ := hT n
    exact ⟨c • a, by rw [map_smul, ha, LaurentPolynomial.smul_eq_C_mul]⟩

/-- **The centre of `GL₂` is the group of the scalar matrices.** -/
theorem isCentreInclusion_scalarMatrices : IsCentreInclusion (scalarMatrices k) :=
  ⟨scalarMatrices_surjective k, by
    rw [ker_scalarMatrices]
    exact ⟨isHopfIdeal_scalarIdeal k, fun R _ _ g => by
      rw [forall_mem_scalarIdeal_iff]
      exact (forall_comp_mul_comm_iff g).symm⟩⟩

end MainEquivalence
