/-
The coinvariants of the restriction of functions from `GL₂` to its upper triangular subgroup.
-/
import Canon.Lemmas.Hopf.GeneralLinearTwoUpper
import Canon.RingTheory.HopfAlgebra.Divisible
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Functions on `GL₂` invariant under the upper triangular matrices

The quotient of `GL₂` by the upper triangular matrices `B` is the projective line, so over an
infinite field only the constants are invariant under right translation by `B`: the
coinvariants of `k[GL₂] → k[B]` are the scalars, although the map is not injective.

* `HopfPoint.GLTwo.hopfKernel_upper`: the coinvariants are `⊥`.
* `HopfPoint.GLTwo.x_one_zero_ne_zero`: the entry `x₁₀`, in the kernel, is not zero.
-/

open scoped TensorProduct

noncomputable section

namespace HopfPoint.GLTwo

variable {k : Type*} [Field k]

/-- A function on `GL₂` over an infinite field that vanishes at all invertible matrices is
zero. -/
theorem eq_zero_of_forall_lift [Infinite k] {f : GLTwo k}
    (h : ∀ (v : Fin 2 → Fin 2 → k) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)),
      lift v hv f = 0) : f = 0 := by
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj (det k) f
  have h0 : P * det k = 0 := by
    refine MvPolynomial.funext fun w => ?_
    rw [map_mul, map_zero]
    by_cases hd : MvPolynomial.eval w (det k) = 0
    · rw [hd, mul_zero]
    · have hv : IsUnit (w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0)) := by
        simpa [det, isUnit_iff_ne_zero] using hd
      have hal : (lift (fun i j => w (i, j)) hv).comp
          (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k)) =
          MvPolynomial.aeval w := by
        refine MvPolynomial.algHom_ext fun ij => ?_
        obtain ⟨i, j⟩ := ij
        simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact lift_x _ hv i j
      have h1 := congrArg (lift (fun i j => w (i, j)) hv) hP
      rw [map_mul, h, zero_mul] at h1
      have h2 := AlgHom.congr_fun hal P
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h2
      have h3 : MvPolynomial.aeval w P = 0 := h2.symm.trans h1.symm
      rw [MvPolynomial.aeval_eq_eval] at h3
      rw [h3, zero_mul]
  have hdet : det k ≠ 0 := fun hd => by
    have := congrArg (MvPolynomial.eval fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then (1 : k) else 0) hd
    simp [det] at this
  rw [(mul_eq_zero.1 h0).resolve_right hdet, map_zero] at hP
  exact (((IsLocalization.Away.algebraMap_isUnit (det k)).pow n).mul_left_eq_zero).1 hP

/-- The entry `x₁₀` is not zero. -/
theorem x_one_zero_ne_zero : (x 1 0 : GLTwo k) ≠ 0 := fun h => by
  have := congrArg (lift ![![(1 : k), 0], ![1, 1]] (by simp)) h
  simp at this

/-- Over an infinite field the coinvariants of `k[GL₂] → k[B]` are the scalars. -/
theorem hopfKernel_upper [Infinite k] :
    (Bialgebra.Quotient.mkBialgHom (R := k) (Ideal.span {(x 1 0 : GLTwo k)})).hopfKernel =
      Subalgebra.toSubmodule (⊥ : Subalgebra k (GLTwo k)) := by
  ext f
  rw [BialgHom.mem_hopfKernel, Subalgebra.mem_toSubmodule, Algebra.mem_bot]
  constructor
  swap
  · rintro ⟨c, rfl⟩
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply,
      LinearMap.lTensor_tmul]
    exact congrArg _ (map_one (Bialgebra.Quotient.mkBialgHom (R := k)
      (Ideal.span {(x 1 0 : GLTwo k)})))
  intro hf
  -- translation invariance
  have hinv : ∀ (v u w : Fin 2 → Fin 2 → k) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0))
      (hu : IsUnit (u 0 0 * u 1 1 - u 0 1 * u 1 0))
      (hw : IsUnit (w 0 0 * w 1 1 - w 0 1 * w 1 0)),
      u 1 0 = 0 → (∀ i j, ∑ l, v i l * u l j = w i j) → lift w hw f = lift v hv f := by
    intro v u w hv hu hw hu0 hmul
    have hle : ∀ a ∈ Ideal.span {(x 1 0 : GLTwo k)}, lift u hu a = 0 := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, lift_x, hu0, mul_zero]
    let ū := Ideal.Quotient.liftₐ (Ideal.span {(x 1 0 : GLTwo k)}) (lift u hu) hle
    have hcomp : (Algebra.TensorProduct.lmul' (S := k) k).comp
        ((Algebra.TensorProduct.map (lift v hv) (lift u hu)).comp
          (Bialgebra.comulAlgHom k (GLTwo k))) = lift w hw :=
      algHom_ext fun i j => by simp [comul_x, ← hmul i j, Fin.sum_univ_two]
    have hL : ∀ t : GLTwo k ⊗[k] GLTwo k,
        Algebra.TensorProduct.lmul' (S := k) k (Algebra.TensorProduct.map (lift v hv) ū
          (((Bialgebra.Quotient.mkBialgHom (R := k) (Ideal.span {(x 1 0 : GLTwo k)})) :
            GLTwo k →ₗ[k] GLTwo k ⧸ Ideal.span {(x 1 0 : GLTwo k)}).lTensor (GLTwo k) t)) =
        Algebra.TensorProduct.lmul' (S := k) k
          (Algebra.TensorProduct.map (lift v hv) (lift u hu) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    have h1 := congrArg (fun t => Algebra.TensorProduct.lmul' (S := k) k
      (Algebra.TensorProduct.map (lift v hv) ū t)) hf
    simp only [hL] at h1
    rw [← hcomp]
    refine h1.trans ?_
    simp
  -- the two families of matrices, with polynomial entries
  let lo : GLTwo k →ₐ[k] Polynomial k :=
    lift ![![1, 0], ![Polynomial.X, 1]] (by simp)
  let hi : GLTwo k →ₐ[k] Polynomial k :=
    lift ![![Polynomial.X, -1], ![1, 0]] (by simp)
  have hlo : ∀ t : k, (lo f).eval t = lift ![![1, 0], ![t, 1]] (by simp) f := by
    intro t
    have h : (Polynomial.aeval t).comp lo = lift ![![1, 0], ![t, 1]] (by simp) :=
      algHom_ext fun i j => by fin_cases i <;> fin_cases j <;> simp [lo]
    rw [← h, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]
  have hhi : ∀ s : k, (hi f).eval s = lift ![![s, -1], ![1, 0]] (by simp) f := by
    intro s
    have h : (Polynomial.aeval s).comp hi = lift ![![s, -1], ![1, 0]] (by simp) :=
      algHom_ext fun i j => by fin_cases i <;> fin_cases j <;> simp [hi]
    rw [← h, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]
  have hswap : ∀ t : k, t ≠ 0 → (lo f).eval t = (hi f).eval t⁻¹ := by
    intro t ht
    rw [hlo, hhi]
    refine hinv _ ![![t, 1], ![0, t⁻¹]] _ _ (by simp [ht]) _ (by simp) fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, ht]
  have hpow : lo f * Polynomial.X ^ (hi f).natDegree = (hi f).reverse := by
    have h0 : (lo f * Polynomial.X ^ (hi f).natDegree - (hi f).reverse) * Polynomial.X = 0 := by
      refine Polynomial.funext fun t => ?_
      by_cases ht : t = 0
      · simp [ht]
      · have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
        have h2 := Polynomial.eval₂_reverse_mul_pow (RingHom.id k) t⁻¹ (hi f)
        rw [Polynomial.eval₂_id, Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at h2
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_zero]
        rw [hswap t ht, ← h2, mul_assoc _ _ (t ^ _), ← mul_pow, inv_mul_cancel₀ ht, one_pow,
          mul_one, sub_self, zero_mul]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right Polynomial.X_ne_zero)
  obtain ⟨c, hc⟩ : ∃ c, lo f = Polynomial.C c := by
    by_cases h : lo f = 0
    · exact ⟨0, by rw [h, map_zero]⟩
    · have h1 := congrArg Polynomial.natDegree hpow
      rw [Polynomial.natDegree_mul h (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow] at h1
      have h2 := Polynomial.reverse_natDegree_le (hi f)
      exact Polynomial.natDegree_eq_zero.1 (by omega) |>.imp fun _ => Eq.symm
  have hhic : hi f = Polynomial.C c := by
    have h0 : (hi f - Polynomial.C c) * Polynomial.X = 0 := by
      refine Polynomial.funext fun s => ?_
      by_cases hs : s = 0
      · simp [hs]
      · have h := hswap s⁻¹ (inv_ne_zero hs)
        rw [hc, Polynomial.eval_C, inv_inv] at h
        simp [← h]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right Polynomial.X_ne_zero)
  refine ⟨c, (sub_eq_zero.1 (eq_zero_of_forall_lift fun v hv => ?_)).symm⟩
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
  by_cases h00 : v 0 0 = 0
  · have h10 : v 1 0 ≠ 0 := fun h => by simp [h00, h] at hv
    have h := hinv ![![(0 : k), -1], ![1, 0]] ![![v 1 0, v 1 1], ![0, -v 0 1]] v (by simp)
      (by simpa [h10, h00, isUnit_iff_ne_zero] using hv) hv (by simp) fun i j => by
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, h00]
    rw [h, ← hhi, hhic, Polynomial.eval_C]
  · have h := hinv ![![1, 0], ![v 1 0 / v 0 0, 1]]
      ![![v 0 0, v 0 1], ![0, v 1 1 - v 1 0 / v 0 0 * v 0 1]] v (by simp)
      (by
        refine (isUnit_iff_ne_zero).2 ?_
        have := isUnit_iff_ne_zero.1 hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        intro h0
        apply this
        field_simp at h0
        linear_combination h0)
      hv (by simp) fun i j => by
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
        field_simp
    rw [h, ← hlo, hc, Polynomial.eval_C]

end HopfPoint.GLTwo

end
