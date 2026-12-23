/-
The quasi-idempotents of two nested Young diagrams absorb each other.
-/
import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.Hecke.Seminormal.YoungScalarHook

/-!
# Quasi-idempotents along the tower of Hecke algebras

Let `μ` be a Young diagram, `λ` the diagram without one of its cells, and `e_μ`, `e_λ` their
quasi-idempotents `A T_β B T_β⁻¹`.  Let `T` be the lift of the cycle that moves the last point to
the place of the added cell in the row reading of `μ`.  Then

`e_μ * (T e_λ T⁻¹) * e_μ = h(λ) h(μ) e_μ`,

with the scalars `h(μ)` for which `e_μ * e_μ = h(μ) e_μ`.  So the idempotents `y_μ = h(μ)⁻¹ e_μ`
absorb those of smaller diagrams.

At an admissible parameter the left-hand side is a multiple of `e_μ`, and the factor is the value
at `T_(β_λ)⁻¹ e_λ` of a linear functional on the Hecke algebra on one strand less.  This functional
absorbs the generators of the rows and of the columns of `λ`, so it is a multiple of one entry of
the seminormal matrices.  The multiple is found from the value at `T_(β_λ)⁻¹`, an entry of `e_μ`,
since `T_(β_μ)` is the product of `T`, `T_(β_λ)` and the lift of another cycle.  The general case
follows from the generic one.

## Main results

* `Garside.Perm.invCount_mul_of_forall`: when the numbers of inversions of two permutations add up.
* `HeckeAlgebraB.ContentRep.map_eq_mul_of_absorb`: the functionals that absorb rows and columns.
* `HeckeAlgebraB.ContentRep.permT_eq_mul_incl_mul`: the lift of the permutation between the two
  readings, along the tower.
* `HeckeAlgebraB.ContentRep.youngElt_mul_cycleIcc_mul`: the law, over every commutative ring.
-/

open Equiv Finset

namespace Garside.Perm

/-- If the inversions of `v` are inversions of `u * v`, the numbers of inversions add up. -/
theorem invCount_mul_of_forall {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : ∀ i j, i < j → v j < v i → u (v j) < u (v i)) :
    invCount (u * v) = invCount u + invCount v := by
  have h1 : (inversions (u * v)).filter (fun p => v p.2 < v p.1) = inversions v := by
    ext p
    simp only [mem_filter, mem_inversions, Perm.mul_apply]
    exact ⟨fun hp => ⟨hp.1.1, hp.2⟩, fun hp => ⟨⟨hp.1, h _ _ hp.1 hp.2⟩, hp.2⟩⟩
  have h2 : ((inversions (u * v)).filter fun p => ¬ v p.2 < v p.1).card = invCount u := by
    refine card_nbij' (fun p => (v p.1, v p.2)) (fun p => (v.symm p.1, v.symm p.2))
      (fun p hp => ?_) (fun p hp => ?_) (fun p _ => by simp) (fun p _ => by simp)
    · obtain ⟨hp, hp'⟩ := mem_filter.1 (mem_coe.1 hp)
      have hp := mem_inversions.1 hp
      exact mem_coe.2 (mem_inversions.2
        ⟨lt_of_le_of_ne (not_lt.1 hp') fun e => hp.1.ne (v.injective e), hp.2⟩)
    · have hp := mem_inversions.1 (mem_coe.1 hp)
      have hlt : v.symm p.1 < v.symm p.2 := lt_of_not_ge fun hle => by
        have := h _ _ (lt_of_le_of_ne hle fun e => hp.1.ne' (v.symm.injective e))
        rw [v.apply_symm_apply, v.apply_symm_apply] at this
        exact lt_asymm (this hp.1) hp.2
      refine mem_coe.2 (mem_filter.2 ⟨mem_inversions.2 ⟨hlt, ?_⟩, ?_⟩)
      · simpa using hp.2
      · simpa using hp.1.le
  rw [invCount, ← card_filter_add_card_filter_not (fun p : Fin n × Fin n => v p.2 < v p.1), h1, h2,
    add_comm]
  rfl

end Garside.Perm

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram TensorRep Garside.Perm

variable {R : Type*} [CommRing R] {t : Rˣ} {N m : ℕ}

/-- The product of a matrix unit with an element. -/
theorem matUnit_mul (ht : Admissible t) (U V : Std N) (x : HeckeAlgebraB R ((t : R) - 1) t N) :
    matUnit ht U V * x = ∑ W : Std N, seminormalRep ht N x V W • matUnit ht U W := by
  by_cases h : U.shape = V.shape
  · conv_lhs => rw [← mul_one (matUnit ht U V * x), ← sum_matUnit_self ht N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun W _ => matUnit_mul_mul_matUnit ht h rfl x
  · rw [matUnit_of_shape_ne ht h, zero_mul]
    refine (Finset.sum_eq_zero fun W _ => ?_).symm
    by_cases h' : U.shape = W.shape
    · rw [seminormalRep_apply_of_shape_ne ht x V W fun e => h (h'.trans e.symm), zero_smul]
    · rw [matUnit_of_shape_ne ht h', smul_zero]

/-- The product of an element with a matrix unit. -/
theorem mul_matUnit (ht : Admissible t) (U V : Std N) (x : HeckeAlgebraB R ((t : R) - 1) t N) :
    x * matUnit ht U V = ∑ W : Std N, seminormalRep ht N x W U • matUnit ht W V := by
  by_cases h : U.shape = V.shape
  · conv_lhs => rw [← one_mul (x * matUnit ht U V), ← sum_matUnit_self ht N, Finset.sum_mul]
    exact Finset.sum_congr rfl fun W _ => by
      rw [← mul_assoc, matUnit_mul_mul_matUnit ht rfl h x]
  · rw [matUnit_of_shape_ne ht h, mul_zero]
    refine (Finset.sum_eq_zero fun W _ => ?_).symm
    by_cases h' : W.shape = V.shape
    · rw [seminormalRep_apply_of_shape_ne ht x W U fun e => h (e.symm.trans h'), zero_smul]
    · rw [matUnit_of_shape_ne ht h', smul_zero]

/-- **The support of a functional.** A linear functional on the Hecke algebra that the generators
of one column of `Q` change by a sign, as factors on the left, and those of one row of `P` multiply
by `t`, as factors on the right, is a multiple of the seminormal matrix entry at `(Q, P)`. -/
theorem map_eq_mul_of_absorb (ht : Admissible t) {P Q : Std N}
    (hP : ∀ i j : Fin N, i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin N, i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) (φ : HeckeAlgebraB R ((t : R) - 1) t N →ₗ[R] R)
    (hA : ∀ i : Fin (N - 1), (P.box (posL i)).1 = (P.box (posR i)).1 → ∀ x,
      φ (x * T ((t : R) - 1) (t : R) i) = t * φ x)
    (hB : ∀ i : Fin (N - 1), (Q.box (posL i)).2 = (Q.box (posR i)).2 → ∀ x,
      φ (T ((t : R) - 1) (t : R) i * x) = -φ x) (x : HeckeAlgebraB R ((t : R) - 1) t N) :
    φ x = seminormalRep ht N x Q P * φ (matUnit ht Q P) := by
  classical
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ V U, seminormalRep ht N Z V U = φ (matUnit ht U V) := by
    refine ⟨∑ V : Std N, ∑ U : Std N, φ (matUnit ht U V) • matUnit ht V U, fun V U => ?_⟩
    have h : seminormalRep ht N (∑ V : Std N, ∑ U : Std N, φ (matUnit ht U V) • matUnit ht V U) =
        Matrix.of fun V U => φ (matUnit ht U V) := by
      rw [Matrix.matrix_eq_sum_single (Matrix.of fun V U => φ (matUnit ht U V)), map_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [map_smul, Matrix.of_apply]
      by_cases hs : V.shape = U.shape
      · rw [seminormalRep_matUnit ht hs, Matrix.smul_single, smul_eq_mul, mul_one]
      · rw [matUnit_of_shape_ne ht (Ne.symm hs), map_zero, zero_smul, Matrix.single_zero]
    rw [h, Matrix.of_apply]
  have hzero : ∀ U V, φ (matUnit ht U V) ≠ 0 → V = P ∧ U = Q := fun U V h =>
    eq_of_seminormalRep_ne_zero ht hP hQ hPQ (Z := Z)
      (fun i hi => seminormalRep_injective ht N (Matrix.ext fun V U => by
        rw [map_mul, Matrix.mul_apply, map_smul, Matrix.smul_apply, hZ, smul_eq_mul, ← hA i hi,
          matUnit_mul, map_sum]
        exact Finset.sum_congr rfl fun W _ => by rw [hZ, map_smul, smul_eq_mul]))
      (fun i hi => seminormalRep_injective ht N (Matrix.ext fun V U => by
        rw [map_mul, Matrix.mul_apply, map_neg, Matrix.neg_apply, hZ, ← hB i hi, mul_matUnit,
          map_sum]
        exact Finset.sum_congr rfl fun W _ => by rw [hZ, map_smul, smul_eq_mul, mul_comm]))
      (by rwa [hZ])
  conv_lhs => rw [eq_sum_matUnit ht x]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single Q (fun U _ hU => Finset.sum_eq_zero fun V _ => ?_)
    (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single P (fun V _ hV => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [not_not.1 fun h => hV (hzero Q V h).1, mul_zero]
  · rw [not_not.1 fun h => hU (hzero U V h).2, mul_zero]

/-- The generator of two neighbours in one row multiplies the basis vector of a row reading tableau
by `t`. -/
theorem mul_T_apply_of_row (ht : Admissible t) {P : Std N}
    (hP : ∀ i j : Fin N, i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    {i : Fin (N - 1)} (hi : (P.box (posL i)).1 = (P.box (posR i)).1)
    (x : HeckeAlgebraB R ((t : R) - 1) t N) (U : Std N) :
    seminormalRep ht N (x * T ((t : R) - 1) (t : R) i) U P = t * seminormalRep ht N x U P := by
  have hb : P.box (posR i) = ((P.box (posL i)).1, (P.box (posL i)).2 + 1) :=
    P.box_succ_of_rowReading hP (posL i) (posL_val_succ_lt i) hi
  have hc : P.content (posR i) - P.content (posL i) = 1 := by
    simp only [Std.content, hb]
    push_cast
    ring
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single P (fun W _ hW => ?_)
    (fun h => absurd (Finset.mem_univ _) h), seminormalRep_T_apply, hc, diagC_one, if_pos rfl,
    offC_of_not_le t (by norm_num), ite_self, add_zero, mul_comm]
  rw [seminormalRep_T_apply, hc, if_neg (Ne.symm hW), offC_of_not_le t (by norm_num), ite_self,
    add_zero, mul_zero]

/-- The generator of two neighbours in one column changes the sign of the basis covector of a column
reading tableau. -/
theorem T_mul_apply_of_col (ht : Admissible t) {Q : Std N}
    (hQ : ∀ i j : Fin N, i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    {i : Fin (N - 1)} (hi : (Q.box (posL i)).2 = (Q.box (posR i)).2)
    (x : HeckeAlgebraB R ((t : R) - 1) t N) (U : Std N) :
    seminormalRep ht N (T ((t : R) - 1) (t : R) i * x) Q U = -seminormalRep ht N x Q U := by
  have hb : Q.swapAxes.box (posR i) =
      ((Q.swapAxes.box (posL i)).1, (Q.swapAxes.box (posL i)).2 + 1) :=
    Q.swapAxes.box_succ_of_rowReading hQ (posL i) (posL_val_succ_lt i) hi
  have hc : Q.content (posR i) - Q.content (posL i) = -1 := by
    have h1 : (Q.box (posR i)).1 = (Q.box (posL i)).1 + 1 := congrArg Prod.snd hb
    have h2 : (Q.box (posR i)).2 = (Q.box (posL i)).2 := congrArg Prod.fst hb
    simp only [Std.content, h1, h2]
    push_cast
    ring
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single Q (fun W _ hW => ?_)
    (fun h => absurd (Finset.mem_univ _) h), seminormalRep_T_apply, hc, diagC_neg_one ht,
    if_pos rfl, offC_of_not_le t (by norm_num), ite_self, add_zero, neg_one_mul]
  rw [seminormalRep_T_apply, if_neg hW, zero_add, ite_eq_right_iff.2 fun h => ?_, zero_mul]
  have h1 := congrFun h (posL i)
  have h2 := congrFun h (posR i)
  rw [Function.comp_apply, Equiv.swap_apply_left] at h1
  rw [Function.comp_apply, Equiv.swap_apply_right] at h2
  exact offC_of_not_le t (by rw [h1, h2, ← neg_sub, hc]; norm_num)

/-- The product `e_μ K e_λ K⁻¹ e_μ`, for an element `K` that carries the neighbours in the rows of
`λ` to neighbours in those of `μ`, and with `T_(β_μ) = K T_(β_λ) K'` for an element `K'` that does
the same for the columns. -/
theorem youngElt_mul_incl_mul (ht : Admissible t) {P Q : Std (m + 1 + 1)} {P' Q' : Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1 + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1 + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape)
    (hP' : ∀ i j : Fin (m + 1), i < j →
      (P'.box i).1 < (P'.box j).1 ∨ ((P'.box i).1 = (P'.box j).1 ∧ (P'.box i).2 < (P'.box j).2))
    (hQ' : ∀ i j : Fin (m + 1), i < j →
      (Q'.box i).2 < (Q'.box j).2 ∨ ((Q'.box i).2 = (Q'.box j).2 ∧ (Q'.box i).1 < (Q'.box j).1))
    (hPQ' : P'.shape = Q'.shape) {β : Equiv.Perm (Fin (m + 1 + 1))} {β' : Equiv.Perm (Fin (m + 1))}
    {Y K Ki K' Ki' : HeckeAlgebraB R ((t : R) - 1) t (m + 1 + 1)}
    {Y' : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1)
    (hY' : permT t β' * Y' = 1) (hK : K * Ki = 1) (hKi : Ki * K = 1) (hK' : K' * Ki' = 1)
    (hKi' : Ki' * K' = 1)
    (hrow : ∀ a : Fin (m + 1 - 1), (P'.box (posL a)).1 = (P'.box (posR a)).1 →
      ∃ i : Fin (m + 1 + 1 - 1), (P.box (posL i)).1 = (P.box (posR i)).1 ∧
        K * incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a) = T ((t : R) - 1) (t : R) i * K)
    (hcol : ∀ a : Fin (m + 1 - 1), (Q'.box (posL a)).2 = (Q'.box (posR a)).2 →
      ∃ i : Fin (m + 1 + 1 - 1), (Q.box (posL i)).2 = (Q.box (posR i)).2 ∧
        incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a) * K' = K' * T ((t : R) - 1) (t : R) i)
    (hX : permT t β = K * incl _ _ (m + 1).le_succ (permT t β') * K') :
    youngElt t P Q β Y * (K * incl _ _ (m + 1).le_succ (youngElt t P' Q' β' Y') * Ki) *
        youngElt t P Q β Y =
      (youngScalar ht P' Q' β' Y' * youngScalar ht P Q β Y) • youngElt t P Q β Y := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : HeckeAlgebraB R ((t : R) - 1) t (m + 1) →ₗ[R] R, ∀ x,
      φ x = seminormalRep ht _ (Ki' * incl _ _ (m + 1).le_succ x * Ki) Q P :=
    ⟨(Matrix.entryLinearMap R R Q P) ∘ₗ (seminormalRep ht _).toLinearMap ∘ₗ
      LinearMap.mulLeftRight R (Ki', Ki) ∘ₗ (incl _ _ (m + 1).le_succ).toLinearMap, fun x => rfl⟩
  have hφ' := map_eq_mul_of_absorb ht hP' hQ' hPQ' φ (fun a ha x => by
    obtain ⟨i, hi, hKa⟩ := hrow a ha
    have h1 : incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a) * Ki =
        Ki * T ((t : R) - 1) (t : R) i := by
      calc _ = Ki * (K * incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a)) * Ki := by
            rw [← mul_assoc, hKi, one_mul]
        _ = _ := by rw [hKa, ← mul_assoc, mul_assoc _ K, hK, mul_one]
    have h2 : Ki' * incl _ _ (m + 1).le_succ (x * T ((t : R) - 1) (t : R) a) * Ki =
        Ki' * incl _ _ (m + 1).le_succ x * Ki * T ((t : R) - 1) (t : R) i := by
      rw [map_mul, mul_assoc, mul_assoc, h1]
      simp only [mul_assoc]
    rw [hφ, hφ, h2, mul_T_apply_of_row ht hP hi]) (fun a ha x => by
    obtain ⟨i, hi, hKa⟩ := hcol a ha
    have h1 : Ki' * incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a) =
        T ((t : R) - 1) (t : R) i * Ki' := by
      calc _ = Ki' * (incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a) * K') * Ki' := by
            rw [mul_assoc, mul_assoc, hK', mul_one]
        _ = _ := by rw [hKa, ← mul_assoc, hKi', one_mul]
    have h2 : Ki' * incl _ _ (m + 1).le_succ (T ((t : R) - 1) (t : R) a * x) * Ki =
        T ((t : R) - 1) (t : R) i * (Ki' * incl _ _ (m + 1).le_succ x * Ki) := by
      rw [map_mul, ← mul_assoc, h1]
      simp only [mul_assoc]
    rw [hφ, hφ, h2, T_mul_apply_of_col ht hQ hi])
  -- the inverse of the lift
  have hYK : Y = Ki' * incl _ _ (m + 1).le_succ Y' * Ki := (isUnit_permT t β).mul_left_cancel (by
    calc _ = K * (incl _ _ (m + 1).le_succ (permT t β') * (K' * Ki') *
          incl _ _ (m + 1).le_succ Y') * Ki := by
            rw [hY, hK', mul_one, ← map_mul, hY', map_one, mul_one, hK]
      _ = _ := by rw [hX]; simp only [mul_assoc])
  have hentry : ∀ z, seminormalRep ht _ (youngElt t P Q β Y * z) P P =
      seminormalRep ht _ (youngRow t P * permT t β * youngCol t Q) P Q *
        seminormalRep ht _ (Y * z) Q P := fun z => by
    rw [youngElt, mul_assoc _ Y z, map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_single Q (fun W _ hW => ?_) fun h => absurd (Finset.mem_univ _) h
    rw [not_not.1 fun h => hW (eq_of_seminormalRep_ne_zero ht hP hQ hPQ (fun i hi => ?_)
      (fun i hi => ?_) h).2, zero_mul]
    · rw [mul_assoc (youngRow t P), ← mul_assoc, T_mul_youngRow t P i hi, smul_mul_assoc]
    · rw [mul_assoc _ (youngCol t Q), youngCol_mul_T t Q i hi, mul_neg]
  have hscal : youngScalar ht P Q β Y =
      seminormalRep ht _ (youngRow t P * permT t β * youngCol t Q) P Q * φ Y' := by
    rw [youngScalar, ← mul_one (youngElt t P Q β Y), hentry, mul_one, hφ, ← hYK]
  have hmid : Y * (K * incl _ _ (m + 1).le_succ (youngElt t P' Q' β' Y') * Ki) =
      Ki' * incl _ _ (m + 1).le_succ (Y' * youngElt t P' Q' β' Y') * Ki := by
    calc _ = Ki' * incl _ _ (m + 1).le_succ Y' * (Ki * K) *
          incl _ _ (m + 1).le_succ (youngElt t P' Q' β' Y') * Ki := by
            rw [hYK]; simp only [mul_assoc]
      _ = _ := by rw [hKi, mul_one, map_mul, mul_assoc Ki']
  have hval : φ (Y' * youngElt t P' Q' β' Y') = youngScalar ht P' Q' β' Y' * φ Y' := by
    rw [hφ', hφ' Y', map_mul, Matrix.mul_apply, Finset.sum_eq_single P' (fun W _ hW => by
      rw [seminormalRep_youngElt_of_ne ht hP' hQ' hPQ' β' Y' hW, mul_zero])
      fun h => absurd (Finset.mem_univ _) h, youngScalar]
    ring
  apply seminormalRep_injective ht
  ext U V
  rw [map_mul, map_smul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_eq_single P (fun W _ hW => by
      rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hW, mul_zero])
    fun h => absurd (Finset.mem_univ _) h]
  by_cases hU : U = P
  · rw [hU, hentry, hmid, ← hφ, hval, hscal]
    ring
  · rw [map_mul, Matrix.mul_apply, Finset.sum_eq_zero (fun W _ => by
      rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU, zero_mul]), zero_mul,
      seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU, mul_zero]

/-- If a permutation carries the pair of points `i`, `i + 1` to the pair `j`, `j + 1`, its lift
carries the generator of index `i` to that of index `j`. -/
theorem permT_mul_genT (t : Rˣ) {v : Equiv.Perm (Fin (m + 1))} {i j : Fin m}
    (h : v i.castSucc = j.castSucc) (h' : v i.succ = j.succ) :
    permT t v * genT t i = genT t j * permT t v := by
  have hlt : v i.castSucc < v i.succ := by
    rw [h, h']
    exact Fin.castSucc_lt_succ
  have hlt' : v⁻¹ j.castSucc < v⁻¹ j.succ := by
    rw [← h, ← h', Perm.coe_inv, symm_apply_apply, symm_apply_apply]
    exact Fin.castSucc_lt_succ
  have e : v * adjSwap i = adjSwap j * v := by
    rw [adjSwap, adjSwap, mul_swap_eq_swap_mul, h, h']
  rw [← permT_mul_adjSwap t hlt, e, permT, permBraid_mul (braidRel_genT t) (by
    rw [invCount_adjSwap_mul_of_lt hlt', invCount_adjSwap, add_comm]),
    permBraid_adjSwap (braidRel_genT t)]
  rfl

/-- The scalar of a quasi-idempotent is the product of the quantum hook lengths, up to a power
of `t`. -/
theorem youngScalar_eq_prod_hookLength (ht : Admissible t) {P Q : Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
    {Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1) :
    youngScalar ht P Q β Y = ((t⁻¹ : Rˣ) : R) ^ (∑ c ∈ P.shape.cells, c.1) *
      ∏ c ∈ P.shape.cells, qnum t (P.shape.hookLength c : ℤ) := by
  have h := congrArg (Induced.trGen (0 : R) m) ((youngElt_mul_self ht hP hQ hPQ β Y).symm.trans
    (youngElt_mul_self_hookLength t hP hQ hPQ hβ hY))
  rwa [map_smul, map_smul, trGen_zero_youngElt hP hQ hβ hY, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h

/-- The base change commutes with the inclusion into the Hecke algebra on one more strand. -/
theorem mapUnit_incl_succ {R' : Type*} [CommRing R'] (f : R →+* R')
    (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    mapUnit f t (m + 1) (incl _ _ m.le_succ x) = incl _ _ m.le_succ (mapUnit f t m x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, mapUnit_algebraMap, mapUnit_algebraMap, AlgHom.commutes]
  | gen i => rw [incl_T, mapUnit_T, mapUnit_T, incl_T]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]

/-- The base change carries the inverse of a lift to the inverse of the lift. -/
theorem permT_mul_mapUnit {R' : Type*} [CommRing R'] (f : R →+* R') {π : Equiv.Perm (Fin (m + 1))}
    {W : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (h : permT t π * W = 1) :
    permT (Units.map (f : R →* R') t) π * mapUnit f t (m + 1) W = 1 := by
  rw [← mapUnit_permT, ← map_mul, h, map_one]

section Nested

variable {P Q : Std (m + 1 + 1)} {P' Q' : Std (m + 1)}
  (hP : ∀ i j : Fin (m + 1 + 1), i < j →
    (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
  (hQ : ∀ i j : Fin (m + 1 + 1), i < j →
    (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
  (hP' : ∀ i j : Fin (m + 1), i < j →
    (P'.box i).1 < (P'.box j).1 ∨ ((P'.box i).1 = (P'.box j).1 ∧ (P'.box i).2 < (P'.box j).2))
  (hQ' : ∀ i j : Fin (m + 1), i < j →
    (Q'.box i).2 < (Q'.box j).2 ∨ ((Q'.box i).2 = (Q'.box j).2 ∧ (Q'.box i).1 < (Q'.box j).1))
  {β : Equiv.Perm (Fin (m + 1 + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
  {β' : Equiv.Perm (Fin (m + 1))} (hβ' : ∀ a, P'.box (β' a) = Q'.box a)
  {κ κ' : Equiv.Perm (Fin (m + 1 + 1))} (hκ : ∀ a, P.box (κ a.castSucc) = P'.box a)
  (hκ' : ∀ a, Q.box (κ' a.castSucc) = Q'.box a)

include hP in
/-- The entries of a row reading tableau follow the lexicographic order of the cells. -/
theorem lt_of_row_reading {i j : Fin (m + 1 + 1)}
    (h : (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2)) :
    i < j := by
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with rfl | hlt
  · omega
  · have := hP _ _ hlt
    omega

include hP hP' in
/-- The cycle that moves the last point to the place of an added cell compares the two row
readings. -/
theorem box_cycleIcc_castSucc (hle : P'.shape ≤ P.shape) {p : Fin (m + 1 + 1)}
    (hp : P.box p ∉ P'.shape) (a : Fin (m + 1)) :
    P.box (Fin.cycleIcc p (Fin.last (m + 1)) a.castSucc) = P'.box a := by
  have hσ : ∀ a, ∃ b, P.box (p.succAbove b) = P'.box a := fun a => by
    have ha : P'.box a ∈ P'.shape := Std.mem_shape.2 ⟨a, rfl⟩
    obtain ⟨j, hj⟩ := Std.mem_shape.1 (hle ha)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (fun e : j = p => hp (by rwa [← e, hj]))
    exact ⟨b, hj⟩
  choose σ hσ using hσ
  have hmono : StrictMono σ := fun a b hab => by
    have h := lt_of_row_reading hP (i := p.succAbove (σ a)) (j := p.succAbove (σ b)) (by
      rw [hσ, hσ]
      exact hP' a b hab)
    exact Fin.succAbove_lt_succAbove_iff.1 h
  have hid : σ = id := (hmono.range_inj strictMono_id).1 (by
    rw [(Finite.injective_iff_surjective.1 hmono.injective).range_eq, Set.range_id])
  have hcyc : Fin.cycleIcc p (Fin.last (m + 1)) a.castSucc = p.succAbove a := by
    have h := congrFun (Fin.cycleIcc_comp_succAbove p (Fin.last (m + 1)) (Fin.le_last p)) a
    rwa [Function.comp_apply, Fin.succAbove_last] at h
  rw [hcyc, ← hσ a, hid, id]

include hP hP' hκ in
/-- Adding a cell does not change the order of the other cells in the row reading. -/
theorem lt_of_castSucc_lt {a b : Fin (m + 1)} (h : a < b) : κ a.castSucc < κ b.castSucc :=
  lt_of_row_reading hP (by rw [hκ, hκ]; exact hP' a b h)

include hP hP' hκ in
/-- Adding a cell does not separate neighbours in a row. -/
theorem exists_neighbours (a : Fin m) (ha : (P'.box a.castSucc).1 = (P'.box a.succ).1) :
    ∃ i : Fin (m + 1), κ a.castSucc.castSucc = i.castSucc ∧ κ a.succ.castSucc = i.succ ∧
      (P.box i.castSucc).1 = (P.box i.succ).1 := by
  have h1 : P'.box a.succ = ((P'.box a.castSucc).1, (P'.box a.castSucc).2 + 1) :=
    P'.box_succ_of_rowReading hP' a.castSucc (by simp) ha
  have hlt := lt_of_castSucc_lt hP hP' hκ (Fin.castSucc_lt_succ (i := a))
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), i.castSucc = κ a.castSucc.castSucc :=
    Fin.exists_castSucc_eq.2 (hlt.trans_le (Fin.le_last _)).ne
  have hi' : κ a.succ.castSucc = i.succ := by
    rcases lt_trichotomy (κ a.succ.castSucc) i.succ with h | h | h
    · exact absurd (Fin.castSucc_lt_iff_succ_le.1 (hi ▸ hlt)) (not_le.2 h)
    · exact h
    · have h2 := hP _ _ (Fin.castSucc_lt_succ (i := i))
      have h3 := hP _ _ h
      rw [hi, hκ] at h2
      rw [hκ, h1] at h3
      simp only at h3
      omega
  exact ⟨i, hi.symm, hi', by rw [← hi', hi, hκ, hκ, ha]⟩

include hP hQ hP' hQ' hβ hβ' hκ hκ' in
/-- **The permutation between the two readings, along the tower.** Let `κ` and `κ'` move the last
point to the place of the added cell in the row reading and in the column reading.  The permutation
`β` from the column reading to the row reading is `κ β' κ'⁻¹`, and the lengths add up. -/
theorem permT_eq_mul_incl_mul (t : Rˣ) :
    permT t β = permT t κ * incl _ _ (m + 1).le_succ (permT t β') * permT t κ'⁻¹ := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = κ⁻¹ * β * κ' := ⟨_, rfl⟩
  have hβσ : β = κ * (σ * κ'⁻¹) := by rw [hσ]; group
  have hcast : ∀ a : Fin (m + 1), σ a.castSucc = (β' a).castSucc := fun a => by
    rw [hσ, Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact P.isStdSeq.1 (by rw [hβ, hκ', hκ, hβ'])
  have hlast : σ (Fin.last (m + 1)) = Fin.last (m + 1) := by
    by_contra hne
    obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.2 hne
    refine (Fin.castSucc_lt_last (β'.symm b)).ne (σ.injective ?_)
    rw [hcast, apply_symm_apply, hb]
  have hσT : permT t σ = incl _ _ (m + 1).le_succ (permT t β') := permT_eq_up t β' σ hcast hlast
  have hκm : ∀ a b : Fin (m + 1), a < b → κ a.castSucc < κ b.castSucc := fun a b h =>
    lt_of_castSucc_lt hP hP' hκ h
  have hκm' : ∀ a b : Fin (m + 1), a < b → κ' a.castSucc < κ' b.castSucc := fun a b h =>
    lt_of_castSucc_lt (P := Q.swapAxes) (P' := Q'.swapAxes) hQ hQ'
      (fun a => congrArg Prod.swap (hκ' a)) h
  have h1 : invCount (σ * κ'⁻¹) = invCount σ + invCount κ'⁻¹ := by
    refine invCount_mul_of_forall fun i j hij h => ?_
    obtain ⟨a, rfl⟩ := κ'.surjective i
    obtain ⟨b, rfl⟩ := κ'.surjective j
    rw [Perm.coe_inv, symm_apply_apply, symm_apply_apply] at h ⊢
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_le (Fin.le_last _)).ne
    induction a using Fin.lastCases with
    | last => rw [hlast, hcast]; exact Fin.castSucc_lt_last _
    | cast a => exact absurd (hκm' _ _ (Fin.castSucc_lt_castSucc_iff.1 h)) (not_lt.2 hij.le)
  have h2 : invCount (κ * (σ * κ'⁻¹)) = invCount κ + invCount (σ * κ'⁻¹) := by
    refine invCount_mul_of_forall fun i j hij h => ?_
    obtain ⟨v, hv⟩ := Fin.exists_castSucc_eq.2 (h.trans_le (Fin.le_last _)).ne
    by_cases hu : (σ * κ'⁻¹) i = Fin.last (m + 1)
    · -- the new cell comes before `j` along the columns, so after it along the rows
      have hi : κ'.symm i = Fin.last (m + 1) := σ.injective (hu.trans hlast.symm)
      have hj : κ'.symm j ≠ Fin.last (m + 1) := fun e =>
        hij.ne' (κ'.symm.injective (e.trans hi.symm))
      obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.2 hj
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← hβσ]
      refine lt_of_row_reading hP (Or.inl ?_)
      rw [hβ, hβ]
      by_contra hn
      have hle : Q.box i ≤ Q'.box b := by
        rw [← hκ', hb, apply_symm_apply]
        refine Prod.le_def.2 ⟨not_lt.1 hn, ?_⟩
        rcases hQ i j hij with h | h
        · exact h.le
        · exact h.1.le
      obtain ⟨a, ha⟩ := Std.mem_shape.1 (Q'.shape.isLowerSet hle (Std.mem_shape.2 ⟨b, rfl⟩))
      rw [← hκ'] at ha
      refine (Fin.castSucc_lt_last a).ne ?_
      rw [← hi, ← Q.isStdSeq.1 ha, symm_apply_apply]
    · obtain ⟨u, hu⟩ := Fin.exists_castSucc_eq.2 hu
      rw [← hu, ← hv] at h ⊢
      exact hκm _ _ (Fin.castSucc_lt_castSucc_iff.1 h)
  rw [← hσT, hβσ]
  simp only [permT]
  rw [permBraid_mul (braidRel_genT t) h2, permBraid_mul (braidRel_genT t) h1, mul_assoc]

include hP hQ hP' hQ' hβ hβ' hκ in
/-- **Nested quasi-idempotents** at an admissible parameter. -/
theorem youngElt_mul_conj_mul (ht : Admissible t) (hPQ : P.shape = Q.shape)
    (hPQ' : P'.shape = Q'.shape) {Y Ki : HeckeAlgebraB R ((t : R) - 1) t (m + 1 + 1)}
    {Y' : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1)
    (hY' : permT t β' * Y' = 1) (hK : permT t κ * Ki = 1) :
    youngElt t P Q β Y * (permT t κ * incl _ _ (m + 1).le_succ (youngElt t P' Q' β' Y') * Ki) *
        youngElt t P Q β Y =
      (youngScalar ht P' Q' β' Y' * youngScalar ht P Q β Y) • youngElt t P Q β Y := by
  obtain ⟨κ', hκ'⟩ : ∃ κ' : Equiv.Perm (Fin (m + 1 + 1)), ∀ a, Q.box (κ' a.castSucc) = Q'.box a :=
    ⟨β⁻¹ * κ * finSuccEquivLast.symm.permCongr (optionCongr β'), fun a => by
      rw [← hβ, ← hβ', ← hκ]
      simp⟩
  obtain ⟨u, hu⟩ := isUnit_permT t κ
  obtain ⟨u', hu'⟩ := isUnit_permT t κ'⁻¹
  refine youngElt_mul_incl_mul ht hP hQ hPQ hP' hQ' hPQ' (K := permT t κ) (K' := permT t κ'⁻¹)
    (Ki' := ↑u'⁻¹) hY hY' hK ?_ (by rw [← hu', Units.mul_inv]) (by rw [← hu', Units.inv_mul])
    (fun a ha => ?_) (fun a ha => ?_) (permT_eq_mul_incl_mul hP hQ hP' hQ' hβ hβ' hκ hκ' t)
  · rw [← hu] at hK ⊢
    rw [← Units.inv_eq_of_mul_eq_one_right hK, Units.inv_mul]
  · obtain ⟨i, hi, hi', hrow⟩ := exists_neighbours hP hP' hκ a ha
    exact ⟨i, hrow, (congrArg _ (up_genT t (m := m) a)).trans (permT_mul_genT t hi hi')⟩
  · obtain ⟨i, hi, hi', hcol⟩ := exists_neighbours (P := Q.swapAxes) (P' := Q'.swapAxes) hQ hQ'
      (fun a => congrArg Prod.swap (hκ' a)) a ha
    exact ⟨i, hcol, (congrArg (· * permT t κ'⁻¹) (up_genT t (m := m) a)).trans
      (permT_mul_genT t (Perm.inv_eq_iff_eq.2 hi.symm) (Perm.inv_eq_iff_eq.2 hi'.symm)).symm⟩

include hP hQ hP' hQ' hβ hβ' in
/-- **Nested quasi-idempotents**, at every unit `t` of every commutative ring: the quasi-idempotent
of a diagram absorbs that of the diagram without the cell number `p` in the row reading. -/
theorem youngElt_mul_cycleIcc_mul (t : Rˣ) (hPQ : P.shape = Q.shape) (hPQ' : P'.shape = Q'.shape)
    (hle : P'.shape ≤ P.shape) {p : Fin (m + 1 + 1)} (hp : P.box p ∉ P'.shape)
    {Y Z : HeckeAlgebraB R ((t : R) - 1) t (m + 1 + 1)}
    {Y' : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1)
    (hY' : permT t β' * Y' = 1) (hZ : permT t (Fin.cycleIcc p (Fin.last (m + 1))) * Z = 1) :
    youngElt t P Q β Y * (permT t (Fin.cycleIcc p (Fin.last (m + 1))) *
          incl _ _ (m + 1).le_succ (youngElt t P' Q' β' Y') * Z) * youngElt t P Q β Y =
      ((((t⁻¹ : Rˣ) : R) ^ (∑ c ∈ P'.shape.cells, c.1) *
          ∏ c ∈ P'.shape.cells, qnum t (P'.shape.hookLength c : ℤ)) *
        (((t⁻¹ : Rˣ) : R) ^ (∑ c ∈ P.shape.cells, c.1) *
          ∏ c ∈ P.shape.cells, qnum t (P.shape.hookLength c : ℤ))) • youngElt t P Q β Y := by
  obtain ⟨κ, hκp, hκ⟩ : ∃ κ, κ = Fin.cycleIcc p (Fin.last (m + 1)) ∧
      ∀ a : Fin (m + 1), P.box (κ a.castSucc) = P'.box a :=
    ⟨_, rfl, box_cycleIcc_castSucc hP hP' hle hp⟩
  rw [← hκp] at hZ ⊢
  -- the generic parameter
  let U : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  let ι : LaurentPolynomial ℤ →+* FractionRing (LaurentPolynomial ℤ) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  set K := FractionRing (LaurentPolynomial ℤ)
  have hadm : Admissible (Units.map (ι : LaurentPolynomial ℤ →* K) U) := by
    refine admissible_of_pow_ne_one _ fun j hj e => ?_
    rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, ← map_pow, ← map_one ι,
      LaurentPolynomial.T_pow, mul_one, ← LaurentPolynomial.T_zero] at e
    have := AddMonoidAlgebra.single_left_injective one_ne_zero (hι e)
    omega
  have hinv : ∀ {n : ℕ} (π : Equiv.Perm (Fin (n + 1))), ∃ W, permT U π * W = 1 := fun π => by
    obtain ⟨v, hv⟩ := isUnit_permT U π
    exact ⟨_, by rw [← hv, Units.mul_inv]⟩
  obtain ⟨Y₀, hY₀⟩ := hinv β
  obtain ⟨Y₀', hY₀'⟩ := hinv β'
  obtain ⟨Z₀, hZ₀⟩ := hinv κ
  -- the law at the generic parameter
  have hgen : youngElt U P Q β Y₀ *
        (permT U κ * incl _ _ (m + 1).le_succ (youngElt U P' Q' β' Y₀') * Z₀) *
        youngElt U P Q β Y₀ =
      ((((U⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ (∑ c ∈ P'.shape.cells, c.1) *
          ∏ c ∈ P'.shape.cells, qnum U (P'.shape.hookLength c : ℤ)) *
        (((U⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ (∑ c ∈ P.shape.cells, c.1) *
          ∏ c ∈ P.shape.cells, qnum U (P.shape.hookLength c : ℤ))) • youngElt U P Q β Y₀ := by
    apply mapUnit_injective ι hι
    have h := youngElt_mul_conj_mul hP hQ hP' hQ' hβ hβ' hκ hadm hPQ hPQ' (permT_mul_mapUnit ι hY₀)
      (permT_mul_mapUnit ι hY₀') (permT_mul_mapUnit ι hZ₀)
    rw [youngScalar_eq_prod_hookLength hadm hP hQ hPQ hβ (permT_mul_mapUnit ι hY₀),
      youngScalar_eq_prod_hookLength hadm hP' hQ' hPQ' hβ' (permT_mul_mapUnit ι hY₀')] at h
    rw [map_mul, map_mul, map_mul, map_mul, mapUnit_smul, mapUnit_youngElt, mapUnit_incl_succ,
      mapUnit_youngElt, mapUnit_permT, h]
    congr 1
    simp only [map_mul, map_pow, map_prod, map_qnum_natCast]
    rfl
  -- specialization
  let g : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) t
  have hUt : Units.map (g : LaurentPolynomial ℤ →* R) U = t := Units.ext (by simp [g, U])
  clear_value g
  subst hUt
  have h := congrArg (mapUnit g U (m + 1 + 1)) hgen
  rw [map_mul, map_mul, map_mul, map_mul, mapUnit_smul, mapUnit_youngElt, mapUnit_incl_succ,
    mapUnit_youngElt, mapUnit_permT,
    (isUnit_permT _ β).mul_left_cancel ((permT_mul_mapUnit g hY₀).trans hY.symm),
    (isUnit_permT _ β').mul_left_cancel ((permT_mul_mapUnit g hY₀').trans hY'.symm),
    (isUnit_permT _ κ).mul_left_cancel ((permT_mul_mapUnit g hZ₀).trans hZ.symm)] at h
  rw [h]
  congr 1
  simp only [map_mul, map_pow, map_prod, map_qnum_natCast]
  rfl

end Nested

end ContentRep

end HeckeAlgebraB
