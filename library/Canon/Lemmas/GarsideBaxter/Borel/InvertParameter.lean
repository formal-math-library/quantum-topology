import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Algebra.Opposite

/-!
# Inverting the parameter

For `q q' = 1` there is an anti-isomorphism from the quantum loop algebra at `q` to the one at `q'`
that fixes every `x^±_{i,r}`, `k_i^{±1}` and `φ^±_{i,n}`.  It maps the Borel algebra onto the Borel
algebra, as it takes Beck's element of the node `0` to a multiple of itself.

## Main definitions

* `GarsideBaxter.Borel.invertLoop`: the anti-isomorphism of the loop algebras.
* `GarsideBaxter.Borel.invertBorel`: the anti-isomorphism of the Borel algebras.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine MulOpposite

namespace Borel

section Opposite

variable {A : Type*} [Ring A]

/-- A power of a series over the opposite ring has the opposite coefficients. -/
theorem coeff_mk_op_pow (a : ℕ → A) (l n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk fun m => op (a m)) ^ l) =
      op (PowerSeries.coeff n (PowerSeries.mk a ^ l)) := by
  induction l generalizing n with
  | zero => rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  | succ l ih =>
    rw [pow_succ, pow_succ' (PowerSeries.mk a), PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap, Finset.op_sum]
    exact Finset.sum_congr rfl fun p _ => by simp [ih, op_mul]

/-- The exponential coefficients in the opposite algebra are the opposite ones. -/
theorem expCoeff_op [Algebra ℂ A] (a : ℕ → A) (n : ℕ) :
    expCoeff (fun m => op (a m)) n = op (expCoeff a n) := by
  simp only [expCoeff, Finset.op_sum, op_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [← coeff_mk_op_pow]
  congr 3
  funext m
  split_ifs <;> simp

/-- The signed sum over the orders of a sequence with one element inserted vanishes in the
opposite algebra when it does in the algebra, if the weights are symmetric up to a sign. -/
theorem sum_perm_op_eq_zero [Algebra ℂ A] {m : ℕ} (c : ℕ → ℂ) {ε : ℂ}
    (hc : ∀ t ≤ m, c (m - t) = ε * c t) (Y : Fin m → A) (z : A)
    (h : ∑ π : Equiv.Perm (Fin m), ∑ t ∈ Finset.range (m + 1),
      c t • (((List.ofFn fun p => Y (π p)).take t).prod * z *
        ((List.ofFn fun p => Y (π p)).drop t).prod) = 0) :
    ∑ π : Equiv.Perm (Fin m), ∑ t ∈ Finset.range (m + 1),
      c t • (((List.ofFn fun p => op (Y (π p))).take t).prod * op z *
        ((List.ofFn fun p => op (Y (π p))).drop t).prod) = 0 := by
  have hprod : ∀ L : List A, (L.map op).prod = op L.reverse.prod := fun L => by
    rw [op_list_prod, List.map_reverse, List.reverse_reverse]
  rw [← Equiv.sum_comp (Equiv.mulRight Fin.revPerm)] at h
  have hsum := congrArg (fun a => op (ε • a)) h
  simp only [smul_zero, op_zero] at hsum
  rw [← hsum, Finset.smul_sum, Finset.op_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.smul_sum, Finset.op_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ m := Finset.mem_range_succ_iff.1 ht
  have hrev : (List.ofFn fun p => Y ((Equiv.mulRight Fin.revPerm π) p)) =
      (List.ofFn fun p => Y (π p)).reverse := by
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Equiv.coe_mulRight,
      Equiv.Perm.mul_apply, Fin.revPerm_apply]
    congr 2
    ext
    simp only [Fin.val_rev]
    omega
  rw [show m + 1 - 1 - t = m - t by omega, hc t ht', smul_smul, op_smul, hrev,
    List.take_reverse, List.drop_reverse, List.length_ofFn]
  rw [show (List.ofFn fun p => op (Y (π p))) = (List.ofFn fun p => Y (π p)).map op by
    rw [List.map_ofFn]; rfl, ← List.map_take, ← List.map_drop, hprod, hprod, ← op_mul, ← op_mul,
    ← mul_assoc]

end Opposite

/-- What commutes with the coefficients of a series commutes with those of its powers. -/
theorem commute_coeff_pow {B : Type*} [Ring B] {b : B} {f : PowerSeries B}
    (h : ∀ m, Commute b (PowerSeries.coeff m f)) (l n : ℕ) :
    Commute b (PowerSeries.coeff n (f ^ l)) := by
  rw [Commute, SemiconjBy, ← PowerSeries.coeff_C_mul, ← PowerSeries.coeff_mul_C]
  refine congrArg _ ((Commute.pow_right (PowerSeries.ext fun m => ?_) l).eq)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
  exact h m

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- Inverting the parameter inverts `q_i`. -/
theorem qPow_eq_inv {q q' : ℂˣ} (hqq : q * q' = 1) (i : I) : qPow C q' i = (qPow C q i)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [qPow, qPow, ← mul_pow, hqq, one_pow])).symm

variable (q' : ℂˣ)

/-- The values on the generators of the anti-isomorphism that inverts the parameter. -/
noncomputable def invertGen : Gen I → (QuantumLoop C q')ᵐᵒᵖ
  | .inl ⟨s, i, r⟩ => op (toLoop C q' (x C q' s i r))
  | .inr (.inl ⟨i, r⟩) => op (-toLoop C q' (h C q' i r))
  | .inr (.inr (.inl ⟨s, i⟩)) => op (toLoop C q' (QuantumAffine.k C q' s i))
  | .inr (.inr (.inr _)) => 1

/-- Inverting the parameter: the image of `x^±_(i,r)`. -/
@[simp]
theorem lift_invertGen_freeX (s : ℤˣ) (i : I) (r : ℤ) :
    FreeAlgebra.lift ℂ (invertGen C q') (freeX s i r) = op (toLoop C q' (x C q' s i r)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Inverting the parameter: the image of `h_(i,r)`. -/
@[simp]
theorem lift_invertGen_freeH (i : I) (r : {r : ℤ // r ≠ 0}) :
    FreeAlgebra.lift ℂ (invertGen C q') (freeH i r) = op (-toLoop C q' (h C q' i r)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Inverting the parameter: the image of `k_i^±`. -/
@[simp]
theorem lift_invertGen_freeK (s : ℤˣ) (i : I) :
    FreeAlgebra.lift ℂ (invertGen C q') (freeK s i) = op (toLoop C q' (QuantumAffine.k C q' s i)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Inverting the parameter: the image of `C^±`. -/
@[simp]
theorem lift_invertGen_freeC (s : ℤˣ) :
    FreeAlgebra.lift ℂ (invertGen C q') (freeC (I := I) s) = 1 :=
  FreeAlgebra.lift_ι_apply _ _

/-- Inverting the parameter: the image of a power of `C`. -/
@[simp]
theorem lift_invertGen_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (invertGen C q') (freeCPow (I := I) n) = 1 := by
  unfold freeCPow
  split <;> rw [map_pow, lift_invertGen_freeC, one_pow]

variable {C q q'}

/-- The map fixes the elements `φ`. -/
theorem lift_invertGen_freePhi (hqq : q * q' = 1) (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (invertGen C q') (freePhi C q s i n) =
      op (toLoop C q' (phi C q' s i n)) := by
  unfold phi freePhi
  split_ifs
  · have ha : ∀ m : ℕ, FreeAlgebra.lift ℂ (invertGen C q') (if hm : m = 0 then 0 else
        (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
          freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩) =
        op (toLoop C q' (mk C q' (if hm : m = 0 then 0 else
          (((s : ℤ) : ℂ) * ((qPow C q' i : ℂ) - ((qPow C q' i)⁻¹ : ℂˣ))) •
            freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩))) := fun m => by
      split_ifs with hm
      · simp
      · rw [map_smul, map_smul, map_smul, lift_invertGen_freeH, op_smul, qPow_eq_inv C hqq,
          inv_inv, ← neg_sub (qPow C q i : ℂ), mul_neg, neg_smul, op_neg, smul_neg]
        rfl
    rw [map_mul, map_mul, map_mul, op_mul, lift_invertGen_freeK, map_expCoeff, map_expCoeff,
      map_expCoeff, ← expCoeff_op]
    simp only [ha]
    refine Commute.eq ?_
    rw [expCoeff]
    refine Commute.sum_right _ _ _ fun l _ => Commute.smul_right (commute_coeff_pow ?_ l _) _
    intro m
    rw [PowerSeries.coeff_mk]
    split_ifs with hm
    · exact Commute.zero_right _
    · rw [map_smul, map_smul, op_smul]
      exact (Commute.op
        ((commute_k_of_commute (k_mul_h_comm i i _) s).map (toLoop C q'))).smul_right _
  · simp

/-- A word of currents under a map of algebras. -/
theorem map_freeX_prod {B : Type*} [Semiring B] [Algebra ℂ B] (f : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] B)
    {m : ℕ} (F : Fin m → FreeAlgebra ℂ (Gen I)) (z : FreeAlgebra ℂ (Gen I)) (t : ℕ) :
    f (((List.ofFn F).take t).prod * z * ((List.ofFn F).drop t).prod) =
      ((List.ofFn fun p => f (F p)).take t).prod * f z *
        ((List.ofFn fun p => f (F p)).drop t).prod := by
  rw [map_mul, map_mul, map_list_prod, map_list_prod, List.map_take, List.map_drop, List.map_ofFn]
  rfl

/-- The map respects the Drinfeld–Serre relations. -/
theorem lift_invertGen_freeSerre (hqq : q * q' = 1) (s : ℤˣ) {i j : I} {m : ℕ} (r : Fin m → ℤ)
    (l : ℤ) (hm : m = C.serreExp i j) (hij : i ≠ j) :
    FreeAlgebra.lift ℂ (invertGen C q') (freeSerre C q s i j r l) = 0 := by
  subst hm
  have e := congrArg (toLoop C q') (mk_eq_of_rel (C := C) (q := q')
    (u := freeSerre C q' s i j r l) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, r, l, hij, rfl, rfl⟩))
  rw [map_zero, map_zero, ← AlgHom.comp_apply, freeSerre] at e
  simp only [map_sum, map_smul, map_freeX_prod, qPow_eq_inv C hqq, qBinomial_inv] at e
  simp only [freeSerre, map_sum, map_smul, map_freeX_prod, lift_invertGen_freeX]
  refine sum_perm_op_eq_zero
    (fun t => (-1 : ℂ) ^ t * qBinomial (qPow C q i) (C.serreExp i j) t)
    (ε := (-1) ^ C.serreExp i j) (fun t ht => ?_)
    (fun p => toLoop C q' (x C q' s i (r p))) (toLoop C q' (x C q' s j l)) e
  have hsign : (-1 : ℂ) ^ C.serreExp i j * (-1) ^ t = (-1) ^ (C.serreExp i j - t) := by
    rw [← Nat.sub_add_cancel ht, pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
      mul_one, Nat.add_sub_cancel]
  rw [qBinomial_symm (qPow C q i) ht, ← mul_assoc, hsign]

/-- The values on the generators respect the relations of the quantum affine algebra. -/
theorem lift_invertGen_rel (hqq : q * q' = 1) {u v : FreeAlgebra ℂ (Gen I)} (hrel : Rel C q u v) :
    FreeAlgebra.lift ℂ (invertGen C q') u = FreeAlgebra.lift ℂ (invertGen C q') v := by
  have hπ := toLoop_cHalf (C := C) (q := q')
  have hp := qPow_eq_inv C hqq
  rcases hrel with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp
  · simp
  · rw [map_mul, map_one, lift_invertGen_freeK, lift_invertGen_freeK, ← op_mul, ← map_mul]
    rw [show QuantumAffine.k C q' (-s) i * QuantumAffine.k C q' s i = 1 by
      simpa using k_mul_k_neg (C := C) (q := q') (-s) i, map_one, op_one]
  · simp only [map_mul, lift_invertGen_freeK, ← op_mul]
    rw [← map_mul, ← map_mul, k_mul_k_comm]
  · simp only [map_mul, lift_invertGen_freeK, lift_invertGen_freeH, ← op_mul]
    rw [neg_mul, mul_neg, ← map_mul, ← map_mul, k_mul_h_comm]
  · simp only [map_smul, map_mul, lift_invertGen_freeK, lift_invertGen_freeX, ← op_mul, ← op_smul]
    rw [← map_mul, ← map_mul, k_mul_x, ← map_smul, hp, inv_zpow, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  · have hc : toLoop C q' (h C q' i r) * toLoop C q' (h C q' j t) =
        toLoop C q' (h C q' j t) * toLoop C q' (h C q' i r) := by
      refine sub_eq_zero.1 ?_
      have e := congrArg (toLoop C q') (mk_eq_of_rel (C := C) (q := q')
        (u := freeH i r * freeH j t - freeH j t * freeH i r) (v := _)
        (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, t, rfl, rfl⟩))
      rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul] at e
      rw [h, h, e]
      split_ifs
      · rw [map_smul, map_smul, map_sub, map_sub]
        change _ • (toLoop C q' (cHalfPow C q' _) - toLoop C q' (cHalfPow C q' _)) = 0
        rw [map_cHalfPow hπ, map_cHalfPow hπ, sub_self, smul_zero]
      · rw [map_zero, map_zero]
    rw [map_sub, map_mul, map_mul, lift_invertGen_freeH, lift_invertGen_freeH, ← op_mul, ← op_mul,
      neg_mul_neg, neg_mul_neg, hc, sub_self]
    split_ifs
    · rw [map_smul, map_sub, lift_invertGen_freeCPow, lift_invertGen_freeCPow, sub_self, smul_zero]
    · rw [map_zero]
  · simp only [map_sub, map_smul, map_mul, lift_invertGen_freeX, lift_invertGen_freeH,
      lift_invertGen_freeCPow, one_mul, ← op_mul, ← op_sub, ← op_smul]
    rw [mul_neg, neg_mul, neg_sub_neg, map_h_commutator_x hπ, hp, qInt_inv]
  · have e := congrArg (toLoop C q') (mk_eq_of_rel (C := C) (q := q')
      (u := freeX s i (r + 1) * freeX s j l -
        ((qPow C q' i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
      (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨s, i, j, r, l, rfl, rfl⟩))
    rw [hp, inv_zpow] at e
    simp only [map_sub, map_smul, map_mul] at e
    simp only [map_sub, map_smul, map_mul, lift_invertGen_freeX, ← op_mul, ← op_sub, ← op_smul]
    refine congrArg op ?_
    generalize qPow C q i ^ ((s : ℤ) * C.cartan i j) = c at e ⊢
    apply smul_right_injective _ (c⁻¹ : ℂˣ).ne_zero
    simp only [x, smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    linear_combination (norm := module) -e
  · simp only [map_sub, map_smul, map_mul, lift_invertGen_freeX, lift_invertGen_freeCPow, one_mul,
      lift_invertGen_freePhi hqq, ← op_mul, ← op_sub, ← op_smul]
    rw [← neg_sub, map_x_commutator hπ, hp, inv_inv, ← neg_smul, neg_inv, neg_sub]
  · rw [map_sub, map_zero, map_mul, map_mul, lift_invertGen_freeX, lift_invertGen_freeX, ← op_mul,
      ← op_mul, ← map_mul, ← map_mul, x_mul_x_of_ne hij, sub_self]
  · rw [map_zero, lift_invertGen_freeSerre hqq s r l rfl hij]

/-- The anti-homomorphism from the loop algebra at `q` to the one at the inverted parameter `q'`
that fixes the `x^±_{i,r}` and `k_i^{±1}`. -/
noncomputable def invertLoop (hqq : q * q' = 1) :
    QuantumLoop C q →ₐ[ℂ] (QuantumLoop C q')ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℂ ⟨QuantumAffine.lift (invertGen C q') fun _ _ => lift_invertGen_rel hqq, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one, cHalf, lift_mk, lift_invertGen_freeC]⟩

/-- The map on the image of a word. -/
theorem invertLoop_mk (hqq : q * q' = 1) (u : FreeAlgebra ℂ (Gen I)) :
    invertLoop hqq (toLoop C q (mk C q u)) = FreeAlgebra.lift ℂ (invertGen C q') u := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (lift_mk _ _ u)

/-- The map fixes the currents. -/
@[simp]
theorem invertLoop_x (hqq : q * q' = 1) (s : ℤˣ) (i : I) (r : ℤ) :
    invertLoop hqq (toLoop C q (x C q s i r)) = op (toLoop C q' (x C q' s i r)) := by
  rw [x, invertLoop_mk, lift_invertGen_freeX]

/-- The map fixes the `k_i^{±1}`. -/
@[simp]
theorem invertLoop_k (hqq : q * q' = 1) (s : ℤˣ) (i : I) :
    invertLoop hqq (toLoop C q (QuantumAffine.k C q s i)) =
      op (toLoop C q' (QuantumAffine.k C q' s i)) := by
  rw [QuantumAffine.k, invertLoop_mk, lift_invertGen_freeK]

/-- The map fixes the `φ^±_{i,n}`. -/
@[simp]
theorem invertLoop_phi (hqq : q * q' = 1) (s : ℤˣ) (i : I) (n : ℤ) :
    invertLoop hqq (toLoop C q (phi C q s i n)) = op (toLoop C q' (phi C q' s i n)) := by
  rw [phi, invertLoop_mk, lift_invertGen_freePhi hqq]

/-- The map negates the `h_{i,r}`. -/
@[simp]
theorem invertLoop_h (hqq : q * q' = 1) (i : I) (r : {r : ℤ // r ≠ 0}) :
    invertLoop hqq (toLoop C q (h C q i r)) = op (-toLoop C q' (h C q' i r)) := by
  rw [h, invertLoop_mk, lift_invertGen_freeH]

/-- Inverting twice gives back every element. -/
theorem invertLoop_invertLoop (hqq : q * q' = 1) (hqq' : q' * q = 1) (a : QuantumLoop C q) :
    unop (invertLoop hqq' (unop (invertLoop hqq a))) = a := by
  let f : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
    (AlgEquiv.opOp ℂ (QuantumLoop C q)).symm.toAlgHom.comp
      ((AlgHom.op (invertLoop hqq')).comp (invertLoop hqq))
  suffices f = AlgHom.id ℂ _ from DFunLike.congr_fun this a
  refine RingQuot.ringQuot_ext' _ _ _ (algHom_ext fun g => ?_)
  change unop (invertLoop hqq' (unop (invertLoop hqq (toLoop C q (mk C q _))))) =
    toLoop C q (mk C q _)
  rw [invertLoop_mk, FreeAlgebra.lift_ι_apply]
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · exact congrArg unop (invertLoop_x hqq' s i r)
  · rw [invertGen, unop_op, map_neg, invertLoop_h hqq']
    exact congrArg unop (neg_neg _)
  · exact congrArg unop (invertLoop_k hqq' s i)
  · rw [invertGen, unop_one, map_one, unop_one]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (toLoop_cHalf (C := C) (q := q)).symm
    · have h := map_cHalfPow (toLoop_cHalf (C := C) (q := q)) (-1)
      exact (by simpa [cHalfPow, freeCPow, freeC] using h.symm)

/-- A map that intertwines units intertwines their powers. -/
theorem zpow_of_op {A B : Type*} [Ring A] [Ring B] (f : A →+* Bᵐᵒᵖ) {u : Aˣ} {v : Bˣ}
    (h : f u = op (v : B)) (n : ℤ) : f ((u ^ n : Aˣ) : A) = op ((v ^ n : Bˣ) : B) := by
  have hu : Units.map (f : A →* Bᵐᵒᵖ) u = Units.opEquiv.symm (op v) := Units.ext h
  have := congrArg (fun w : Bᵐᵒᵖˣ => (w : Bᵐᵒᵖ)) (show Units.map (f : A →* Bᵐᵒᵖ) (u ^ n) =
    Units.opEquiv.symm (op (v ^ n)) by rw [map_zpow, hu, op_zpow, map_zpow])
  exact this

/-- The map fixes the monomials in the `k_i`. -/
theorem invertLoop_kMonomial (hqq : q * q' = 1) (μ : I →₀ ℤ) :
    invertLoop hqq (toLoop C q (kMonomial C q μ : (QuantumAffine C q)ˣ)) =
      op (toLoop C q' (kMonomial C q' μ : (QuantumAffine C q')ˣ)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    rw [kMonomial_add, Units.val_mul, map_mul, map_mul, hμ, hν, ← op_mul, ← map_mul,
      ← Units.val_mul, ← kMonomial_add, add_comm ν μ, kMonomial_add]
  | single i n =>
    rw [kMonomial_single, kMonomial_single]
    have h := zpow_of_op (u := Units.map (toLoop C q : QuantumAffine C q →* QuantumLoop C q)
      (kUnit C q i)) (v := Units.map (toLoop C q' : QuantumAffine C q' →* QuantumLoop C q')
      (kUnit C q' i)) (invertLoop hqq).toRingHom (invertLoop_k hqq 1 i) n
    rw [← map_zpow, ← map_zpow] at h
    exact h

/-- A monomial in the `k_i` commutes up to a scalar with what every `k_i` commutes with up to a
scalar. -/
theorem kMonomial_mul_of_weight {a : QuantumAffine C q} {c : I → ℂˣ}
    (ha : ∀ i, QuantumAffine.k C q 1 i * a = (c i : ℂ) • (a * QuantumAffine.k C q 1 i))
    (μ : I →₀ ℤ) :
    ∃ d : ℂˣ, (kMonomial C q μ : QuantumAffine C q) * a =
      (d : ℂ) • (a * (kMonomial C q μ : QuantumAffine C q)) := by
  induction μ using Finsupp.induction_linear with
  | zero => exact ⟨1, by simp⟩
  | add μ ν hμ hν =>
    obtain ⟨d, hd⟩ := hμ
    obtain ⟨d', hd'⟩ := hν
    exact ⟨d * d', by rw [kMonomial_add, Units.val_mul, mul_assoc, hd', mul_smul_comm, ← mul_assoc,
      hd, smul_mul_assoc, smul_smul, mul_assoc, mul_comm (d' : ℂ), Units.val_mul]⟩
  | single i n =>
    exact ⟨c i ^ n, by rw [kMonomial_single]; exact units_zpow_mul (ha i) n⟩

section Borel

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The map takes an iterated bracket of the currents of one sign to a multiple of the same bracket,
which every `k_i` commutes with up to a scalar. -/
theorem invertLoop_wOperator_foldr (hqq : q * q' = 1) (s : ℤˣ) (j : I) (r : ℤ) (l : List I) :
    ∃ (c : I → ℂˣ) (d : ℂˣ),
      (∀ i, QuantumAffine.k C q' 1 i * l.foldr (wOperator C q' s) (x C q' s j r) =
        (c i : ℂ) • (l.foldr (wOperator C q' s) (x C q' s j r) * QuantumAffine.k C q' 1 i)) ∧
      invertLoop hqq (toLoop C q (l.foldr (wOperator C q s) (x C q s j r))) =
        op ((d : ℂ) • toLoop C q' (l.foldr (wOperator C q' s) (x C q' s j r))) := by
  induction l with
  | nil => exact ⟨_, 1, fun i => k_mul_x s i j r, by simp⟩
  | cons m l ih =>
    obtain ⟨c, d, hc, hd⟩ := ih
    simp only [List.foldr_cons]
    generalize l.foldr (wOperator C q' s) (x C q' s j r) = a at hc hd
    generalize l.foldr (wOperator C q s) (x C q s j r) = b at hd
    set g : I → ℂˣ := fun i => qPow C q' i ^ ((s : ℤ) * C.cartan i m)
    have hxa : ∀ i, QuantumAffine.k C q' 1 i * (x C q' s m 0 * a) =
        ((g i * c i : ℂˣ) : ℂ) • (x C q' s m 0 * a * QuantumAffine.k C q' 1 i) := fun i => by
      rw [← mul_assoc, k_mul_x, smul_mul_assoc, mul_assoc, hc, mul_smul_comm, smul_smul,
        ← mul_assoc, Units.val_mul]
    have hkm : ∀ t : ℤˣ, QuantumAffine.k C q' t m * a * QuantumAffine.k C q' (-t) m =
        ((c m ^ (t : ℤ) : ℂˣ) : ℂ) • a := fun t => by
      obtain rfl | rfl := Int.units_eq_one_or t
      · rw [hc, smul_mul_assoc, mul_assoc, k_mul_k_neg, mul_one, Units.val_one, zpow_one]
      · rw [neg_neg, mul_assoc, show a * QuantumAffine.k C q' 1 m =
          (((c m)⁻¹ : ℂˣ) : ℂ) • (QuantumAffine.k C q' 1 m * a) by
            rw [hc, smul_smul, Units.inv_mul, one_smul], mul_smul_comm, ← mul_assoc,
          show QuantumAffine.k C q' (-1) m * QuantumAffine.k C q' 1 m = 1 by
            simpa using k_mul_k_neg (C := C) (q := q') (-1) m, one_mul, Units.val_neg,
          Units.val_one, zpow_neg_one]
    have hw : wOperator C q' s m a =
        x C q' s m 0 * a - ((c m ^ (s : ℤ) : ℂˣ) : ℂ) • (a * x C q' s m 0) := by
      rw [wOperator, hkm, smul_mul_assoc]
    refine ⟨fun i => g i * c i, -(d * (c m ^ (s : ℤ))⁻¹), fun i => ?_, ?_⟩
    · have hax : QuantumAffine.k C q' 1 i * (a * x C q' s m 0) =
          ((g i * c i : ℂˣ) : ℂ) • (a * x C q' s m 0 * QuantumAffine.k C q' 1 i) := by
        rw [← mul_assoc, hc, smul_mul_assoc, mul_assoc a, k_mul_x, mul_smul_comm, smul_smul,
          ← mul_assoc, Units.val_mul, mul_comm]
      rw [hw, mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, hxa, hax, smul_sub, smul_smul,
        smul_smul, mul_comm ((c m ^ (s : ℤ) : ℂˣ) : ℂ)]
    · have hka : toLoop C q' (QuantumAffine.k C q' (-s) m) * toLoop C q' a *
          toLoop C q' (QuantumAffine.k C q' s m) =
            (((c m ^ (s : ℤ))⁻¹ : ℂˣ) : ℂ) • toLoop C q' a := by
        rw [← map_mul, ← map_mul, ← zpow_neg, ← Units.val_neg, ← map_smul, ← hkm, neg_neg]
      rw [hw]
      simp only [wOperator, map_sub, map_mul, map_smul, hd, invertLoop_x, invertLoop_k, ← op_mul,
        ← op_sub]
      refine congrArg op ?_
      simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      rw [mul_assoc (toLoop C q' (x C q' s m 0)) (toLoop C q' (QuantumAffine.k C q' (-s) m)),
        mul_assoc (toLoop C q' (x C q' s m 0)), hka, mul_smul_comm]
      match_scalars <;> field_simp

/-- The map takes Beck's element of the node `0` to a multiple of itself. -/
theorem invertLoop_eZero (hqq : q * q' = 1) (l : List I) (j : I) :
    ∃ d : ℂˣ, invertLoop hqq (toLoop C q (eZero C q l j)) =
      op ((d : ℂ) • toLoop C q' (eZero C q' l j)) := by
  obtain ⟨c, d, hc, hd⟩ := invertLoop_wOperator_foldr (C := C) hqq (-1) j 1 l
  obtain ⟨e, he⟩ := kMonomial_mul_of_weight hc
    (Finsupp.equivFunOnFinite.symm fun y => ((-1 : ℤˣ) : ℤ) * pathSum l j y)
  refine ⟨e * d, ?_⟩
  simp only [eZero, kTheta, map_mul, invertLoop_kMonomial, hd, ← op_mul]
  rw [mul_smul_comm, ← map_mul, he, map_smul, map_mul, smul_smul, Units.val_mul,
    mul_comm (d : ℂ)]

/-- The map takes Beck's lowering element of the node `0` to a multiple of itself. -/
theorem invertLoop_fZero (hqq : q * q' = 1) (l : List I) (j : I) :
    ∃ d : ℂˣ, invertLoop hqq (toLoop C q (fZero C q l j)) =
      op ((d : ℂ) • toLoop C q' (fZero C q' l j)) := by
  obtain ⟨c, d, hc, hd⟩ := invertLoop_wOperator_foldr (C := C) hqq 1 j (-1) l
  obtain ⟨e, he⟩ := kMonomial_mul_of_weight hc
    (Finsupp.equivFunOnFinite.symm fun y => ((1 : ℤˣ) : ℤ) * pathSum l j y)
  refine ⟨d * e⁻¹, ?_⟩
  simp only [fZero, kTheta, map_mul, invertLoop_kMonomial, hd, ← op_mul]
  rw [← map_mul, he, map_smul, map_mul, smul_mul_assoc, smul_smul, Units.val_mul, mul_assoc,
    Units.inv_mul, mul_one]

/-- The map takes the Borel algebra into the Borel algebra. -/
theorem unop_invertLoop_mem_borel (hqq : q * q' = 1) {a : QuantumLoop C q} (ha : a ∈ borel C q) :
    unop (invertLoop hqq a) ∈ borel C q' := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, h, rfl⟩
    · rw [invertLoop_k, unop_op]
      exact Algebra.subset_adjoin (Or.inl ⟨s, i, rfl⟩)
    · rw [invertLoop_x, unop_op]
      exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))
    · obtain ⟨d, hd⟩ := invertLoop_eZero (C := C) hqq l j
      rw [hd, unop_op]
      exact Subalgebra.smul_mem _
        (Algebra.subset_adjoin (R := ℂ) (s := borelGenerators C q')
          (Or.inr (Or.inr ⟨l, j, h, rfl⟩))) _
  | algebraMap r =>
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op]
    exact Subalgebra.algebraMap_mem _ r
  | add a b _ _ ha hb => rw [map_add, unop_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul, unop_mul]; exact mul_mem hb ha

/-- The anti-isomorphism of the Borel algebras at the parameters `q` and `q' = q⁻¹`. -/
noncomputable def invertBorel (hqq : q * q' = 1) (hqq' : q' * q = 1) :
    borel C q ≃ₐ[ℂ] (borel C q')ᵐᵒᵖ where
  toFun a := op ⟨_, unop_invertLoop_mem_borel hqq a.2⟩
  invFun a := ⟨_, unop_invertLoop_mem_borel hqq' (unop a).2⟩
  left_inv a := Subtype.ext (invertLoop_invertLoop hqq hqq' _)
  right_inv a := unop_injective (Subtype.ext (invertLoop_invertLoop hqq' hqq _))
  map_mul' a b := unop_injective (Subtype.ext (by simp [unop_mul]))
  map_add' a b := unop_injective (Subtype.ext (by simp))
  commutes' r := unop_injective (Subtype.ext (by simp [MulOpposite.algebraMap_apply]))

/-- The underlying map of `invertBorel`. -/
@[simp]
theorem coe_unop_invertBorel (hqq : q * q' = 1) (hqq' : q' * q = 1) (a : borel C q) :
    ((unop (invertBorel hqq hqq' a) : borel C q') : QuantumLoop C q') =
      unop (invertLoop hqq a) :=
  rfl

end Borel

end Borel

end GarsideBaxter
