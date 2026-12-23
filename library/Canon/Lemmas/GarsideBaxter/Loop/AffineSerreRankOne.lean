/-
The Serre relation of e_0 with e_1 in rank one.
-/
import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# The Serre relation of `e_0` with `e_i` when `θ = α_i`

When the highest root is simple, `e_0 = x⁻_{i,1} k_i⁻¹`, and the cubic Serre relation of `e_0` with
`e_i` follows from three twisted commutators: they are a multiple of `h_{i,1}`, of
`x⁻_{i,2} k_i⁻¹`, and zero by the quadratic relation of the two currents.

## Main statements

* `GarsideBaxter.Borel.qSerre_eZero_x_of_highestRoot_eq_single`.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter

/-- Three twisted commutators with `X K'` vanish under the rank one relations. -/
theorem twAd_eq_zero_of_rankOne {A : Type*} [Ring A] [Algebra ℂ A] {v : ℂˣ} {c : ℂ}
    {E X Y H K' : A} (hE : K' * E = ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) • (E * K'))
    (hX : K' * X = ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (X * K'))
    (hY : K' * Y = ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (Y * K'))
    (hHK : K' * H = H * K') {K : A} (hKK : K * K' = 1)
    (hEX : E * X - X * E = K * H) (hHX : H * X - X * H = c • Y)
    (hYX : Y * X = ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) • (X * Y)) :
    twAd (X * K') (serreTwists ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) ((v ^ (2 : ℤ) : ℂˣ) : ℂ) 3) E = 0 := by
  set a := ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) with ha
  set b := ((v ^ (2 : ℤ) : ℂˣ) : ℂ) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, ← zpow_add]
    norm_num
  have hKH : K * H * K' = H := by rw [mul_assoc, ← hHK, ← mul_assoc, hKK, one_mul]
  have h1 : X * K' * E - a • (E * (X * K')) = (-a) • H := by
    rw [mul_assoc X, hE, mul_smul_comm, ← mul_assoc X, ← mul_assoc E, ← smul_sub, ← sub_mul,
      ← neg_sub, hEX, neg_mul, hKH, smul_neg, neg_smul]
  have h2 : X * K' * ((-a) • H) - (-a) • H * (X * K') = (a * c) • (Y * K') := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_assoc X, hHK, ← mul_assoc X, ← mul_assoc H,
      ← sub_mul, ← neg_sub, hHX, neg_mul, smul_mul_assoc, smul_neg, smul_smul, neg_mul, neg_smul,
      neg_neg]
  have h3 : X * K' * (Y * K') - b • (Y * K' * (X * K')) = 0 := by
    have e1 : X * K' * (Y * K') = b • (X * Y * (K' * K')) := by
      rw [show X * K' * (Y * K') = X * (K' * Y) * K' by simp only [mul_assoc], hY, mul_smul_comm,
        smul_mul_assoc]
      simp only [mul_assoc]
    have e2 : Y * K' * (X * K') = X * Y * (K' * K') := by
      rw [show Y * K' * (X * K') = Y * (K' * X) * K' by simp only [mul_assoc], hX, mul_smul_comm,
        smul_mul_assoc, show Y * (X * K') * K' = Y * X * (K' * K') by simp only [mul_assoc], hYX,
        smul_mul_assoc, smul_smul, mul_comm b, hab, one_smul]
    rw [e1, e2, sub_self]
  simp only [serreTwists, twAd_cons, twAd_nil, pow_zero, mul_one, pow_one, hab, one_smul, h1]
  rw [h2, show a * b ^ 2 = b by rw [sq, ← mul_assoc, hab, one_mul], mul_smul_comm, smul_mul_assoc,
    smul_comm b, ← smul_sub, h3, smul_zero]

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] in
/-- A path whose weight is a simple root is empty. -/
theorem path_eq_nil {l : List I} {j i : I} (h : pathSum l j = Pi.single i 1) :
    l = [] ∧ j = i := by
  have hj : j = i := by
    by_contra hne
    have := congrFun h j
    simp [pathSum, hne] at this
    omega
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, hj⟩
  subst hj
  have hc := List.count_pos_iff.2 hx
  have := congrFun h x
  rcases eq_or_ne x j with rfl | hne
  · simp [pathSum] at this; omega
  · simp [pathSum, hne] at this; omega

/-- **The Serre relation of `e_0` with `e_i`** when the highest root is `α_i`. -/
theorem qSerre_eZero_x_of_highestRoot_eq_single (hq : ¬ IsOfFinOrder q) {l : List I} {j i : I}
    (hpath : IsHighestRootPath C l j) (hth : C.highestRoot = Pi.single i 1) :
    qSerre ℂ (qPow C q i) 3 (toLoop C q (eZero C q l j))
      (toLoop C q (QuantumAffine.x C q 1 i 0)) = 0 := by
  obtain ⟨rfl, rfl⟩ := path_eq_nil (hpath.2.trans hth)
  set π := toLoop C q
  set v := qPow C q j
  have hv : (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_not_isOfFinOrder (fun h : IsOfFinOrder v =>
      hq (IsOfFinOrder.of_pow h (C.d_pos j).ne'))
  have hk : π (kTheta C q [] j (-1)) = π (QuantumAffine.k C q (-1) j) := by
    congr 1
    rw [kTheta, show (Finsupp.equivFunOnFinite.symm fun a => ((-1 : ℤˣ) : ℤ) * pathSum [] j a) =
      Finsupp.single j (-1) from Finsupp.ext fun a => by
        rcases eq_or_ne j a with rfl | hne <;> simp [pathSum, *, eq_comm], kMonomial_single,
      zpow_neg_one]
    rfl
  rw [eZero, map_mul, hk, List.foldr_nil, qSerre_eq_twAd,
    show v ^ (1 - ((3 : ℕ) : ℤ)) = v ^ (-2 : ℤ) from by norm_num]
  have hKK : π (QuantumAffine.k C q 1 j) * π (QuantumAffine.k C q (-1) j) = 1 := by
    rw [← map_mul, k_mul_k_neg, map_one]
  have hK'K : π (QuantumAffine.k C q (-1) j) * π (QuantumAffine.k C q 1 j) = 1 := by
    rw [← map_mul, show QuantumAffine.k C q (-1) j * QuantumAffine.k C q 1 j = 1 by
      simpa using k_mul_k_neg (C := C) (q := q) (-1) j, map_one]
  have hconj : ∀ (s : ℤˣ) (r : ℤ), π (QuantumAffine.k C q (-1) j) * π (x C q s j r) =
      ((v ^ (-((s : ℤ) * 2)) : ℂˣ) : ℂ) •
        (π (x C q s j r) * π (QuantumAffine.k C q (-1) j)) := by
    intro s r
    have h := congrArg
      (fun y => π (QuantumAffine.k C q (-1) j) * y * π (QuantumAffine.k C q (-1) j))
      (congrArg π (k_mul_x (C := C) (q := q) s j j r))
    simp only [map_mul, map_smul, C.cartan_diag] at h
    rw [← mul_assoc (π (QuantumAffine.k C q (-1) j)) (π (QuantumAffine.k C q 1 j)), hK'K, one_mul,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc _ (π (QuantumAffine.k C q 1 j)), hKK,
      mul_one] at h
    rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul]
  refine twAd_eq_zero_of_rankOne (K := π (QuantumAffine.k C q 1 j))
    (H := π (h C q j ⟨1, one_ne_zero⟩)) (Y := π (x C q (-1) j 2))
    (c := -qInt v (C.cartan j j)) ?_ ?_ ?_ ?_ hKK ?_ ?_ ?_
  · simpa using hconj 1 0
  · simpa using hconj (-1) 1
  · simpa using hconj (-1) 2
  · have hc := congrArg
      (fun y => π (QuantumAffine.k C q (-1) j) * y * π (QuantumAffine.k C q (-1) j))
      (congrArg π (k_mul_h_comm (C := C) (q := q) j j ⟨1, one_ne_zero⟩))
    simp only [map_mul] at hc
    rw [← mul_assoc (π (QuantumAffine.k C q (-1) j)) (π (QuantumAffine.k C q 1 j)), hK'K, one_mul,
      ← mul_assoc, mul_assoc _ (π (QuantumAffine.k C q 1 j)), hKK, mul_one] at hc
    exact hc.symm
  · have hx := map_x_commutator (π := π) toLoop_cHalf j 0 1
    have hp : phi C q 1 j 1 = _ := phi_units (C := C) (q := q) 1 j
    rw [show (0 : ℤ) + 1 = 1 by rfl, phi_eq_zero (s := -1) j (n := 1) (by norm_num), map_zero,
      sub_zero, show phi C q 1 j 1 = phi C q 1 j ((1 : ℤˣ) : ℤ) from rfl, phi_units, map_mul,
      map_smul, mul_smul_comm, smul_smul] at hx
    refine hx.trans ?_
    rw [show (((1 : ℤˣ) : ℤ) : ℂ) = 1 by simp, one_mul, inv_mul_cancel₀ hv, one_smul]
    rfl
  · refine (map_h_commutator_x (π := π) toLoop_cHalf (-1) j j ⟨1, one_ne_zero⟩ 1).trans ?_
    norm_num
    rfl
  · simpa using map_x_mul_x_succ (π := π) (-1) j 1

end Borel

end GarsideBaxter
