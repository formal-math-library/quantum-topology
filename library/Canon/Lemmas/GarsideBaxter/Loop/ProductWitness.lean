/-
A vanishing combination of two products in the adjoint module for a bond of multiplicity three.
-/
import Canon.Lemmas.GarsideBaxter.Borel.AdjointFinite
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction

/-!
# Two proportional products for a bond of multiplicity three

For simple roots `α_a`, `α_b` with `a_ab = -1`, `a_ba = -3` the part of weight `α_a` of the
adjoint module is spanned by `A = x⁺_{a,1} k_a⁻¹` and that of weight `-α_a - 3α_b` by
`(ad f_b)³ x⁻_{a,1}`.  Now `A x⁻_{a,1} - q_a² x⁻_{a,1} A` is a combination of `h_{a,2}` and
`h_{a,1}²`, which `(ad f_b)³` kills, and `ad f_b` kills `A`; so vectors of the two parts commute
up to a scalar.

## Main statements

* `GarsideBaxter.Adjoint.exists_mul_eq_smul_of_triple`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Adjoint

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A]
  [Algebra ℂ A] {π : QuantumAffine C q →ₐ[ℂ] A} (hπ : π (cHalf C q 1) = 1)
  (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hπ

omit [Fintype I] [DecidableEq I] in
/-- The lowering operator takes `h_{a,r}` to a multiple of `x⁻_{b,r}`. -/
theorem adF_h_mode (a b : I) (r : {r : ℤ // r ≠ 0}) : ∃ c : ℂ,
    adF π b (π (h C q a r)) = c • π (x C q (-1) b r) := by
  refine ⟨((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q a) ((r : ℤ) * C.cartan a b), ?_⟩
  have hc : π (k C q (-1) b) * π (h C q a r) * π (k C q 1 b) = π (h C q a r) := by
    rw [← map_mul, ← map_mul, (commute_k_of_commute (k_mul_h_comm b a r) (-1)).eq, mul_assoc,
      show k C q (-1) b * k C q 1 b = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) b,
      mul_one]
  rw [adF_apply, hc, ← neg_sub, map_h_commutator_x hπ, add_zero]
  simp

include hC hq

/-- `ad f_b` takes `x⁻_{b,2}` to a multiple of the square of `x⁻_{b,1}`, and kills the latter. -/
theorem adF_x_two (b : I) : (∃ c : ℂ,
      adF π b (π (x C q (-1) b 2)) = c • (π (x C q (-1) b 1) * π (x C q (-1) b 1))) ∧
    adF π b (π (x C q (-1) b 1) * π (x C q (-1) b 1)) = 0 := by
  have hF := (degreeOne hπ hC hq).F_X b
  refine ⟨⟨((qPow C q b ^ (2 : ℤ) : ℂˣ) : ℂ) - 1, ?_⟩, by rw [adF_mul, hF]; simp⟩
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeX (-1) b (1 + 1) * freeX (-1) b 0 -
      ((qPow C q b ^ (((-1 : ℤˣ) : ℤ) * C.cartan b b) : ℂˣ) : ℂ) •
        (freeX (-1) b 0 * freeX (-1) b (1 + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨-1, b, b, 1, 0, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, C.cartan_diag, Units.val_neg, Units.val_one,
    neg_one_mul, zero_add] at hrel
  simp only [← x.eq_1] at hrel
  rw [show (1 : ℤ) + 1 = 2 by norm_num, zpow_neg] at hrel
  have hy : π (x C q (-1) b 2) ∈ weight π (-Pi.single b 1) := by
    simpa using map_x_mem_weight π (-1) b 2
  rw [adF_apply, k_inv_mul_mul_k π hy b, C.toWeight_neg, Pi.neg_apply,
    ChevalleyTriples.toWeight_single_apply, C.cartan_diag, neg_neg, smul_mul_assoc]
  set z : ℂˣ := qPow C q b ^ (2 : ℤ)
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-(z : ℂ)) • hrel

/-- Three lowerings kill `h_{a,2}` and the square of `h_{a,1}`. -/
theorem pow_adF_h_two_eq_zero (a b : I) :
    (adF π b ^ 3) (π (h C q a ⟨2, two_ne_zero⟩)) = 0 ∧
      (adF π b ^ 3) (π (h C q a ⟨1, one_ne_zero⟩) * π (h C q a ⟨1, one_ne_zero⟩)) = 0 := by
  obtain ⟨⟨c, hc⟩, hsq⟩ := adF_x_two hπ hC hq b
  have hX := (degreeOne hπ hC hq).F_X b
  obtain ⟨d, hd⟩ := adF_h_mode hπ a b ⟨2, two_ne_zero⟩
  refine ⟨?_, ?_⟩
  · rw [pow_succ, pow_succ, pow_one, End.mul_apply, End.mul_apply, hd, map_smul, hc]
    simp [hsq]
  · set H := π (h C q a ⟨1, one_ne_zero⟩)
    set X := π (x C q (-1) b 1)
    obtain ⟨e, he⟩ := adF_h_mode hπ a b ⟨1, one_ne_zero⟩
    have hXw : π (k C q (-1) b) * X * π (k C q 1 b) = ((qPow C q b ^ (2 : ℤ) : ℂˣ) : ℂ) • X := by
      rw [k_inv_mul_mul_k π (μ := -Pi.single b 1) (by simpa using map_x_mem_weight π (-1) b 1) b]
      simp [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
    have hHw : π (k C q (-1) b) * H * π (k C q 1 b) = H := by
      rw [← map_mul, ← map_mul, (commute_k_of_commute (k_mul_h_comm b a _) (-1)).eq, mul_assoc,
        show k C q (-1) b * k C q 1 b = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) b,
        mul_one]
    have h1 : adF π b (H * H) = e • (X * H) + e • (H * X) := by
      rw [adF_mul, hHw, he, smul_mul_assoc, mul_smul_comm]
    have h2 : adF π b (X * H) = (((qPow C q b ^ (2 : ℤ) : ℂˣ) : ℂ) * e) • (X * X) := by
      rw [adF_mul, hX, hXw, he, zero_mul, zero_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h3 : adF π b (H * X) = e • (X * X) := by
      rw [adF_mul, hHw, hX, he, mul_zero, add_zero, smul_mul_assoc]
    rw [pow_succ, pow_succ, pow_one, End.mul_apply, End.mul_apply, h1, map_add, map_smul,
      map_smul, h2, h3]
    simp [hsq]

omit [Fintype I] [DecidableEq I] hC hq in
/-- The commutator of `A = x⁺_{a,1} k_a⁻¹` with `x⁻_{a,1}`, twisted by `q_a²`, in terms of
`h_{a,2}` and the square of `h_{a,1}`. -/
theorem exists_twisted_commutator (a : I) : ∃ c d : ℂ,
    π (x C q 1 a 1) * π (k C q (-1) a) * π (x C q (-1) a 1) =
      ((qPow C q a ^ (2 : ℤ) : ℂˣ) : ℂ) •
          (π (x C q (-1) a 1) * (π (x C q 1 a 1) * π (k C q (-1) a))) +
        c • π (h C q a ⟨2, two_ne_zero⟩) +
        d • (π (h C q a ⟨1, one_ne_zero⟩) * π (h C q a ⟨1, one_ne_zero⟩)) := by
  set δ : ℂ := (qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ) with hδ
  set z : ℂˣ := qPow C q a ^ (2 : ℤ)
  have hphi : π (phi C q 1 a 2) * π (k C q (-1) a) = δ • π (h C q a ⟨2, two_ne_zero⟩) +
      ((2 : ℂ)⁻¹ * δ ^ 2) • (π (h C q a ⟨1, one_ne_zero⟩) * π (h C q a ⟨1, one_ne_zero⟩)) := by
    have hcomm : ∀ r, Commute (k C q (-1) a) (h C q a r) := fun r =>
      commute_k_of_commute (k_mul_h_comm a a r) (-1)
    have hexp : phi C q 1 a 2 = k C q 1 a *
        (δ • h C q a ⟨2, two_ne_zero⟩ +
          ((2 : ℂ)⁻¹ * δ ^ 2) • (h C q a ⟨1, one_ne_zero⟩ * h C q a ⟨1, one_ne_zero⟩)) := by
      simp [phi, k, h, freePhi, expCoeff, Finset.sum_range_succ, pow_two, hδ,
        PowerSeries.coeff_mul, Finset.antidiagonal, Finset.HasAntidiagonal.antidiagonal,
        smul_smul]
    have hkk : k C q 1 a * k C q (-1) a = 1 := k_mul_k_neg 1 a
    rw [hexp, ← map_mul, mul_assoc, ← (((hcomm _).smul_right δ).add_right
      (((hcomm _).mul_right (hcomm _)).smul_right ((2 : ℂ)⁻¹ * δ ^ 2))).eq, ← mul_assoc, hkk,
      one_mul, map_add, map_smul, map_smul, map_mul]
  have hcomm := map_x_commutator hπ a 1 1
  rw [phi_eq_zero a (s := -1) (by norm_num : ((-1 : ℤˣ) : ℤ) * (1 + 1) < 0), map_zero, sub_zero,
    show (1 : ℤ) + 1 = 2 by norm_num] at hcomm
  have hkX : π (k C q (-1) a) * π (x C q (-1) a 1) =
      (z : ℂ) • (π (x C q (-1) a 1) * π (k C q (-1) a)) := by
    have h := congrArg π (k_mul_x (C := C) (q := q) (-1) a a 1)
    rw [map_mul, map_smul, map_mul, C.cartan_diag, ← kImage_val] at h
    have h' := inv_mul_smul h
    rw [kImage_inv_val, ← zpow_neg] at h'
    simpa [z] using h'
  refine ⟨(z : ℂ) * δ⁻¹ * δ, (z : ℂ) * δ⁻¹ * ((2 : ℂ)⁻¹ * δ ^ 2), ?_⟩
  rw [mul_assoc (π (x C q 1 a 1)), hkX, mul_smul_comm, ← mul_assoc, sub_eq_iff_eq_add'.1 hcomm,
    ← hδ, add_mul, smul_mul_assoc, hphi]
  simp only [smul_add, smul_smul, mul_assoc]
  abel

omit [Fintype I] hC in
/-- The part of weight `α_a` is spanned by `x⁺_{a,1} k_a⁻¹`. -/
theorem part_single_le (a : I) :
    part π (Pi.single a 1) ≤ Submodule.span ℂ {π (x C q 1 a 1) * π (k C q (-1) a)} := by
  refine Submodule.span_le.2 fun y hy => ?_
  generalize hb : (Pi.single a 1 : I → ℤ) = b at hy
  cases hy with
  | x i => exact absurd (congrFun hb a) (by simp [Pi.single_apply]; split <;> simp)
  | h i => exact absurd (congrFun hb a) (by simp)
  | p i l =>
    obtain rfl : a = i := by
      by_contra hne
      have := congrFun hb a
      simp [Pi.single_eq_of_ne hne] at this
    rw [adE_x hπ hq, adE_h hπ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | @up i β y hβ hβ0 =>
    refine absurd (funext fun l => ?_) hβ0
    have h1 := congrFun hb l
    have h2 := hβ l
    simp only [Pi.zero_apply, Pi.add_apply] at h1 h2 ⊢
    rcases eq_or_ne a i with rfl | hai
    · omega
    have h3 := congrFun hb i
    have h4 := hβ i
    simp [Pi.single_eq_of_ne hai.symm] at h3 h4
    omega
  | @down i β y hβ hβ0 =>
    have h1 := congrFun hb a
    have h2 := hβ a
    have h3 : (0 : ℤ) ≤ (Pi.single i 1 : I → ℤ) a :=
      (Pi.single_nonneg.2 zero_le_one : (0 : I → ℤ) ≤ Pi.single i 1) a
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same] at h1 h2
    omega

omit [Fintype I] hπ hC hq in
/-- The part of weight `-α_b` is spanned by `x⁻_{b,1}`. -/
theorem part_neg_single_le (b : I) :
    part π (-Pi.single b 1) ≤ Submodule.span ℂ {π (x C q (-1) b 1)} := by
  refine (part_neg_le (Pi.single_nonneg.2 zero_le_one) (by simp)).trans (sup_le ?_ ?_)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain rfl : b = i := by
      by_contra hne
      simpa [Pi.single_eq_of_ne hne] using congrFun hi b
    exact Submodule.subset_span rfl
  · refine iSup_le fun i => iSup_le fun hi => ?_
    refine absurd (?_ : Pi.single b 1 = Pi.single i 1) hi.2
    rcases eq_or_ne i b with rfl | hne
    · rfl
    · simpa [Pi.single_eq_of_ne hne] using hi.1

/-- The parts of weight `-n α_b`, `n ≥ 2`, vanish. -/
theorem part_neg_single_eq_bot (b : I) : ∀ n : ℕ,
    part π (-(((n + 2 : ℕ) : ℤ) • Pi.single b 1)) = ⊥ := by
  intro n
  have hone := part_neg_single_le (π := π) b
  induction n with
  | zero =>
    refine eq_bot_iff.2 ((part_neg_le ?_ fun h => by simpa using congrFun h b).trans
      (sup_le ?_ ?_))
    · exact smul_nonneg (by norm_num) (Pi.single_nonneg.2 zero_le_one)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      exact absurd (congrFun hi b) (by simp [Pi.single_apply]; split <;> simp)
    · refine iSup_le fun i => iSup_le fun hi => ?_
      obtain rfl : i = b := by
        by_contra hne
        simpa [Pi.single_eq_of_ne hne] using hi.1
      rw [show (((0 + 2 : ℕ) : ℤ) • Pi.single i 1 - Pi.single i 1 : I → ℤ) = Pi.single i 1 by
        rw [Nat.zero_add, Nat.cast_ofNat, two_smul, add_sub_cancel_right]]
      refine (Submodule.map_mono hone).trans ?_
      rw [Submodule.map_span, Set.image_singleton, (degreeOne hπ hC hq).F_X i,
        Submodule.span_zero_singleton]
  | succ n ih =>
    refine eq_bot_iff.2 ((part_neg_le ?_ ?_).trans (sup_le ?_ ?_))
    · exact smul_nonneg (by positivity) (Pi.single_nonneg.2 zero_le_one)
    · intro h0
      have := congrFun h0 b
      simp at this
      omega
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      refine absurd (congrFun hi b) ?_
      simp [Pi.single_apply]
      split <;> omega
    · refine iSup_le fun i => iSup_le fun hi => ?_
      obtain rfl : i = b := by
        by_contra hne
        simpa [Pi.single_eq_of_ne hne] using hi.1
      rw [show (((n + 1 + 2 : ℕ) : ℤ) • Pi.single i 1 - Pi.single i 1 : I → ℤ) =
        ((n + 2 : ℕ) : ℤ) • Pi.single i 1 by push_cast; rw [add_smul, add_smul, add_smul]; simp;
                                                abel, ih]
      simp

omit hπ hC hq in
/-- The brackets of two currents in the two orders are opposite. -/
theorem adF_x_swap (a b : I) :
    adF π a (π (x C q (-1) b 1)) = -adF π b (π (x C q (-1) a 1)) := by
  have hy : ∀ i l : I, adF π i (π (x C q (-1) l 1)) = π (x C q (-1) i 0) * π (x C q (-1) l 1) -
      ((qPow C q i ^ C.cartan i l : ℂˣ) : ℂ) •
        (π (x C q (-1) l 1) * π (x C q (-1) i 0)) := fun i l => by
    rw [adF_apply, k_inv_mul_mul_k π (μ := -Pi.single l 1)
      (by simpa using map_x_mem_weight π (-1) l 1) i, C.toWeight_neg, Pi.neg_apply,
      ChevalleyTriples.toWeight_single_apply, neg_neg, smul_mul_assoc]
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeX (-1) a (0 + 1) * freeX (-1) b 0 -
      ((qPow C q a ^ (((-1 : ℤˣ) : ℤ) * C.cartan a b) : ℂˣ) : ℂ) •
        (freeX (-1) b 0 * freeX (-1) a (0 + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨-1, a, b, 0, 0, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, Units.val_neg, Units.val_one, neg_one_mul,
    zero_add, zpow_neg] at hrel
  simp only [← x.eq_1] at hrel
  rw [hy, hy, ← qPow_zpow_cartan a b]
  set z : ℂˣ := qPow C q a ^ C.cartan a b
  linear_combination (norm := (match_scalars <;> simp)) (-(z : ℂ)) • hrel

/-- The part of weight `-(α_a + n α_b)` is spanned by `(ad f_b)ⁿ x⁻_{a,1}`. -/
theorem part_neg_single_add_le {a b : I} (hne : a ≠ b) : ∀ n : ℕ,
    part π (-(Pi.single a 1 + (n : ℤ) • Pi.single b 1)) ≤
      Submodule.span ℂ {(adF π b ^ n) (π (x C q (-1) a 1))} := by
  intro n
  have hnn : ∀ m : ℕ, (0 : I → ℤ) ≤ Pi.single a 1 + (m : ℤ) • Pi.single b 1 := fun m =>
    add_nonneg (Pi.single_nonneg.2 zero_le_one)
      (smul_nonneg (Int.natCast_nonneg m) (Pi.single_nonneg.2 zero_le_one))
  have h0 : ∀ m : ℕ, (Pi.single a 1 + (m : ℤ) • Pi.single b 1 : I → ℤ) ≠ 0 := fun m h => by
    simpa [Pi.single_eq_of_ne hne] using congrFun h a
  induction n with
  | zero =>
    refine (part_neg_le (hnn 0) (h0 0)).trans (sup_le ?_ ?_)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      obtain rfl : a = i := by
        by_contra hai
        simpa [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hai] using congrFun hi a
      exact Submodule.subset_span (by simp)
    · refine iSup_le fun i => iSup_le fun hi => ?_
      refine absurd ?_ hi.2
      rcases eq_or_ne i a with rfl | hia
      · simp
      · simpa [Pi.single_eq_of_ne hia] using hi.1
  | succ n ih =>
    refine (part_neg_le (hnn _) (h0 _)).trans (sup_le ?_ ?_)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      have h1 := congrFun hi a
      have h2 := congrFun hi b
      rcases eq_or_ne a i with rfl | hai
      · simp [Pi.single_eq_of_ne hne.symm] at h2
        omega
      · simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hai] at h1
    · refine iSup_le fun i => iSup_le fun hi => ?_
      rcases eq_or_ne i b with rfl | hib
      · rw [show (Pi.single a 1 + ((n + 1 : ℕ) : ℤ) • Pi.single i 1 - Pi.single i 1 : I → ℤ) =
          Pi.single a 1 + (n : ℤ) • Pi.single i 1 by push_cast; rw [add_smul, one_smul]; abel]
        refine (Submodule.map_mono ih).trans ?_
        rw [Submodule.map_span, Set.image_singleton, ← End.mul_apply, ← pow_succ']
      obtain rfl : i = a := by
        by_contra hia
        simpa [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib] using hi.1
      rw [add_sub_cancel_left]
      rcases n with - | m
      · rw [show ((0 + 1 : ℕ) : ℤ) • Pi.single b (1 : ℤ) = (Pi.single b 1 : I → ℤ) by simp]
        refine (Submodule.map_mono (part_neg_single_le b)).trans ?_
        rw [Submodule.map_span, Set.image_singleton, adF_x_swap,
          Submodule.span_singleton_le_iff_mem]
        exact neg_mem (Submodule.subset_span (by simp))
      · rw [part_neg_single_eq_bot hπ hC hq b m]
        simp

/-- **The witness for a bond of multiplicity three.** Vectors of weights `α_a` and `-α_a - 3α_b`
of the module commute up to a scalar. -/
theorem exists_mul_eq_smul_of_triple {a b : I} (hab : C.cartan a b = -1)
    (hba : C.cartan b a = -3) {y z : A} (hy : y ∈ part π (Pi.single a 1))
    (hz : z ∈ part π (-(Pi.single a 1 + (3 : ℤ) • Pi.single b 1))) :
    ∃ c : ℂ, z * y = c • (y * z) := by
  have hne : a ≠ b := fun h => by rw [h, C.cartan_diag] at hab; norm_num at hab
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (part_single_le hπ hq a hy)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (part_neg_single_add_le hπ hC hq hne 3 hz)
  set P := π (x C q 1 a 1) * π (k C q (-1) a) with hP
  set X := π (x C q (-1) a 1)
  have hPw : P ∈ weight π (Pi.single a 1) := x_mul_k_inv_mem_weight π a 1
  have hPP : adF π b P = 0 := by
    have hmem : P ∈ part π (Pi.single a 1) := by
      have h := Submodule.subset_span (R := ℂ) (DegreeOne.Generator.p (E := adE π) (F := adF π)
        (X := fun i => π (x C q (-1) i 1)) a a)
      have hc : qInt (qPow C q a) 2 ≠ 0 := _root_.QuantumAffine.qInt_ne_zero (hq a) two_ne_zero
      have h' := Submodule.smul_mem (part π (Pi.single a 1)) (-qInt (qPow C q a) 2)⁻¹ h
      rwa [adE_x hπ hq, adE_h_self hπ, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hc), one_smul]
        at h'
    have h := (string_part hπ hC hq b).lower_mem _ _ hmem
    rw [part_eq_bot_of_mixed (fun h0 => by simpa [Pi.single_eq_of_ne hne.symm] using h0 b)
      (fun h0 => by simpa [Pi.single_eq_of_ne hne] using h0 a)] at h
    exact (Submodule.mem_bot ℂ).1 h
  set u : ℂ := ((qPow C q b ^ (3 : ℤ) : ℂˣ) : ℂ) with hu
  have hleft : ∀ y, adF π b (P * y) = u • (P * adF π b y) := fun y => by
    rw [adF_mul, hPP, zero_mul, zero_add, k_inv_mul_mul_k π hPw b,
      ChevalleyTriples.toWeight_single_apply, hba, neg_neg, smul_mul_assoc]
  have hright : ∀ y, adF π b (y * P) = adF π b y * P := fun y => by
    rw [adF_mul, hPP, mul_zero, add_zero]
  have hl : ∀ (m : ℕ) (y : A), (adF π b ^ m) (P * y) = u ^ m • (P * (adF π b ^ m) y) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro y; simp only [pow_succ', End.mul_apply, ih, map_smul, hleft, smul_smul,
        mul_comm]
  have hr : ∀ (m : ℕ) (y : A), (adF π b ^ m) (y * P) = (adF π b ^ m) y * P := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro y; simp only [pow_succ', End.mul_apply, ih, hright]
  obtain ⟨c, d, hcd⟩ := exists_twisted_commutator hπ a
  obtain ⟨h2, h1⟩ := pow_adF_h_two_eq_zero hπ hC hq a b
  have key := congrArg (⇑(adF π b ^ 3)) hcd
  rw [← hP, hl, map_add, map_add, map_smul, map_smul, map_smul, hr, h1, h2, smul_zero, smul_zero,
    add_zero, add_zero] at key
  set v : ℂˣ := qPow C q a ^ (2 : ℤ)
  refine ⟨(v : ℂ)⁻¹ * u ^ 3, ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    smul_smul]
  have key' : (adF π b ^ 3) X * P = ((v : ℂ)⁻¹ * u ^ 3) • (P * (adF π b ^ 3) X) := by
    rw [← smul_smul, key, smul_smul, inv_mul_cancel₀ v.ne_zero, one_smul]
  rw [key', smul_smul]
  congr 1
  ring

end GarsideBaxter.Adjoint
