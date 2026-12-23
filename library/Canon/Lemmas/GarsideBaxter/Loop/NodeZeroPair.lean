/-
The generators of the node 0 in the loop algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineDatum
import Canon.Lemmas.GarsideBaxter.Loop.RootCommutator
import Canon.Lemmas.GarsideBaxter.Transfer.DefiningClauses

/-!
# The generators of the node `0` in the loop algebra

Beck's elements `e_0` and `f_0` along a path to the highest root commute with the `x^-_{i,0}`,
respectively the `x^+_{i,0}`, and along a suitable path their commutator is a nonzero multiple of
`k_0 - k_0⁻¹`. Hence normalised pairs of generators of the node `0` exist.

## Main statements

* `GarsideBaxter.Loop.exists_swap_fZero_eq`: the exchange takes `f_0` to a multiple of `e_0`.
* `GarsideBaxter.Loop.exists_node_commutator`: the commutator of `e_0` and `f_0`.
* `GarsideBaxter.Loop.exists_isNodeZeroPair`: pairs of generators of the node `0` exist.
* `GarsideBaxter.Loop.commute_nodeE_nodeF`: the generators of two different nodes commute.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Loop

open QChar (loopKMon)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [DecidableEq I] in
/-- The inverse of a monomial. -/
theorem loopKMon_neg (μ : I → ℤ) : loopKMon C q (-μ) = (loopKMon C q μ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [loopKMon, loopKMon, ← map_mul, ← kWeight_add, neg_add_cancel, kWeight_zero, map_one]

/-- The image of `k_θ` along a path. -/
theorem toLoop_kTheta_one (l : List I) (j : I) :
    toLoop C q (kTheta C q l j 1) = loopKMon C q (pathSum l j) := by
  rw [← one_smul ℤ (pathSum l j), ← Units.val_one]
  rfl

/-- The image of `k_θ⁻¹` along a path. -/
theorem toLoop_kTheta_neg_one (l : List I) (j : I) :
    toLoop C q (kTheta C q l j (-1)) =
      ((loopKMon C q (pathSum l j))⁻¹ : (QuantumLoop C q)ˣ) := by
  rw [← loopKMon_neg, ← neg_one_smul ℤ (pathSum l j), ← Units.val_one, ← Units.val_neg]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The exchange carries Beck's bracket of the `x^-` to that of the `x^+`. -/
theorem swap_toLoop_foldr_wOperator (l : List I) (j : I) :
    swap C q (toLoop C q (l.foldr (wOperator C q (-1)) (x C q (-1) j 1))) =
      toLoop C q (l.foldr (wOperator C q 1) (x C q 1 j (-1))) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [wOperator, ih]

/-- `e_0` as the iterated bracket times `k_θ⁻¹`. -/
theorem toLoop_eZero_eq (l : List I) (j : I) :
    toLoop C q (eZero C q l j) = Borel.lowerWord C q l j * toLoop C q (kTheta C q l j (-1)) := by
  rw [eZero, map_mul, Borel.toLoop_foldr_wOperator]

/-- `f_0` as `k_θ` times the exchanged bracket. -/
theorem toLoop_fZero_eq (l : List I) (j : I) :
    toLoop C q (fZero C q l j) =
      toLoop C q (kTheta C q l j 1) * swap C q (Borel.lowerWord C q l j) := by
  rw [fZero, map_mul, ← swap_toLoop_foldr_wOperator, Borel.toLoop_foldr_wOperator]

/-- The exchange inverts the monomials. -/
theorem swap_loopKMon (μ : I → ℤ) :
    swap C q (loopKMon C q μ : QuantumLoop C q) =
      ((loopKMon C q μ)⁻¹ : (QuantumLoop C q)ˣ) := by
  suffices Units.map (swap C q : QuantumLoop C q →* QuantumLoop C q) (loopKMon C q μ) =
      (loopKMon C q μ)⁻¹ from congrArg Units.val this
  rw [← loopKMon_neg]
  induction μ using Pi.single_induction with
  | zero => simp [loopKMon, kWeight_zero]
  | add f g hf hg =>
    rw [neg_add, loopKMon, loopKMon, kWeight_add, kWeight_add, map_mul, map_mul, map_mul]
    exact congrArg₂ (· * ·) hf hg
  | single a n =>
    rw [← Pi.single_neg, loopKMon, loopKMon, kWeight_single, kWeight_single, zpow_neg,
      map_zpow, map_inv, map_zpow, map_zpow, ← inv_zpow]
    exact congrArg (· ^ n) (kImage_swapLoop (C := C) (q := q) a)

/-- A monomial scales a weight vector. -/
theorem exists_loopKMon_mul {y : QuantumLoop C q} {ν : I → ℤ}
    (hy : y ∈ Adjoint.weight (toLoop C q) ν) (μ : I → ℤ) :
    ∃ c : ℂˣ, (loopKMon C q μ : QuantumLoop C q) * y =
      (c : ℂ) • (y * (loopKMon C q μ : QuantumLoop C q)) := by
  induction μ using Pi.single_induction with
  | zero => exact ⟨1, by simp [loopKMon, kWeight_zero]⟩
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    refine ⟨c * d, ?_⟩
    have e : (loopKMon C q (f + g) : QuantumLoop C q) =
        loopKMon C q f * (loopKMon C q g : QuantumLoop C q) := by
      rw [← Units.val_mul, loopKMon, loopKMon, loopKMon, kWeight_add, map_mul]
    rw [e, mul_assoc, hd, mul_smul_comm, ← mul_assoc, hc, smul_mul_assoc, smul_smul, mul_assoc,
      Units.val_mul, mul_comm (c : ℂ)]
  | single a n =>
    refine ⟨(qPow C q a ^ C.toWeight ν a) ^ n, ?_⟩
    rw [loopKMon, kWeight_single, map_zpow]
    exact units_zpow_mul (mem_adWeight.1 hy a) n

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- `e_0` commutes with the lowering generators of the finite nodes. -/
theorem commute_eZero_xMinus {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (i : I) :
    Commute (toLoop C q (eZero C q l j)) (toLoop C q (x C q (-1) i 0)) := by
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  have h := Adjoint.adF_foldr_highest Borel.toLoop_cHalf hC hq' hind hpath i
  have hw := Adjoint.part_le_weight Borel.toLoop_cHalf hC hq' _
    (Adjoint.foldr_mem_part_neg Borel.toLoop_cHalf hC hq' l j)
  rw [Adjoint.adF_apply, Adjoint.k_inv_mul_mul_k _ hw i, C.toWeight_neg, Pi.neg_apply, neg_neg,
    sub_eq_zero, smul_mul_assoc] at h
  rw [toLoop_eZero_eq, toLoop_kTheta_neg_one]
  change Borel.lowerWord C q l j * _ * _ = _ * (Borel.lowerWord C q l j * _)
  rw [mul_assoc, inv_mul_smul (loopKMon_mul_x _ _ _), mul_smul_comm,
    ← mul_assoc (Borel.lowerWord C q l j), ← mul_assoc (toLoop C q _), ← smul_mul_assoc]
  refine congrArg (· * _) (Eq.trans ?_ h.symm)
  congr 2
  simp [← zpow_neg]

/-- `f_0` commutes with the raising generators of the finite nodes. -/
theorem commute_fZero_xPlus {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (i : I) :
    Commute (toLoop C q (fZero C q l j)) (toLoop C q (x C q 1 i 0)) := by
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  have h := Adjoint.adF_foldr_highest swapLoop_cHalf hC hq' hind hpath i
  have hw := Adjoint.part_le_weight swapLoop_cHalf hC hq' _
    (Adjoint.foldr_mem_part_neg swapLoop_cHalf hC hq' l j)
  rw [Adjoint.adF_apply, Adjoint.k_inv_mul_mul_k _ hw i, C.toWeight_neg, Pi.neg_apply, neg_neg,
    sub_eq_zero, smul_mul_assoc, ← swap_lowerWord,
    show swapLoop C q (x C q (-1) i 0) = toLoop C q (x C q 1 i 0) by simp [swapLoop]] at h
  rw [toLoop_fZero_eq, toLoop_kTheta_one]
  change _ * swap C q (Borel.lowerWord C q l j) * _ = _ * (_ * swap C q (Borel.lowerWord C q l j))
  rw [← mul_assoc (toLoop C q _), mul_assoc _ (swap C q _)]
  have e := congrArg (((qPow C q i ^ (-C.toWeight (pathSum l j) i) : ℂˣ) : ℂ) • ·) h
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul] at e
  rw [← e, mul_smul_comm, ← mul_assoc, loopKMon_mul_x, smul_mul_assoc, smul_smul,
    ← Units.val_mul, ← zpow_add]
  simp

omit hind in
/-- The exchange takes `f_0` to a nonzero multiple of `e_0`. -/
theorem exists_swap_fZero_eq (l : List I) (j : I) :
    ∃ c : ℂˣ, swap C q (toLoop C q (fZero C q l j)) = (c : ℂ) • toLoop C q (eZero C q l j) := by
  have hw : Borel.lowerWord C q l j ∈ Adjoint.weight (toLoop C q) (-pathSum l j) :=
    Adjoint.part_le_weight Borel.toLoop_cHalf hC (Borel.not_isOfFinOrder_qPow hq) _
      (Adjoint.foldr_mem_part_neg Borel.toLoop_cHalf hC (Borel.not_isOfFinOrder_qPow hq) l j)
  obtain ⟨c, hc⟩ := exists_loopKMon_mul hw (-pathSum l j)
  refine ⟨c, ?_⟩
  rw [toLoop_fZero_eq, toLoop_eZero_eq, toLoop_kTheta_one, toLoop_kTheta_neg_one, map_mul,
    swap_loopKMon, swap_swap, ← loopKMon_neg, hc]

/-- **The commutator of `e_0` and `f_0`** along some path is a nonzero multiple of
`k_θ⁻¹ - k_θ`. -/
theorem exists_node_commutator :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ IsHighestRootPath C l j ∧
      toLoop C q (eZero C q l j) * toLoop C q (fZero C q l j) -
          toLoop C q (fZero C q l j) * toLoop C q (eZero C q l j) =
        lam • (toLoop C q (kTheta C q l j (-1)) - toLoop C q (kTheta C q l j 1)) := by
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  have hθ := hC.isGreatest_highestRoot hind
  obtain ⟨i₀⟩ := hind.1
  have hnn : 0 ≤ C.highestRoot :=
    (Pi.single_nonneg.2 zero_le_one).trans (hθ.2 (C.single_mem_roots i₀))
  obtain ⟨l, j, lam, hlam, hsum, hpath, hcom⟩ :=
    exists_root_commutator (q := q) hC hq' hθ.1 hnn
  refine ⟨l, j, lam, hlam, ⟨hpath, hsum⟩, ?_⟩
  rw [toLoop_eZero_eq, toLoop_fZero_eq, toLoop_kTheta_one, toLoop_kTheta_neg_one, hsum]
  set K := loopKMon C q C.highestRoot with hK
  set a := Borel.lowerWord C q l j with ha
  set b := swap C q a with hb
  have hba : Commute (K : QuantumLoop C q) (b * a) := by
    refine commute_map_kWeight (toLoop C q) ?_ _
    have h1 := Adjoint.part_le_weight swapLoop_cHalf hC hq' _
      (Adjoint.foldr_mem_part_neg swapLoop_cHalf hC hq' l j)
    have h2 : a ∈ Adjoint.weight (toLoop C q) (-pathSum l j) :=
      Adjoint.part_le_weight Borel.toLoop_cHalf hC hq' _
        (Adjoint.foldr_mem_part_neg Borel.toLoop_cHalf hC hq' l j)
    rw [← swap_lowerWord, ← ha, ← hb] at h1
    simp only [Adjoint.weight, funext (kImage_swapLoop (C := C) (q := q))] at h1
    rw [← neg_add_cancel (pathSum l j)]
    exact mul_mem_adWeight h1 (mem_adWeight_inv h2)
  rw [mul_assoc a, Units.inv_mul_cancel_left, mul_assoc (K : QuantumLoop C q), ← mul_assoc b,
    ← mul_assoc (K : QuantumLoop C q), hba.eq, Units.mul_inv_cancel_right, hcom]

/-- **Pairs of generators of the node `0` exist.** -/
theorem exists_isNodeZeroPair :
    ∃ (e₀ : borel C q) (f₀ : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ := by
  obtain ⟨l, j, lam, hlam, hpath, hcom⟩ := exists_node_commutator hC hind hq
  set r := C.rootNorm C.highestRoot / 2 with hr
  have hd : ((q ^ r : ℂˣ) : ℂ) - ((q ^ r)⁻¹ : ℂˣ) ≠ 0 := by
    have hpos := C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hind).1
    have hr0 : r ≠ 0 := by
      rw [hr, rootNorm_highestRoot hC hind] at *
      omega
    rw [Units.val_inv_eq_inv_val]
    refine sub_inv_ne_zero_of_not_isOfFinOrder fun h => hr0 ?_
    obtain ⟨n, hn, h1⟩ := h.exists_pow_eq_one
    rw [← zpow_natCast, ← zpow_mul] at h1
    rcases mul_eq_zero.1 (injective_zpow_iff_not_isOfFinOrder.2 hq
      (h1.trans (zpow_zero q).symm)) with h2 | h2
    · exact h2
    · omega
  refine ⟨(((q ^ r : ℂˣ) : ℂ) - ((q ^ r)⁻¹ : ℂˣ))⁻¹ • lam⁻¹ •
      ⟨toLoop C q (eZero C q l j), Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hpath, rfl⟩))⟩,
    toLoop C q (fZero C q l j), Transfer.isNodeZeroPair_iff.2 ⟨l, j, hpath,
      ⟨Units.mk0 _ (mul_ne_zero (inv_ne_zero hd)
      (inv_ne_zero hlam)), (smul_smul _ _ _)⟩, ⟨1, by rw [Units.val_one, one_smul]⟩, ?_⟩⟩
  change (((q ^ r : ℂˣ) : ℂ) - ((q ^ r)⁻¹ : ℂˣ)) •
    ((_ • lam⁻¹ • toLoop C q (eZero C q l j)) * _ - _ * (_ • lam⁻¹ • _)) = _
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, hcom, inv_smul_smul₀ hlam,
    smul_inv_smul₀ hd]
  congr 1 <;>
  · change toLoop C q (kMonomial C q _ : (QuantumAffine C q)ˣ) =
      toLoop C q (kMonomial C q _ : (QuantumAffine C q)ˣ)
    rw [hpath.2]
    simp

/-- **The generators `e_o` and `f_p` of two different nodes commute.** -/
theorem commute_nodeE_nodeF {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) {o p : Option I} (hop : o ≠ p) :
    Commute (nodeE C q e₀ o : QuantumLoop C q) (nodeF C q f₀ p) := by
  obtain ⟨l, j, hpath, ⟨c, hc⟩, ⟨d, hd⟩, -⟩ := Transfer.isNodeZeroPair_iff.1 h
  match o, p, hop with
  | none, some i, _ =>
    change Commute (e₀ : QuantumLoop C q) _
    rw [hc]
    exact (commute_eZero_xMinus hC hind hq hpath i).smul_left _
  | some i, none, _ =>
    change Commute _ f₀
    rw [hd]
    exact (commute_fZero_xPlus hC hind hq hpath i).symm.smul_right _
  | some i, some a, hne =>
    change toLoop C q (x C q 1 i 0) * toLoop C q (x C q (-1) a 0) =
      toLoop C q (x C q (-1) a 0) * toLoop C q (x C q 1 i 0)
    rw [← map_mul, ← map_mul, x_mul_x_of_ne fun h => hne (congrArg some h)]

end GarsideBaxter.Loop
