/-
Exact relations between e_0 and the finite nodes in the quantum loop algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.AdjointFinite
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Loop.Coproduct
import Canon.Lemmas.RootSystem.MarkTwoThree
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors

/-!
# The relations of `e_0` with the finite nodes in the loop algebra

The bracket `e_0 k_θ` is the lowest vector of the finite-dimensional adjoint module of the
`x⁻_{i,1}`, of weight `-θ` and multiplicity one.  So two paths give proportional `e_0`, and
`(ad e_i)^{⟨θ, α_i^∨⟩ + 1}` kills it, which is the quantum Serre relation of `e_i` with `e_0`.
These relations hold in the quantum loop algebra itself, not only in its finite-dimensional
modules.

## Main statements

* `GarsideBaxter.Borel.pathsProportional`.
* `GarsideBaxter.Borel.qSerre_x_eZero`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter

namespace Adjoint

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The powers of a raising operator on a product with an element that scales the generator are
twisted commutators. -/
theorem pow_adE_mul (i : I) {K : A} {c : ℂˣ}
    (hK : K * π (x C q 1 i 0) = (c : ℂ) • (π (x C q 1 i 0) * K)) (W : A) (m : ℕ) :
    (adE π i ^ m) (W * K) =
      twAd (π (x C q 1 i 0))
          (serreTwists (c : ℂ) ((((qPow C q i)⁻¹) ^ (2 : ℤ) : ℂˣ) : ℂ) m) W *
        (K * π (k C q (-1) i) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk : ∀ n : ℕ, π (k C q (-1) i) ^ n * π (x C q 1 i 0) =
        (((((qPow C q i)⁻¹) ^ (2 : ℤ)) ^ n : ℂˣ) : ℂ) •
          (π (x C q 1 i 0) * π (k C q (-1) i) ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_assoc, k_inv_mul_x, C.cartan_diag, mul_smul_comm, ← mul_assoc, ih,
          smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_mul, pow_succ', inv_zpow']
    rw [pow_succ', End.mul_apply, ih, adE_apply, serreTwists_succ, twAd_cons]
    set V := twAd (π (x C q 1 i 0))
      (serreTwists (c : ℂ) ((((qPow C q i)⁻¹) ^ (2 : ℤ) : ℂˣ) : ℂ) m) W
    have hright : V * (K * π (k C q (-1) i) ^ m) * π (x C q 1 i 0) =
        ((c : ℂ) * ((((qPow C q i)⁻¹) ^ (2 : ℤ) : ℂˣ) : ℂ) ^ m) •
          (V * π (x C q 1 i 0) * (K * π (k C q (-1) i) ^ m)) := by
      rw [mul_assoc, mul_assoc K, hk, mul_smul_comm, ← mul_assoc K, hK, smul_mul_assoc, smul_smul,
        mul_smul_comm, Units.val_pow_eq_pow_val, mul_comm _ (c : ℂ)]
      simp only [mul_assoc]
    rw [hright, pow_succ]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]

end Adjoint

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The iterated bracket along a word lies in the part of its weight of the adjoint module. -/
theorem lowerWord_mem_part (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (l : List I) (j : I) :
    lowerWord C q l j ∈ Adjoint.part (toLoop C q) (-pathSum l j) :=
  Adjoint.foldr_mem_part_neg toLoop_cHalf hC (not_isOfFinOrder_qPow hq) l j

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The iterated brackets along paths to the highest root vanish only all at once. -/
theorem lowerWord_eq_zero_of_path {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
    (h : lowerWord C q l j = 0) (l' : List I) (j' : I) : lowerWord C q l' j' = 0 :=
  (Submodule.mem_bot ℂ).1 <| Adjoint.foldr_x_mem_of_adE_stable toLoop_cHalf hC
    (not_isOfFinOrder_qPow hq) hind hpath ⊥
    (fun i y hy => by rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact zero_mem _)
    (by rw [Submodule.mem_bot]; exact h) l' j'

/-- The iterated brackets along two paths to the highest root are proportional. -/
theorem exists_lowerWord_eq_smul {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
    {l' : List I} {j' : I} (hpath' : IsHighestRootPath C l' j') :
    ∃ c : ℂ, lowerWord C q l' j' = c • lowerWord C q l j := by
  by_cases h : lowerWord C q l j = 0
  · exact ⟨0, by rw [zero_smul]; exact lowerWord_eq_zero_of_path hC hind hq hpath h l' j'⟩
  have hv := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨hnn, hne⟩ := Adjoint.pathSum_pos l j
  have hmem := lowerWord_mem_part hC hq l j
  have hmem' := lowerWord_mem_part hC hq l' j'
  rw [show pathSum l' j' = pathSum l j from hpath'.2.trans hpath.2.symm] at hmem'
  obtain ⟨-, hle⟩ := Adjoint.finrank_negPart_le_one toLoop_cHalf hC hv hnn hne
    fun hbot => h ((Submodule.eq_bot_iff _).1 hbot _ hmem)
  have : Module.Finite ℂ (Adjoint.part (toLoop C q) (-pathSum l j)) := Adjoint.finite_part _
  have hspan : Submodule.span ℂ {lowerWord C q l j} = Adjoint.part (toLoop C q) (-pathSum l j) :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      (by rwa [finrank_span_singleton h])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hmem')
  exact ⟨c, hc.symm⟩

/-- **Any two paths to the highest root give proportional `e_0`.** -/
theorem pathsProportional : PathsProportional C q := fun l j l' j' hl hl' => by
  obtain ⟨c, hc⟩ := exists_lowerWord_eq_smul hC hind hq hl hl'
  refine ⟨c, ?_⟩
  rw [eZero, eZero, map_mul, map_mul, toLoop_foldr_wOperator, toLoop_foldr_wOperator, hc,
    kTheta_neg_one, kTheta_neg_one, hl'.2.trans hl.2.symm, smul_mul_assoc]

/-- The raising operator of a node kills the lowest vector after the length of its string. -/
theorem pow_adE_lowerWord_eq_zero {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (i : I)
    {n : ℕ} (hn : (n : ℤ) = C.toWeight C.highestRoot i) :
    (Adjoint.adE (toLoop C q) i ^ (n + 1)) (lowerWord C q l j) = 0 := by
  have hv := not_isOfFinOrder_qPow (C := C) hq i
  have hmem := lowerWord_mem_part hC hq l j
  set Z := lowerWord C q l j
  have S := Adjoint.string_part (π := toLoop C q) toLoop_cHalf hC (not_isOfFinOrder_qPow hq) i
  have hF : Adjoint.adF (toLoop C q) i Z = 0 :=
    Adjoint.adF_foldr_highest toLoop_cHalf hC (not_isOfFinOrder_qPow hq) hind hpath i
  have hev : corootHom C i (-pathSum l j) + n = 0 := by
    rw [map_neg, corootHom_apply, hpath.2, hn]; ring
  by_contra hne
  have h := S.raise_pow_lower (sub_inv_ne_zero_of_not_isOfFinOrder hv) n hmem
  rw [hF, map_zero, zero_sub, hev, qInt_zero, mul_zero, zero_smul, neg_eq_zero] at h
  have hmem' := S.raise_pow_mem (n + 1) hmem
  obtain ⟨p, hp, -⟩ := WeightString.exists_ev_eq_of_raise_eq_zero S.symm hv hmem' hne h
    ((Adjoint.exists_pow_adE_adF_part toLoop_cHalf hC (not_isOfFinOrder_qPow hq) i hmem').1)
  rw [AddMonoidHom.neg_apply, map_add, map_nsmul, S.ev_root] at hp
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hp
  omega

/-- **The quantum Serre relation of `e_i` with `e_0`** in the quantum loop algebra. -/
theorem qSerre_x_eZero {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (i : I) :
    qSerre ℂ (qPow C q i) (1 + C.toWeight C.highestRoot i).toNat
      (toLoop C q (x C q 1 i 0)) (toLoop C q (eZero C q l j)) = 0 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
    (CartanDatum.IsFiniteType.toWeight_highestRoot_nonneg C hC hind i)
  rw [show (1 + C.toWeight C.highestRoot i).toNat = n + 1 by rw [hn]; omega]
  have h := pow_adE_lowerWord_eq_zero hC hind hq hpath i hn.symm
  have hK := map_kWeight_mul_x (toLoop C q) (pathSum l j) 1 i
  rw [Units.val_one, one_mul, hpath.2] at hK
  rw [lowerWord_eq_eZero_mul, kTheta_one, hpath.2, Adjoint.pow_adE_mul _ i hK] at h
  have hu : IsUnit (toLoop C q (kWeight C q C.highestRoot : QuantumAffine C q) *
      toLoop C q (k C q (-1) i) ^ (n + 1)) :=
    ((kWeight C q C.highestRoot).isUnit.map (toLoop C q)).mul
      (IsUnit.pow _ (((kUnit C q i)⁻¹).isUnit.map (toLoop C q)))
  have hinv : qSerre ℂ (qPow C q i) (n + 1) (toLoop C q (x C q 1 i 0))
      (toLoop C q (eZero C q l j)) = qSerre ℂ (qPow C q i)⁻¹ (n + 1) (toLoop C q (x C q 1 i 0))
        (toLoop C q (eZero C q l j)) := by
    simp only [qSerre, qBinomial_inv]
  rw [hinv, qSerre_eq_twAd, show (qPow C q i)⁻¹ ^ (1 - ((n + 1 : ℕ) : ℤ)) =
    qPow C q i ^ C.toWeight C.highestRoot i by rw [inv_zpow', hn]; congr 1; push_cast; ring]
  exact hu.mul_left_eq_zero.1 h

end Borel

end GarsideBaxter
