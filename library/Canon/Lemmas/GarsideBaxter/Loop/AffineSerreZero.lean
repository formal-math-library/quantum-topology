/-
The quantum Serre relation of e_0 with a neighbour in the quantum loop algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineSerreFinite
import Canon.Lemmas.GarsideBaxter.Loop.BorelPair
import Canon.Lemmas.GarsideBaxter.Loop.HighestNeighbour
import Canon.Lemmas.GarsideBaxter.Loop.ProductRank

/-!
# The Serre relation of `e_0` with a neighbouring node

Let `Z = e_0 k_θ`, the lowest vector of the adjoint module, and `R = ad e_i Z`.  The weight
`-2θ + α_i` of `Z R` and `R Z` has multiplicity one in the square of the module, so these two
products are proportional; `ad f_i` gives the factor, as `e_0² ≠ 0`.  Expanded, this is the
quantum Serre relation `e_0² e_i - [2] e_0 e_i e_0 + e_i e_0² = 0`.

## Main statements

* `GarsideBaxter.Borel.finrank_orbit_mul_inf_le_one`.
* `GarsideBaxter.Borel.lowerWord_mul_adE_eq`.
* `GarsideBaxter.Borel.qSerre_eZero_x`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The weight `-2θ + α_i` of a neighbour of the node `0` has multiplicity at most one in the
square of the adjoint module. -/
theorem finrank_orbit_mul_inf_le_one {i : I} (hi : C.toWeight C.highestRoot i ≠ 0)
    (hne : C.highestRoot ≠ Pi.single i 1) :
    finrank ℂ ↥(Adjoint.orbit (toLoop C q) * Adjoint.orbit (toLoop C q) ⊓
      Adjoint.weight (toLoop C q) (-C.highestRoot - C.highestRoot + Pi.single i 1)) ≤ 1 := by
  have hv := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨w, a, b, δ, hab, hna, hang, hw, hδ⟩ := exists_neighbour_conjugate hC hind hi hne
  refine Adjoint.finrank_orbit_mul_inf_weight_le_one toLoop_cHalf hC hv (C.single_mem_roots a)
    ?_ hang (fun x hx => ?_) (fun y hy z hz => ?_) w hw
  · intro h
    rw [h, C.toWeight_zero, C.form_zero_right, C.rootNorm_single] at hang
    have := C.d_pos a
    omega
  · rw [hna]
    exact CartanDatum.IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind hx
  · rcases hδ with rfl | ⟨h1, h2, rfl⟩
    · exact Adjoint.exists_mul_eq_smul_of_ne toLoop_cHalf hv hab hy hz
    · exact Adjoint.exists_mul_eq_smul_of_triple toLoop_cHalf hC hv h1 h2 hy hz

variable {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hpath

/-- **The two products of `e_0 k_θ` with its raising at a neighbour** differ by the factor
`q_i^{⟨θ, α_i^∨⟩}`. -/
theorem lowerWord_mul_adE_eq (hsq : lowerWord C q l j * lowerWord C q l j ≠ 0) {i : I}
    (hi : C.toWeight C.highestRoot i ≠ 0) (hne : C.highestRoot ≠ Pi.single i 1) :
    lowerWord C q l j * Adjoint.adE (toLoop C q) i (lowerWord C q l j) =
      ((qPow C q i ^ C.toWeight C.highestRoot i : ℂˣ) : ℂ) •
        (Adjoint.adE (toLoop C q) i (lowerWord C q l j) * lowerWord C q l j) := by
  have hv := not_isOfFinOrder_qPow (C := C) hq
  have hrank := finrank_orbit_mul_inf_le_one hC hind hq hi hne
  have hmem := lowerWord_mem_part hC hq l j
  rw [hpath.2] at hmem
  set Z := lowerWord C q l j
  set R := Adjoint.adE (toLoop C q) i Z with hR
  set n := C.toWeight C.highestRoot i with hn
  have hF : Adjoint.adF (toLoop C q) i Z = 0 :=
    Adjoint.adF_foldr_highest toLoop_cHalf hC hv hind hpath i
  have hZw := Adjoint.part_le_weight (π := toLoop C q) toLoop_cHalf hC hv _ hmem
  have hRw := (chevalleyTriples (toLoop C q)).adRaise_mem i hZw
  have hRo : R ∈ Adjoint.orbit (toLoop C q) := Submodule.mem_iSup_of_mem _
    ((Adjoint.string_part toLoop_cHalf hC hv i).raise_mem _ _ hmem)
  have hZo : Z ∈ Adjoint.orbit (toLoop C q) := Submodule.mem_iSup_of_mem _ hmem
  have hFR : Adjoint.adF (toLoop C q) i R = qInt (qPow C q i) n • Z := by
    have h := (Adjoint.string_part (π := toLoop C q) toLoop_cHalf hC hv i).comm _ _ hmem
    rw [hF, map_zero, zero_sub, map_neg, corootHom_apply, qInt_neg, ← hn, neg_smul, neg_inj] at h
    exact h
  have hFZR : Adjoint.adF (toLoop C q) i (Z * R) =
      (((qPow C q i ^ n : ℂˣ) : ℂ) * qInt (qPow C q i) n) • (Z * Z) := by
    rw [Adjoint.adF_mul, hF, zero_mul, zero_add, Adjoint.k_inv_mul_mul_k _ hZw i, C.toWeight_neg,
      Pi.neg_apply, neg_neg, ← hn, hFR, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hFRZ : Adjoint.adF (toLoop C q) i (R * Z) = qInt (qPow C q i) n • (Z * Z) := by
    rw [Adjoint.adF_mul, hF, mul_zero, add_zero, hFR, smul_mul_assoc]
  have hc0 : qInt (qPow C q i) n ≠ 0 := qInt_ne_zero (hv i) hi
  have hRZ : R * Z ≠ 0 := fun h => by
    rw [h, map_zero, eq_comm, smul_eq_zero] at hFRZ
    exact hFRZ.elim hc0 hsq
  set V := Adjoint.orbit (toLoop C q) * Adjoint.orbit (toLoop C q) ⊓
    Adjoint.weight (toLoop C q) (-C.highestRoot - C.highestRoot + Pi.single i 1)
  have h1 : R * Z ∈ V := ⟨Submodule.mul_mem_mul hRo hZo, by
    rw [show -C.highestRoot - C.highestRoot + Pi.single i 1 =
      -C.highestRoot + Pi.single i 1 + -C.highestRoot by abel]
    exact mul_mem_adWeight hRw hZw⟩
  have h2 : Z * R ∈ V := ⟨Submodule.mul_mem_mul hZo hRo, by
    rw [show -C.highestRoot - C.highestRoot + Pi.single i 1 =
      -C.highestRoot + (-C.highestRoot + Pi.single i 1) by abel]
    exact mul_mem_adWeight hZw hRw⟩
  have : FiniteDimensional ℂ V := by
    have := Adjoint.finite_orbit (π := toLoop C q) toLoop_cHalf hC hv
    have : FiniteDimensional ℂ ↥(Adjoint.orbit (toLoop C q) * Adjoint.orbit (toLoop C q)) :=
      Module.Finite.iff_fg.2 (Submodule.FG.mul (Module.Finite.iff_fg.1 ‹_›)
        (Module.Finite.iff_fg.1 ‹_›))
    exact Submodule.finiteDimensional_of_le inf_le_left
  have hspan : Submodule.span ℂ {R * Z} = V :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
      (by rwa [finrank_span_singleton hRZ])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ h2)
  have h := congrArg (Adjoint.adF (toLoop C q) i) hc
  rw [map_smul, hFRZ, hFZR, smul_smul] at h
  rw [← hc, mul_right_cancel₀ hc0 (smul_left_injective ℂ hsq h)]

/-- **The quantum Serre relation of `e_0` with a neighbour** in the quantum loop algebra, given
`e_0² ≠ 0`. -/
theorem qSerre_eZero_x (hsq : toLoop C q (eZero C q l j) * toLoop C q (eZero C q l j) ≠ 0) {i : I}
    (hi : C.toWeight C.highestRoot i ≠ 0) (hne : C.highestRoot ≠ Pi.single i 1) :
    qSerre ℂ (qPow C q i ^ C.toWeight C.highestRoot i) 2
      (toLoop C q (eZero C q l j)) (toLoop C q (x C q 1 i 0)) = 0 := by
  obtain ⟨hP, -⟩ := two_mul_form_highestRoot_single hC hind hi hne
  have hmem := lowerWord_mem_part hC hq l j
  rw [hpath.2] at hmem
  have hZw := Adjoint.part_le_weight (π := toLoop C q) toLoop_cHalf hC
    (not_isOfFinOrder_qPow hq) _ hmem
  set n := C.toWeight C.highestRoot i with hn
  set c : ℂˣ := qPow C q i ^ n with hc
  set E := toLoop C q (eZero C q l j) with hE
  set e := toLoop C q (x C q 1 i 0) with he
  set K := toLoop C q (kWeight C q C.highestRoot : QuantumAffine C q) with hK
  have hKu : IsUnit K := (kWeight C q C.highestRoot).isUnit.map (toLoop C q)
  have hZ : lowerWord C q l j = E * K := by
    rw [lowerWord_eq_eZero_mul, kTheta_one, hpath.2]
  have hKe : K * e = (c : ℂ) • (e * K) := by
    have h := map_kWeight_mul_x (toLoop C q) C.highestRoot 1 i
    rwa [Units.val_one, one_mul] at h
  have hKE : K * E = ((c⁻¹ * c⁻¹ : ℂˣ) : ℂ) • (E * K) := by
    have h := map_kWeight_mul_of_mem (toLoop C q) hZw C.highestRoot
    rw [← hK, hZ, Transfer.prod_qPow_toWeight, Transfer.pairQ_neg_right, ← mul_assoc,
      ← smul_mul_assoc, hKu.mul_left_inj] at h
    rw [h]
    congr 2
    rw [← mul_inv, inv_inj, Transfer.pairQ, hc, qPow, ← zpow_natCast q (C.d i), ← zpow_mul,
      ← zpow_add]
    congr 1
    change C.rootNorm C.highestRoot = _
    rw [← hP]
    ring
  have hkE : toLoop C q (k C q (-1) i) * E = (c : ℂ) • (E * toLoop C q (k C q (-1) i)) := by
    have h := inv_mul_smul (mem_adWeight.1 hZw i)
    rw [C.toWeight_neg, Pi.neg_apply, zpow_neg, inv_inv, kImage_inv_val, hZ, ← hn, ← hc] at h
    have hkK : toLoop C q (k C q (-1) i) * K = K * toLoop C q (k C q (-1) i) := by
      rw [← map_mul, ← map_mul]
      congr 1
      exact (commute_k_kWeight (-1) i _).eq
    rw [mul_assoc E K, ← hkK, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, hKu.mul_left_inj] at h
    exact h
  have hsq' : lowerWord C q l j * lowerWord C q l j ≠ 0 := by
    rw [hZ, mul_assoc, ← mul_assoc K, hKE, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      smul_ne_zero_iff]
    refine ⟨Units.ne_zero _, fun h => hsq ?_⟩
    rwa [mul_assoc, (hKu.mul hKu).mul_left_eq_zero] at h
  have h := lowerWord_mul_adE_eq hC hind hq hpath hsq' hi hne
  rw [← hn, ← hc, hZ, Adjoint.adE_apply, ← he] at h
  set P := toLoop C q (k C q (-1) i) with hPdef
  set T := e * E - (c : ℂ) • (E * e) with hT
  have hR : (e * (E * K) - E * K * e) * P = T * (K * P) := by
    rw [mul_assoc E K e, hKe, hT, mul_smul_comm, ← mul_assoc, ← mul_assoc]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  have hKP : K * P * E = ((c⁻¹ : ℂˣ) : ℂ) • (E * (K * P)) := by
    rw [mul_assoc K P, hkE, mul_smul_comm, ← mul_assoc, hKE, smul_mul_assoc, smul_smul, mul_assoc,
      ← Units.val_mul]
    congr 2
    rw [mul_comm c⁻¹ c⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have hKT : K * T = ((c⁻¹ : ℂˣ) : ℂ) • (T * K) := by
    have h1 : K * (e * E) = ((c⁻¹ : ℂˣ) : ℂ) • (e * E * K) := by
      rw [← mul_assoc, hKe, smul_mul_assoc, mul_assoc, hKE, mul_smul_comm, smul_smul, mul_assoc,
        ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    have h2 : K * (E * e) = ((c⁻¹ : ℂˣ) : ℂ) • (E * e * K) := by
      rw [← mul_assoc, hKE, smul_mul_assoc, mul_assoc, hKe, mul_smul_comm, smul_smul, mul_assoc,
        ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [hT, mul_sub, mul_smul_comm, h1, h2, sub_mul, smul_mul_assoc, smul_sub, smul_comm]
  have hL : E * K * (T * (K * P)) = ((c⁻¹ : ℂˣ) : ℂ) • (E * T * (K * (K * P))) := by
    rw [mul_assoc E K, ← mul_assoc K T, hKT, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  have hR' : T * (K * P) * (E * K) = ((c⁻¹ : ℂˣ) : ℂ) • (T * E * (K * (K * P))) := by
    have hPK : K * P * K = K * (K * P) := by
      rw [mul_assoc]
      congr 1
      rw [hPdef, hK, ← map_mul, ← map_mul]
      congr 1
      exact (commute_k_kWeight (-1) i _).eq
    rw [mul_assoc T, ← mul_assoc (K * P), hKP, smul_mul_assoc, mul_smul_comm, mul_assoc E, hPK,
      ← mul_assoc]
  have hX : IsUnit (K * (K * P)) :=
    hKu.mul (hKu.mul (((kUnit C q i)⁻¹).isUnit.map (toLoop C q)))
  rw [hR, hL, hR', smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
    ← sub_eq_zero, ← smul_mul_assoc, ← sub_mul, hX.mul_left_eq_zero] at h
  have hq2 : qBinomial c 2 1 = (c : ℂ) + ((c⁻¹ : ℂˣ) : ℂ) := by simp [qBinomial, add_comm]
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, qBinomial_zero_right,
    qBinomial_self, hq2, pow_zero, pow_one, pow_two, one_mul, mul_one, Nat.sub_zero,
    Nat.sub_self, show 2 - 1 = 1 from rfl, one_smul]
  rw [hT] at h
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc] at h
  simp only [← mul_assoc]
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    (-1 : ℂ) • h

end GarsideBaxter.Borel
