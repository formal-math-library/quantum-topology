/-
The crossing of two bundles minus its inverse.
-/
import Canon.Lemmas.LMOV.Congruence.Strata
import Canon.Lemmas.LMOV.Congruence.BlockExpectation
import Canon.Lemmas.LMOV.Congruence.StandardTrace
import Canon.Lemmas.LMOV.Cable.Moves

/-!
# The skein difference of the crossing of two bundles

With `n = m + 1`, `B` the crossing of two bundles of `n` strands and `FT` the full twist of one,
`B - B⁻¹` is `-(-z) ^ n • (FT⁻¹ ⊗ 1) M` plus a twisted Casimir sum, `M` the sum `∑ X_w ⊗ X_(w⁻¹)`,
when the Casimir sums on fewer than `n` strands take the value `1`.  The two terms are the parts
of `B - B⁻¹` in the stratum `0` and in the middle strata; the part in the top stratum vanishes.

* `LMOV.Congruence.exists_bundleCross_sub_inv`.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Finset
open Braid Braid.BraidGroup ArtinFamily

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The permutation of an Artin generator. -/
theorem toPerm_σNat_eq_adjSwap {N k : ℕ} (h : k < N) :
    toPerm (N + 1) (σNat (N + 1) k) = Garside.Perm.adjSwap (⟨k, h⟩ : Fin N) :=
  Equiv.ext fun x => Fin.ext (by rw [toPerm_σNat_apply_val (by omega), Garside.Perm.adjSwap_val])

/-- **The crossing of bundles is the crossing along its permutation.** -/
theorem bundleCross_eq_permCross {N : ℕ} : ∀ {a b : ℕ}, a + b ≤ N + 1 →
    (bundleCross s (N + 1) a b : Hk s (N + 1)) =
      permCross s (toPerm (N + 1) (blockProd (σNat (N + 1)) a b))
  | 0, b, _ => by
    rw [bundleCross, blockProd_zero_left, map_one, map_one, Units.val_one, permCross_one]
  | a + 1, b, h => by
    have ih := bundleCross_eq_permCross (N := N) (a := a) (b := b) (by omega)
    rw [bundleCross] at ih ⊢
    rw [blockProd_succ_left]
    suffices H : ∀ d j, j + d = b →
        (crossHom s (N + 1) (blockProd (σNat (N + 1)) a b *
          descProd (shift (a + j) (σNat (N + 1))) d) : Hk s (N + 1)) =
        permCross s (toPerm (N + 1) (blockProd (σNat (N + 1)) a b *
          descProd (shift (a + j) (σNat (N + 1))) d)) by
      simpa using H b 0 (Nat.zero_add b)
    intro d
    induction d with
    | zero => intro j _; simpa using ih
    | succ d ihd =>
      intro j hj
      have hd := ihd (j + 1) (by omega)
      simp only [descProd_succ_eq, shift_shift, shift_apply, Nat.add_zero, ← mul_assoc,
        show a + j + 1 = a + (j + 1) from Nat.add_assoc a j 1]
      rw [map_mul, Units.val_mul, hd,
        map_mul (toPerm (N + 1)) (blockProd (σNat (N + 1)) a b *
          descProd (shift (a + (j + 1)) (σNat (N + 1))) d),
        toPerm_σNat_eq_adjSwap (show a + j < N by omega),
        σNat_of_lt (show a + j < N + 1 - 1 by omega), crossHom, BraidGroup.lift_σ, crossUnit_val]
      refine permCross_mul_adjSwap_of_lt s ?_
      rw [Fin.lt_def, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        toPerm_blockProd_apply_val (by omega), toPerm_blockProd_apply_val (by omega),
        toPerm_descProd_shift_apply_val (by omega), toPerm_descProd_shift_apply_val (by omega),
        Fin.val_castSucc, Fin.val_succ]
      simp only
      split_ifs <;> omega

variable {m : ℕ}

/-- The crossing of two bundles carries the elements on the bundles to each other. -/
theorem bundleCross_mul_onBundles (x y : Hk s (m + 1)) :
    (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val * onBundles s x y =
      onBundles s y x * (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val := by
  have h := σNat_rel ((m + 1) + (m + 1))
  rw [bundleCross, onBundles, onBundles, ← mul_assoc,
    Cable.crossHom_mul_slot s (o := m + 1) (o' := 0) _ (by omega) (by omega) (fun j hj => by
      rw [Nat.zero_add]
      exact h.mul_blockProd (m := m + 1) (n := m + 1) hj (by omega)) x,
    mul_assoc, Cable.crossHom_mul_slot s (o := 0) (o' := m + 1) _ (by omega) (by omega)
      (fun j hj => by
        rw [Nat.zero_add]
        exact h.mul_blockProd' (m := m + 1) (n := m + 1) hj (by omega)) y,
    ← mul_assoc, (commute_slot _ _ (le_of_eq (Nat.zero_add _)) y x).eq]

/-- So does the inverse crossing. -/
theorem bundleCross_inv_mul_onBundles (x y : Hk s (m + 1)) :
    (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val * onBundles s x y =
      onBundles s y x * (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, bundleCross_mul_onBundles,
    Units.mul_inv_cancel_right]

theorem onBundles_one_left (b : Hk s (m + 1)) :
    onBundles s 1 b = slot _ _ ((m + 1) + (m + 1)) (m + 1) b := by
  rw [onBundles, slot_one s (by omega), one_mul]

theorem onBundles_one_right (a : Hk s (m + 1)) :
    onBundles s a 1 = slot _ _ ((m + 1) + (m + 1)) 0 a := by
  rw [onBundles, slot_one s (p := m + 1) le_rfl, mul_one]

/-- The full twist of a bundle is central. -/
theorem commute_bundleTwist_inv (x : Hk s (m + 1)) :
    Commute (bundleTwist s (m + 1))⁻¹.val x := by
  refine Commute.units_inv_left ?_
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => exact Algebra.commute_algebraMap_right r _
  | gen i =>
    have hc : Garside.ascProd (σNat (m + 1)) (m + 1 - 1) ^ (m + 1) ∈
        Subgroup.center (BraidGroup (m + 1)) := by
      have := torusBraid_mul_mem_center (m + 1) 1
      rwa [torusBraid_eq_ascProd_zpow, mul_one, zpow_natCast] at this
    have e := congrArg (fun g => (crossHom s (m + 1) g : Hk s (m + 1)))
      (Subgroup.mem_center_iff.1 hc (σ i))
    simp only [map_mul, map_pow, Units.val_mul] at e
    have h : ((crossHom s (m + 1) (σ i) : (Hk s (m + 1))ˣ) : Hk s (m + 1)) =
        ((s⁻¹ : Rˣ) : R) • T _ _ i := by
      rw [crossHom, BraidGroup.lift_σ]
      rfl
    rw [h, smul_mul_assoc, mul_smul_comm, ← Units.smul_def, ← Units.smul_def,
      smul_left_cancel_iff] at e
    exact e.symm
  | add x y hx hy => exact hx.add_right hy
  | mul x y hx hy => exact hx.mul_right hy

/-- The elements on one bundle are in the algebra of the crossings inside the bundles. -/
theorem slot_mem_blockAlg {p : ℕ} (h : p + (m + 1) ≤ m + 1 + m + 1) (hp : p = 0 ∨ p = m + 1)
    (x : Hk s (m + 1)) : slot _ _ (m + 1 + m + 1) p x ∈ blockAlg (s := s) (m := m) := by
  rw [slot_of_le _ _ h]
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => simp only [AlgHom.commutes, Subalgebra.algebraMap_mem]
  | gen i =>
    have hi := i.isLt
    rw [← slot_of_le _ _ h, slot_T _ _ h,
      show (T _ _ (⟨p + i.val, by omega⟩ : Fin (m + 1 + m)) : Hk s (m + 1 + m + 1)) =
        (s : R) • permCross s (Garside.Perm.adjSwap (⟨p + i.val, by omega⟩ : Fin (m + 1 + m))) by
      rw [← crossUnit_val]
      show _ = (s : R) • (((s⁻¹ : Rˣ) : R) • T _ _ _)
      rw [smul_smul, Units.mul_inv, one_smul]]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨⟨p + i.val, by omega⟩, by show p + i.val ≠ m; omega, rfl⟩
  | add x y hx hy => simp only [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => simp only [map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- The crossings along two permutations on the bundles. -/
theorem onBundles_permCross (u v : Equiv.Perm (Fin (m + 1))) :
    onBundles s (permCross s u) (permCross s v) =
      (permCross s (juxt u v) : Hk s (m + 1 + m + 1)) :=
  slot_mul_slot_permCross s u v

/-- The crossings along the permutations are a basis. -/
def permBasis : Module.Basis (Equiv.Perm (Fin (m + 1))) R (Hk s (m + 1)) :=
  .ofEquivFun
    { toFun := fun x w => stdTrace s (m + 1) (x * permCross s w⁻¹)
      map_add' := fun x y => funext fun w => by simp [add_mul]
      map_smul' := fun r x => funext fun w => by simp
      invFun := fun c => ∑ w, c w • permCross s w
      left_inv := sum_stdTrace_smul_permCross s
      right_inv := fun c => funext fun w => by
        simp [sum_mul, stdTrace_permCross_mul, inv_inj] }

theorem permBasis_apply (v : Equiv.Perm (Fin (m + 1))) :
    permBasis s v = permCross s v := by
  simp [permBasis, Pi.single_apply]

/-- The part in a stratum through the coefficients. -/
theorem proj_eq_sum (k : ℕ) (y : Hk s (m + 1 + m + 1)) :
    proj s (permBasis s) k y = ∑ w ∈ univ.filter (IsStratum k),
      stdTrace s _ (y * permCross s w⁻¹) • permCross s w := by
  conv_lhs => rw [← sum_stdTrace_smul_permCross s y]
  simp only [map_sum, map_smul, proj_permCross (permBasis_apply s), smul_ite, smul_zero,
    sum_filter]

/-- **The average of an element that crosses over** is a twisted Casimir sum. -/
theorem average_eq_bundleCasimir (k : ℕ) (h : Hk s (m + 1 + m + 1))
    {y : Hk s (m + 1 + m + 1)}
    (hy : ∀ a b : Hk s (m + 1), y * onBundles s a b = onBundles s b a * y) :
    average s (permBasis s) k h y =
      bundleCasimir s (h * proj s (permBasis s) k y) := by
  rw [average_apply, show side (m := m) = fun i => decide (i.val < m + 1) from rfl,
    sum_colourStab_juxt]
  refine sum_congr rfl fun p _ => ?_
  rw [juxt_inv, ← onBundles_permCross, ← onBundles_permCross, ← hy,
    proj_mul_of_mem (permBasis_apply s) k ?_ y]
  · simp only [mul_assoc]
  · exact Subalgebra.mul_mem _ (slot_mem_blockAlg s (by omega) (Or.inl rfl) _)
      (slot_mem_blockAlg (m := m) s le_rfl (Or.inr rfl) _)

/-- The crossing has no coefficient on the permutations of the bundles. -/
theorem stdTrace_bundleCross_mul (a b : Hk s (m + 1)) :
    stdTrace s ((m + 1) + (m + 1)) ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val *
      onBundles s a b) = 0 := by
  rw [← stdTrace_blockEps, onBundles, (commute_slot _ _ (le_of_eq (Nat.zero_add _)) a b).eq,
    ← mul_assoc, ← onBundles_one_left, bundleCross_mul_onBundles, onBundles_one_right,
    mul_assoc, blockEps_slot_mul, blockEps_mul_slot, blockEps_zero_bundleCross]
  simp

/-- The coefficients of the inverse crossing on the permutations of the bundles. -/
theorem stdTrace_bundleCross_inv_mul (a b : Hk s (m + 1)) :
    stdTrace s ((m + 1) + (m + 1)) ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val *
      onBundles s a b) =
      (-skeinZ s) ^ (m + 1) * stdTrace s (m + 1) ((bundleTwist s (m + 1))⁻¹.val * a * b) := by
  rw [← stdTrace_blockEps, onBundles, (commute_slot _ _ (le_of_eq (Nat.zero_add _)) a b).eq,
    ← mul_assoc, ← onBundles_one_left, bundleCross_inv_mul_onBundles, onBundles_one_right,
    mul_assoc, blockEps_slot_mul, blockEps_mul_slot, blockEps_zero_bundleCross_inv,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, stdTrace_comm]

theorem isStratum_zero_iff {w : Equiv.Perm (Fin (m + 1 + m + 1))} :
    IsStratum 0 w ↔ w ∈ colourStab (side (m := m)) := by
  simp [IsStratum, inStratum_zero, mem_colourStab]

/-- **The part of the skein difference in the stratum `0`.** -/
theorem proj_zero_sub :
    proj s (permBasis s) 0 ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
      (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val : Hk s (m + 1 + m + 1)) =
      (-(-skeinZ s) ^ (m + 1)) •
        (onBundles s (bundleTwist s (m + 1))⁻¹.val 1 * swapCasimir s m) := by
  rw [proj_eq_sum, filter_congr fun w _ => isStratum_zero_iff, filter_univ_mem,
    show side (m := m) = fun i => decide (i.val < m + 1) from rfl, sum_colourStab_juxt]
  have e : ∀ u v : Equiv.Perm (Fin (m + 1)),
      stdTrace s (m + 1 + m + 1)
        (((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
          (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val) *
            permCross s (juxt u v)⁻¹ : Hk s (m + 1 + m + 1)) •
          (permCross s (juxt u v) : Hk s (m + 1 + m + 1)) =
        (-(-skeinZ s) ^ (m + 1)) • (stdTrace s (m + 1)
          ((bundleTwist s (m + 1))⁻¹.val * permCross s u⁻¹ * permCross s v⁻¹) •
            onBundles s (permCross s u) (permCross s v)) := fun u v => by
    rw [juxt_inv, ← onBundles_permCross, ← onBundles_permCross, sub_mul, map_sub]
    change (stdTrace s ((m + 1) + (m + 1)) _ - stdTrace s ((m + 1) + (m + 1)) _) • _ = _
    rw [stdTrace_bundleCross_mul, stdTrace_bundleCross_inv_mul, zero_sub, smul_smul, neg_mul]
  rw [Fintype.sum_prod_type, sum_comm, swapCasimir, mul_sum, smul_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun v => ?_
  simp only [e, ← smul_sum]
  congr 1
  have e₁ : ∀ u : Equiv.Perm (Fin (m + 1)),
      stdTrace s (m + 1) ((bundleTwist s (m + 1))⁻¹.val * permCross s u⁻¹ * permCross s v⁻¹) •
        onBundles s (permCross s u) (permCross s v) =
      slot _ _ _ 0 (stdTrace s (m + 1) (permCross s v⁻¹ * (bundleTwist s (m + 1))⁻¹.val *
        permCross s u⁻¹) •
        permCross s u) * slot _ _ ((m + 1) + (m + 1)) (m + 1) (permCross s v) := fun u => by
    rw [slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega), map_smul, map_smul,
      ← slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega), smul_mul_assoc,
      stdTrace_comm s _ ((bundleTwist s (m + 1))⁻¹.val *
        permCross s u⁻¹) (permCross s v⁻¹), ← mul_assoc]
    rfl
  rw [sum_congr rfl fun u _ => e₁ u, ← sum_mul, ← slot_sum s (by omega),
    sum_stdTrace_smul_permCross, ← (commute_bundleTwist_inv s _).eq]
  simp only [onBundles, Equiv.inv_apply, inv_inv,
    slot_one s (show (m + 1) + (m + 1) ≤ _ from le_rfl),
    mul_one, slot_mul s (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega), mul_assoc]

/-- The permutation of the crossing of two bundles. -/
def blockSwap (m : ℕ) : Equiv.Perm (Fin (m + 1 + m + 1)) :=
  toPerm (m + 1 + m + 1) (blockProd (σNat (m + 1 + m + 1)) (m + 1) (m + 1))

theorem blockSwap_val (a : Fin (m + 1 + m + 1)) :
    (blockSwap m a).val = if a.val < m + 1 then a.val + (m + 1) else a.val - (m + 1) := by
  rw [blockSwap, toPerm_blockProd_apply_val (by omega)]
  split_ifs <;> omega

theorem blockSwap_inv : (blockSwap m)⁻¹ = blockSwap m := by
  refine inv_eq_of_mul_eq_one_right (Equiv.ext fun a => Fin.ext ?_)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, blockSwap_val, blockSwap_val]
  split_ifs <;> omega

theorem side_blockSwap (a : Fin (m + 1 + m + 1)) :
    side (m := m) (blockSwap m a) = !side a := by
  simp only [side, ← decide_not, decide_eq_decide, blockSwap_val]
  split_ifs <;> omega

/-- The crossing along a permutation in the top stratum factors through the block swap. -/
theorem permCross_mul_blockSwap {x : Equiv.Perm (Fin (m + 1 + m + 1))}
    (hx : x ∈ colourStab (side (m := m))) :
    permCross s x * permCross s (blockSwap m) = permCross s (x * blockSwap m) := by
  refine permCross_mul_colourStab s hasIntervalFibres_side (fun a b hs hab => ?_) hx
  rw [blockSwap_inv, Fin.lt_def, blockSwap_val, blockSwap_val]
  simp only [side, decide_eq_decide, Fin.lt_def] at hs hab
  split_ifs <;> omega

/-- **The crossing and its inverse agree in the top stratum.** -/
theorem proj_top_sub :
    proj s (permBasis s) (m + 1) ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
      (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val : Hk s (m + 1 + m + 1)) = 0 := by
  rw [proj_eq_sum]
  refine sum_eq_zero fun w hw => ?_
  rw [mem_filter] at hw
  have hw' : ∀ a, side (m := m) (w⁻¹ a) = !side a := fun a => by
    have := hw.2 (w⁻¹ a)
    rw [show w (w⁻¹ a) = a from w.apply_symm_apply a, inStratum_top] at this
    rw [← this]
  have hx : w⁻¹ * blockSwap m ∈ colourStab (side (m := m)) := mem_colourStab.2 fun a => by
    rw [Equiv.Perm.mul_apply, hw', side_blockSwap, Bool.not_not]
  have hb : blockSwap m * blockSwap m = 1 := by
    conv_lhs => arg 2; rw [← blockSwap_inv]
    exact mul_inv_cancel _
  have ex := permCross_mul_blockSwap s hx
  rw [mul_assoc, hb, mul_one] at ex
  have eB : (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1) : Hk s (m + 1 + m + 1)) =
      permCross s (blockSwap m) := bundleCross_eq_permCross s (N := m + 1 + m) (by omega)
  have h₁ : stdTrace s (m + 1 + m + 1)
      ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val *
        permCross s w⁻¹ : Hk s (m + 1 + m + 1)) =
        if w⁻¹ = blockSwap m then 1 else 0 := by
    rw [eB, stdTrace_permCross_mul, blockSwap_inv]
  have h₂ : stdTrace s (m + 1 + m + 1)
      ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val *
        permCross s w⁻¹ : Hk s (m + 1 + m + 1)) =
        if w⁻¹ = blockSwap m then 1 else 0 := by
    rw [← ex, ← eB, stdTrace_comm]
    erw [mul_assoc, Units.mul_inv, mul_one]
    have := stdTrace_permCross_mul s 1 (w⁻¹ * blockSwap m)
    rw [permCross_one, one_mul, inv_one] at this
    rw [this]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h, hb]⟩ rfl rfl
    rw [mul_eq_one_iff_eq_inv, blockSwap_inv] at h
    exact h
  rw [sub_mul, map_sub, h₁]
  erw [h₂]
  rw [sub_self, zero_smul]

/-- **The skein difference of two bundles.** -/
theorem exists_bundleCross_sub_inv (m : ℕ)
    (hh : ∀ a < m, ∃ h : Hk s (a + 1), casimir s h = 1) :
    ∃ h : Hk s ((m + 1) + (m + 1)),
      (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
          ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹ :
            (Hk s ((m + 1) + (m + 1)))ˣ).val =
        (-(-skeinZ s) ^ (m + 1)) •
          (onBundles s (bundleTwist s (m + 1))⁻¹.val 1 * swapCasimir s m) +
          bundleCasimir s h := by
  have hex : ∀ k, ∃ h : Hk s (m + 1 + m + 1), k ∈ Finset.Icc 1 m →
      ∑ x ∈ colourStab (stratumColour (m := m) k),
        permCross s x * h * permCross s x⁻¹ = 1 := fun k => by
    by_cases hk : k ∈ Finset.Icc 1 m
    · obtain ⟨h, e⟩ := exists_parabolic_eq_one s (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2 hh
      exact ⟨h, fun _ => e⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose hP hhP using hex
  let y : Hk s (m + 1 + m + 1) := (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
      (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val
  refine ⟨∑ k ∈ Finset.Icc 1 m, hP k * proj s (permBasis s) k y, ?_⟩
  have hy : ∀ a b : Hk s (m + 1), y * onBundles s a b = onBundles s b a * y := fun a b => by
    show ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
      (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val) * _ =
        _ * ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)).val -
          (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹.val)
    rw [sub_mul, mul_sub, bundleCross_mul_onBundles, bundleCross_inv_mul_onBundles]
  have e := sum_average_add_proj (permBasis_apply s) hP hhP y
  rw [sum_congr rfl fun k _ => average_eq_bundleCasimir s k (hP k) hy] at e
  erw [proj_zero_sub, proj_top_sub] at e
  rw [add_zero] at e
  refine e.symm.trans ((add_comm _ _).trans (congrArg₂ _ rfl ?_))
  simp only [bundleCasimir, mul_sum, sum_mul]
  exact sum_comm

end LMOV.Congruence

end
