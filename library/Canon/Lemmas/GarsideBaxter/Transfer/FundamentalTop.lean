/-
The two top weight spaces of a fundamental module.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.PlusSeries
import Canon.Lemmas.GarsideBaxter.Prefundamental.RootProduct
import Canon.Lemmas.GarsideBaxter.Prefundamental.StableMonomials
import Canon.Lemmas.QuantumAffine.CharacterPushforward
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep

/-!
# The top of a fundamental module

The fundamental module with highest monomial `Y_{l,b}` has one line of weight `ω_l`, on `v`, and
one of weight `ω_l - α_l`, on `v₂`: the modes `x^-_{j,r}`, `j ≠ l`, kill `v`, while `x^-_{l,r}`
sends `v` to `(b q_l)^r v₂` and `x^+_{l,r}` sends `v₂` back to `(b q_l)^r v`. The only monomial of
weight `ω_l - α_l` is `Y_{l,b} A_{l,b q_l}⁻¹`.

## Main statements

* `GarsideBaxter.Transfer.exists_fundamentalTop`.
* `GarsideBaxter.Transfer.eq_sub_aExponent_of_monomialWeight`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- A lowering mode lowers the weight by a simple root. -/
theorem xMinus_smul_mem_weightSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] (i : I) (r : ℤ)
    {y : I → ℤ} {u : V} (hu : u ∈ QuantumAffine.weightSpace C q V y) :
    x C q (-1) i r • u ∈ QuantumAffine.weightSpace C q V (fun j => y j - C.cartan j i) := by
  intro j
  rw [← mul_smul, k_mul_x, smul_assoc, mul_smul, hu j, ← smul_comm, smul_smul, ← Units.val_mul,
    ← zpow_add]
  simp only [Units.val_neg, Units.val_one, neg_one_mul, ← sub_eq_neg_add]
  exact (smul_comm _ _ _)

/-- The words of length `k` in the lowering modes on a weight vector have the weights lowered by
`k` simple roots. -/
theorem layer_le_iSup_weightSpace (V : TypeOneModule C q) (hq : ¬ IsOfFinOrder q) {y : I → ℤ}
    {v : V} (hv : v ∈ QuantumAffine.weightSpace C q V y) (k : ℕ) :
    (loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)).layer v k ≤
      ⨆ n ∈ {n : I → ℕ | ∑ i, n i = k},
        QuantumAffine.weightSpace C q V (y - C.toWeight fun i => (n i : ℤ)) := by
  induction k with
  | zero =>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_iSup_of_mem 0
      (Submodule.mem_iSup_of_mem (by simp) ?_))
    rwa [show (fun i => ((0 : I → ℕ) i : ℤ)) = 0 from rfl, C.toWeight_zero, sub_zero]
  | succ k ih =>
    refine LoopAction.lowered_le _ fun i r u hu => ?_
    refine Submodule.mem_comap.1
      ((ih.trans (iSup₂_le fun n hn w hw => Submodule.mem_comap.2 ?_)) hu)
    refine Submodule.mem_iSup_of_mem (n + Pi.single i 1) (Submodule.mem_iSup_of_mem ?_ ?_)
    · change ∑ j, (n + Pi.single i 1 : I → ℕ) j = k + 1
      rw [← hn]
      simp [Finset.sum_add_distrib]
    · change x C q (-1) i r • w ∈ _
      convert xMinus_smul_mem_weightSpace i r hw using 2
      funext j
      rw [show (fun a => ((n + Pi.single i 1 : I → ℕ) a : ℤ)) =
        (fun a => (n a : ℤ)) + Pi.single i 1 by
          funext a; simp [Pi.single_apply, apply_ite (Nat.cast : ℕ → ℤ)],
        C.toWeight_add]
      simp [ChevalleyTriples.toWeight_single_apply]
      ring

/-- **The top of a fundamental module.** With `β = b q_l`, a fundamental module of `Y_{l,b}` has
vectors `v`, `v₂` spanning its spaces of weight `ω_l`, `ω_l - α_l`, on which the raising and
lowering modes act as stated, `v` having the ℓ-weight of `Y_{l,b}`. -/
theorem exists_fundamentalTop (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {l : I} {b : ℂˣ}
    {V : TypeOneModule C q} (hV : IsKirillovReshetikhin C q V l 1 b) :
    ∃ v v₂ : V, v ≠ 0 ∧ v₂ ≠ 0 ∧
      QuantumAffine.weightSpace C q V (Pi.single l 1) = ℂ ∙ v ∧
      QuantumAffine.weightSpace C q V (Pi.single l 1 - C.toWeight (Pi.single l 1)) = ℂ ∙ v₂ ∧
      (∀ j r, x C q 1 j r • v = 0) ∧
      (∀ j, j ≠ l → ∀ r, x C q (-1) j r • v = 0) ∧
      (∀ r : ℤ, x C q (-1) l r • v = ((b * qPow C q l : ℂˣ) : ℂ) ^ r • v₂) ∧
      (∀ r : ℤ, x C q 1 l r • v₂ = ((b * qPow C q l : ℂˣ) : ℂ) ^ r • v) ∧
      ∀ j (n : ℕ), phi C q 1 j n • v =
        PowerSeries.coeff n (Baxter.monomialLWeight C q (Finsupp.single (l, b) 1) j) • v := by
  have hsimple := hV.2.2.1
  have hY : stringExponent (qPow C q l) l 1 b = Finsupp.single (l, b) 1 := by
    simp [stringExponent]
  obtain ⟨m, v, -, hv0, hv, hvp, hm⟩ := exists_highest_hasTopMonomial hC hq V
  have htop := hasTopMonomial_of_isKirillovReshetikhin hC hq hV
  rw [← htop.eq_of_coeff_ne_zero hC hq hm (by rw [hm.1]; exact one_ne_zero)
    (by rw [htop.1]; exact one_ne_zero)] at hv
  set A := loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)
  set β : ℂˣ := b * qPow C q l with hβ
  have hd : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0 := qPow_sub_inv_ne_zero hq
  have hd' : ∀ i, (q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹ ≠ 0 := fun i =>
    sub_inv_pow_ne_zero hq (C.d_pos i)
  -- the commutators on `v`
  have hraise : ∀ i t j r, x C q 1 i t • x C q (-1) j r • v =
      if i = l ∧ j = l then (β : ℂ) ^ (t + r) • v else 0 := by
    intro i t j r
    change A.xPlus i t (A.xMinus j r v) = _
    rcases eq_or_ne i j with rfl | hij
    · have h := LinearMap.congr_fun (isFull_loopAction V.typeOne.1 hd i t r) v
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, End.mul_apply] at h
      rw [show A.xPlus i t v = 0 from hvp i t, map_zero, sub_zero] at h
      refine smul_right_injective V (hd' i) (h.trans ?_)
      have hdiff : cartanDifference A.cartan i (t + r) v =
          ((if 0 ≤ t + r then monomialEigen C.d q (stringExponent (qPow C q l) l 1 b)
              (.inl (i, (t + r).toNat)) else 0) -
            (if t + r ≤ 0 then monomialEigen C.d q (stringExponent (qPow C q l) l 1 b)
              (.inr (i, (-(t + r)).toNat)) else 0)) • v := by
        unfold cartanDifference
        split_ifs <;> simp [hv, sub_smul]
      change cartanDifference A.cartan i (t + r) v = _
      rw [hdiff]
      rcases eq_or_ne i l with rfl | hil
      · have he := eigen_string_difference C.d q i 1 b (t + r)
        rw [if_pos (show i = i ∧ i = i from ⟨rfl, rfl⟩)]
        simp only [qPow] at he ⊢
        rw [he, smul_smul, pow_one, Units.val_pow_eq_pow_val]
        congr 3
        rw [hβ, qPow, mul_one 2, sq, ← mul_assoc, mul_inv_cancel_right]
      · have he := eigen_string_of_ne C.d q (Ne.symm hil) 1 b
        rw [if_neg (show ¬ (i = l ∧ i = l) from fun h => hil h.1)]
        simp only [qPow] at he ⊢
        rw [smul_zero, (he _).1, (he _).2]
        refine (smul_eq_zero.2 (.inl ?_))
        rcases lt_trichotomy (t + r) 0 with h0 | h0 | h0
        · rw [if_neg h0.not_ge, if_pos h0.le, if_neg (by omega), sub_zero]
        · simp [h0]
        · rw [if_pos h0.le, if_neg h0.not_ge, if_neg (by omega), sub_zero]
    · rw [if_neg fun h => hij (h.1.trans h.2.symm)]
      have h := LinearMap.congr_fun (A.commutator_ne i j t r hij).eq v
      rw [End.mul_apply, End.mul_apply, show A.xPlus i t v = 0 from hvp i t, map_zero] at h
      exact h
  -- the vectors of length one are multiples of `v₂`
  set v₂ := x C q (-1) l 0 • v with hv₂
  have hker : ∀ u ∈ A.layer v 1, (∀ i t, x C q 1 i t • u = 0) → u = 0 := fun u hu hu' => by
    have h := A.iSup_layer_succ_inf_singularVectors C.cartan_diag C.cartan_nonpos C.d_pos hq
      hC.shortStrings hv hv0 (isSimple_loopAction V.typeOne.1 hd)
    rw [eq_bot_iff] at h
    exact (Submodule.mem_bot ℂ).mp
      (h ⟨le_iSup (fun k => A.layer v (k + 1)) 0 hu, A.mem_singularVectors.mpr hu'⟩)
  have hmem : ∀ j r, x C q (-1) j r • v ∈ A.layer v 1 := fun j r =>
    A.xMinus_mem_lowered (Submodule.mem_span_singleton_self v) j r
  have hlow : ∀ r : ℤ, x C q (-1) l r • v = (β : ℂ) ^ r • v₂ := fun r => by
    refine sub_eq_zero.1 (hker _ (sub_mem (hmem l r) (Submodule.smul_mem _ _ (hmem l 0)))
      fun i t => ?_)
    rw [smul_sub, smul_comm (x C q 1 i t) ((β : ℂ) ^ r), hraise, hv₂, hraise]
    split_ifs
    · rw [smul_smul, ← zpow_add₀ β.ne_zero, add_zero, add_comm r t, sub_self]
    · rw [smul_zero, sub_zero]
  have hoff : ∀ j, j ≠ l → ∀ r, x C q (-1) j r • v = 0 := fun j hj r =>
    hker _ (hmem j r) fun i t => by rw [hraise, if_neg fun h => hj h.2]
  have hback : ∀ r : ℤ, x C q 1 l r • v₂ = (β : ℂ) ^ r • v := fun r => by
    rw [hv₂, hraise, if_pos ⟨rfl, rfl⟩, add_zero]
  have hv₂0 : v₂ ≠ 0 := fun h => hv0 (by
    have h0 := hback 0
    rwa [h, smul_zero, zpow_zero, one_smul, eq_comm] at h0)
  have hphi : ∀ j (n : ℕ), phi C q 1 j n • v =
      PowerSeries.coeff n (Baxter.monomialLWeight C q (Finsupp.single (l, b) 1) j) • v := by
    intro j n
    rw [Baxter.coeff_monomialLWeight, ← hY, ← hv (.inl (j, n))]
    simp [A, loopAction, phiMode]
  -- the weights
  have hvw : v ∈ QuantumAffine.weightSpace C q V (Pi.single l 1) := fun j => by
    have h := hphi j 0
    rw [Nat.cast_zero, phi_zero, Baxter.coeff_monomialLWeight, monomialEigen_zero_mode,
      monomialWeight_single] at h
    exact h
  have hspan : ∀ (y : I → ℤ) (w : V),
      (∀ k, A.layer v k ≤ (ℂ ∙ w) ⊔ ⨆ (z) (_ : z ≠ y), QuantumAffine.weightSpace C q V z) →
      w ∈ QuantumAffine.weightSpace C q V y → QuantumAffine.weightSpace C q V y = ℂ ∙ w := by
    intro y w hk hw
    refine le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hw)
    have h := A.iSup_layer_eq_top hd' hv hvp hv0 (isSimple_loopAction V.typeOne.1 hd)
    obtain ⟨a, ha, c, hc, rfl⟩ :=
      Submodule.mem_sup.1 ((h ▸ iSup_le hk : (⊤ : Submodule ℂ V) ≤ _) (Submodule.mem_top (x := u)))
    have haw := (Submodule.span_singleton_le_iff_mem _ _).2 hw ha
    have hc0 : c = 0 := Submodule.disjoint_def.1
      (QuantumAffine.iSupIndep_weightSpace (fun i hf => hq (hf.of_pow (C.d_pos i).ne')) y) c
      ((Submodule.add_mem_iff_right _ haw).1 hu) hc
    rwa [hc0, add_zero]
  have hlayer : ∀ (y : I → ℤ) (k : ℕ) (w : V),
      (∀ n : I → ℕ, ∑ i, n i = k → Pi.single l 1 - C.toWeight (fun i => (n i : ℤ)) ≠ y) →
      A.layer v k ≤ (ℂ ∙ w) ⊔ ⨆ (z) (_ : z ≠ y), QuantumAffine.weightSpace C q V z :=
    fun y k w h => (layer_le_iSup_weightSpace V hq hvw k).trans
      ((iSup₂_le fun n hn =>
        le_biSup (QuantumAffine.weightSpace C q V) (h n hn)).trans le_sup_right)
  refine ⟨v, v₂, hv0, hv₂0, hspan _ _ (fun k => ?_) hvw, hspan _ _ (fun k => ?_) ?_, hvp, hoff,
    hlow, hback, hphi⟩
  · rcases k with _ | k
    · exact le_sup_left
    refine hlayer _ _ _ fun n hn h => ?_
    have h0 := congrFun (hC.toWeight_injective
      ((sub_eq_self.1 h).trans C.toWeight_zero.symm))
    have : ∑ i, n i = 0 := Finset.sum_eq_zero fun i _ => by simpa using h0 i
    omega
  · rcases eq_or_ne k 1 with rfl | hk
    · refine (A.lowered_le fun j r u hu => ?_).trans le_sup_left
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [map_smul]
      refine Submodule.smul_mem _ c ?_
      change x C q (-1) j r • v ∈ ℂ ∙ v₂
      rcases eq_or_ne j l with rfl | hj
      · exact Submodule.mem_span_singleton.2 ⟨_, (hlow r).symm⟩
      · rw [hoff j hj]; exact zero_mem _
    refine hlayer _ _ _ fun n hn h => hk ?_
    have h0 := hC.toWeight_injective (sub_right_injective h)
    have : ∑ i, (n i : ℤ) = 1 := by
      rw [show (fun i => (n i : ℤ)) = Pi.single l 1 from h0]; simp
    rw [← hn]
    exact_mod_cast this
  · have h := xMinus_smul_mem_weightSpace l 0 hvw
    convert h using 2
    funext j
    simp [ChevalleyTriples.toWeight_single_apply]

/-- The only monomial of weight `ω_l - α_l` in a fundamental module. -/
theorem eq_sub_aExponent_of_monomialWeight (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {l : I}
    {b : ℂˣ} {V : TypeOneModule C q} (hV : IsKirillovReshetikhin C q V l 1 b)
    {m : I × ℂˣ →₀ ℤ} (hm : (QuantumAffine.qCharacter C q V).coeff m ≠ 0)
    (hw : monomialWeight m = Pi.single l 1 - C.toWeight (Pi.single l 1)) :
    m = Finsupp.single (l, b) 1 - aExponent C q l (b * qPow C q l) := by
  have hY : stringExponent (qPow C q l) l 1 b = Finsupp.single (l, b) 1 := by
    simp [stringExponent]
  have hweight : (fun j => C.cartan j l) = C.toWeight (Pi.single l 1) := by
    funext j; rw [ChevalleyTriples.toWeight_single_apply]
  have hne : m ≠ Finsupp.single (l, b) 1 := by
    rintro rfl
    rw [monomialWeight_single] at hw
    have h := congrFun hw l
    simp [ChevalleyTriples.toWeight_single_apply, C.cartan_diag] at h
  obtain ⟨-, y, hy, rfl⟩ := (qCharacter_kirillovReshetikhin hC hq hV).2 m hm (hY ▸ hne)
  obtain ⟨β, rfl⟩ := exists_aProduct_of_mem_lowerCone hy
  rw [map_add, map_sub, map_neg, hY, monomialWeight_single, monomialWeight_aExponent, hweight,
    monomialWeight_aProduct, add_eq_left, neg_eq_zero] at hw
  have hβ : β = 0 := by
    have h0 := hC.toWeight_injective (a₁ := fun i => (β.mapDomain Prod.fst i : ℤ)) (a₂ := 0) (by
      rw [C.toWeight_zero, ← hw]
      funext j
      simp [C.toWeight_apply, mul_comm])
    ext p
    have h1 := congrFun h0 p.1
    simp only [Finsupp.mapDomain, Finsupp.sum, Pi.zero_apply, Nat.cast_eq_zero,
      Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at h1
    by_contra hp
    exact hp (by simpa using h1 p (Finsupp.mem_support_iff.2 hp))
  rw [hY, hβ, aProduct, Finsupp.sum_zero_index, neg_zero, add_zero]
  congr 2
  rw [mul_one 2, sq, ← mul_assoc, mul_inv_cancel_right]

end GarsideBaxter.Transfer
