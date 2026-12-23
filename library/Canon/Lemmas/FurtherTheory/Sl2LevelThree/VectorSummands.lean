/-
The simple summands of the tensor powers of the vector module of quantum sl₂.
-/
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Decomposition
import Canon.Lemmas.QuantumInvariant.TypeACabling.IdempotentModule
import Canon.Lemmas.QuantumInvariant.LowestWeight
import Canon.Lemmas.QuantumInvariant.Modules

/-!
# The summands of the tensor powers of the vector module

The simple summands of the `m`-th tensor power of the vector module of quantum `sl₂` have highest
weights `μ ≤ m` of the parity of `m`, and one of them has the highest weight `m`.

## Main results

* `FurtherTheory.Sl2LevelThree.exists_vectorSummands`.
-/

namespace FurtherTheory.Sl2LevelThree

open QuantumGroup QuantumInvariant IsLinkValue CartanDatum

variable {K : Type*} [Field K] {s : Kˣ}
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K}

/-- The weight of a word in the two letters is the length less twice the number of the second
letter. -/
theorem wordWeight_sl2 {m : ℕ} (g : Fin m → Fin 2) :
    wordWeight g = fun _ : Fin 1 =>
      (m : ℤ) - 2 * ((Finset.univ.filter fun j => g j = 1).card : ℤ) := by
  funext i
  fin_cases i
  simp only [wordWeight, Finset.sum_apply, typeAWeight_apply]
  have h : ∀ a : Fin 2, ((Pi.single a 1 : Fin 2 → ℤ) (0 : Fin 1).castSucc -
      (Pi.single a 1 : Fin 2 → ℤ) (0 : Fin 1).succ) = 1 - 2 * (if a = 1 then 1 else 0) := by
    decide
  refine (Finset.sum_congr rfl fun j _ => h (g j)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- **The summands of a tensor power of the vector module.** -/
theorem exists_vectorSummands (h2 : (2 : K) ≠ 0) (hs : ¬ IsOfFinOrder s)
    (hK : ∀ i, ρ (Uq.K K _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((s ^ (typeA 1).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : Kˣ) : K))
    (m : ℕ) :
    ∃ (p : ℕ) (μ : Fin p → ℕ) (d : Fin p → ℕ)
      (ρ' : ∀ j, Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
        Matrix (Fin (d j)) (Fin (d j)) K)
      (A : ∀ j, Matrix (Fin m → Fin 2) (Fin (d j)) K)
      (B : ∀ j, Matrix (Fin (d j)) (Fin m → Fin 2) K),
      (∀ j, 0 < d j) ∧
      (∀ j, IsHighestWeightSum (typeA 1) s (ρ' j) fun _ _ => (μ j : ℤ)) ∧
      (∀ j, B j * A j = 1) ∧ (∀ i j, i ≠ j → B i * A j = 0) ∧ ∑ j, A j * B j = 1 ∧
      (∀ j u, tensorPowRep (typeA 1) s ρ m u * A j = A j * ρ' j u) ∧
      (∀ j, μ j ≤ m ∧ μ j % 2 = m % 2) ∧ ∃ j, μ j = m := by
  classical
  have hC := isFiniteType_typeA 1
  have hq : ∀ k : ℕ, k ≠ 0 → (s ^ (typeA 1).index) ^ k ≠ 1 := fun k hk =>
    pow_index_pow_ne_one (typeA 1) s hC hs k hk
  set T := tensorPowRep (typeA 1) s ρ m with hT
  obtain ⟨p, lam, d, ρ', A, B, hd, hhw, hBA, horth, hsum, hint, hx⟩ :=
    exists_decomposition h2 hC hq (iSup_weightVectors_word s ρ hK m)
  -- a weight vector has the weight of each word in its support
  have hsupp : ∀ {ν : Fin 1 → ℤ} {x : (Fin m → Fin 2) → K}, IsWeightVector (typeA 1) s T ν x →
      ∀ g, x g ≠ 0 → ν = wordWeight g := by
    intro ν x hν g hg
    funext i
    have hd1 : ((typeA 1).d i : ℤ) = 1 := rfl
    have hcol : ∀ f, (T (Uq.K K _ _ (Finsupp.single i 1))) g f =
        if f = g then (((s ^ (typeA 1).index) ^ wordWeight g i : Kˣ) : K) else 0 := fun f => by
      have h := congrFun (isWeightVector_word s ρ hK f i) g
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hd1, one_mul]
        at h
      rw [h]
      split_ifs with hfg
      · rw [hfg, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne (Ne.symm hfg), mul_zero]
    have h := congrFun (hν i) g
    rw [Pi.smul_apply, smul_eq_mul, hd1, one_mul, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single g (fun f _ hf => by rw [hcol, if_neg hf, zero_mul])
        (fun h => absurd (Finset.mem_univ g) h), hcol, if_pos rfl] at h
    have hv := Units.ext (mul_right_cancel₀ hg h)
    by_contra hne
    have key : ∀ k : ℤ, (s ^ (typeA 1).index) ^ k = 1 → k = 0 := by
      intro k hk
      by_contra hk0
      refine hq k.natAbs (Int.natAbs_ne_zero.2 hk0) ?_
      rcases Int.natAbs_eq k with h' | h' <;> rw [h'] at hk
      · simpa using hk
      · simpa using hk
    exact hne (sub_eq_zero.1 (key _ (by rw [zpow_sub, hv, mul_inv_cancel]))).symm
  have hlam : ∀ j, ∃ k : ℕ, lam j = (fun _ => (k : ℤ)) ∧ k ≤ m ∧ k % 2 = m % 2 := by
    intro j
    obtain ⟨x, hx0, hxw, hxs⟩ := hx j
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hx0
    have hw := hsupp hxw g hg
    have hnn := nonneg_of_isWeightVector_of_isSingular hq (iSup_weightVectors_word s ρ hK m)
      hx0 hxw hxs 0
    rw [hw, wordWeight_sl2] at hnn
    beta_reduce at hnn
    refine ⟨((m : ℤ) - 2 * ((Finset.univ.filter fun j => g j = 1).card : ℤ)).toNat, ?_, ?_, ?_⟩
    · rw [hw, wordWeight_sl2]
      funext _
      rw [Int.toNat_of_nonneg hnn]
    · omega
    · omega
  choose μ hμ hμle hμpar using hlam
  refine ⟨p, μ, d, ρ', A, B, hd, fun j => hμ j ▸ hhw j, hBA, horth, hsum, hint,
    fun j => ⟨hμle j, hμpar j⟩, ?_⟩
  -- the word in the first letter only has weight `m`
  set x₀ : (Fin m → Fin 2) → K := Pi.single (fun _ => 0) 1 with hx₀
  have hx₀w : IsWeightVector (typeA 1) s T (fun _ => (m : ℤ)) x₀ := by
    have h := isWeightVector_word s ρ hK (fun _ : Fin m => (0 : Fin 2))
    rwa [wordWeight_sl2, show (Finset.univ.filter fun _ : Fin m => (0 : Fin 2) = 1) = ∅ from
      Finset.filter_eq_empty_iff.2 fun _ _ => by decide, Finset.card_empty, Nat.cast_zero,
      mul_zero, sub_zero] at h
  obtain ⟨j, hj⟩ : ∃ j, (B j).mulVec x₀ ≠ 0 := by
    by_contra hne
    push Not at hne
    have h : x₀ = 0 := by
      rw [← Matrix.one_mulVec x₀, ← hsum, Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← Matrix.mulVec_mulVec, hne, Matrix.mulVec_zero]
    simpa [hx₀] using congrFun h (fun _ => 0)
  refine ⟨j, ?_⟩
  have hintB : ∀ u, B j * T u = ρ' j u * B j := fun u => by
    calc B j * T u = B j * (T u * ∑ i, A i * B i) := by rw [hsum, Matrix.mul_one]
      _ = ∑ i, B j * A i * (ρ' i u * B i) := by
        rw [Matrix.mul_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Matrix.mul_assoc (T u), hint i u]
        simp only [Matrix.mul_assoc]
      _ = ρ' j u * B j := by
        rw [Finset.sum_eq_single j (fun i _ hi => by
          rw [horth j i (Ne.symm hi), Matrix.zero_mul]) (fun h => absurd (Finset.mem_univ j) h),
          hBA, Matrix.one_mul]
  have hne : weightVectors (typeA 1) s (ρ' j) (fun _ => (m : ℤ)) ≠ ⊥ := fun hbot => hj
    ((Submodule.eq_bot_iff _).1 hbot _ fun i => by
      rw [Matrix.mulVec_mulVec, ← hintB, ← Matrix.mulVec_mulVec, hx₀w i, Matrix.mulVec_smul])
  obtain ⟨β, hβ, hm⟩ := exists_toWeight_of_weightVectors_ne_bot hq (hμ j ▸ hhw j) hne
  have h0 := congrFun hm 0
  have hc : (typeA 1).cartan = !![2] := by decide
  simp [CartanDatum.toWeight, CartanDatum.simpleRoot, hc] at h0
  have hβ0 : (0 : ℤ) ≤ β 0 := hβ 0
  have := hμle j
  omega

end FurtherTheory.Sl2LevelThree
