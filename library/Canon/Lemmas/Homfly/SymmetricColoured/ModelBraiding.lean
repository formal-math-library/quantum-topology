/-
The braiding of the monomial model of the symmetric powers.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Model
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The braiding of the monomial model

The braiding of the module `Homfly.SymColour.symRep m n s` is `s ^ (-n²)` times the braiding
`Homfly.SymColour.symBraid` of monomials, and its inverse is `s ^ (n²)` times `symBraidInv`:
both commute with the `F_i` and agree on `x^a ⊗ x_0^n`.  So the operator of a braid word is
`s ^ (-n² writhe)` times `symWord`.

## Main results

* `Homfly.SymColour.braiding_symRep_apply`, `braiding_symRep_inv_apply`.
* `Homfly.SymColour.wordOp_symRep_apply`.
-/

noncomputable section

open Finsupp (single)
open QuantumGroup QuantumInvariant QuantumGroup.CartanDatum
open scoped Matrix Kronecker

namespace Homfly.SymColour

variable {K : Type*} [Field K] {m n : ℕ}

/-! ### Pairs of monomials -/

variable (m n) in
/-- The coordinates of a combination of pairs of monomials at the pairs of indices. -/
def pairVec : ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) →ₗ[K] (Mono m n × Mono m n → K) :=
  LinearMap.pi fun r => Finsupp.lapply (r.1.1, r.2.1)

/-- The value of `pairVec`. -/
theorem pairVec_apply (g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) (r : Mono m n × Mono m n) :
    pairVec m n g r = g (r.1.1, r.2.1) :=
  rfl

/-- A pair of indices gives the basis vector. -/
theorem pairVec_single (a b : Mono m n) (c : K) :
    pairVec m n (single (a.1, b.1) c) = Pi.single (a, b) c := by
  funext r
  rw [pairVec_apply, Finsupp.single_apply, Pi.single_apply]
  exact if_congr ⟨fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h.symm))
    (Subtype.ext (congrArg Prod.snd h.symm)), fun h => by rw [h]⟩ rfl rfl

/-- Lowering after raising. -/
theorem lowerMono_raiseMono {i : ℕ} {b : ℕ →₀ ℕ} (h : b (i + 1) ≠ 0) :
    lowerMono i (raiseMono i b) = b := by
  have h1 : raiseMono i b i ≠ 0 := by
    simp [raiseMono]
  exact occ_injective (by rw [occ_lowerMono h1, occ_raiseMono h, add_sub_cancel_right])

/-- Raising after lowering. -/
theorem raiseMono_lowerMono {i : ℕ} {b : ℕ →₀ ℕ} (h : b i ≠ 0) :
    raiseMono i (lowerMono i b) = b := by
  have h1 : lowerMono i b (i + 1) ≠ 0 := by
    simp [lowerMono]
  exact occ_injective (by rw [occ_raiseMono h1, occ_lowerMono h, sub_add_cancel])

/-- Raising adds a box to the colour raised to. -/
theorem raiseMono_apply_self (i : ℕ) (b : ℕ →₀ ℕ) : raiseMono i b i = b i + 1 := by
  simp [raiseMono]

section Intertwine

variable (s : Kˣ)


/-- An entry of `F_i`. -/
theorem symRep_F_apply (i : Fin m) (r c : Mono m n) :
    symRep m n s (Uq.F K _ _ i) r c =
      if r.1 = lowerMono i c.1 then qInt (s ^ (typeA m).index) (c.1 (i : ℕ)) else 0 := by
  classical
  rw [symRep_F, monoF, Matrix.shiftMatrix, Matrix.of_apply]
  by_cases h : c.1 (i : ℕ) = 0
  · simp only [Mono.vec, occ, h, Nat.cast_zero, qInt_zero]
    split_ifs <;> rfl
  · have h1 : occ c.1 + -stepVec (i : ℕ) = occ (lowerMono i c.1) := by
      rw [occ_lowerMono h, sub_eq_add_neg]
    rw [Mono.vec, Mono.vec, h1]
    exact if_congr occ_injective.eq_iff rfl rfl

/-- An entry of `K_i⁻¹`. -/
theorem symRep_K_neg_apply (i : Fin m) (r c : Mono m n) :
    symRep m n s (Uq.K K _ _ (-single i 1)) r c =
      if r = c then (((s ^ (typeA m).index) ^ (-rootDegree i c.1) : Kˣ) : K) else 0 := by
  classical
  rw [symRep_K_neg, monoK, Matrix.shiftMatrix, Matrix.of_apply]
  refine if_congr (by rw [add_zero, Mono.vec_injective.eq_iff]) ?_ rfl
  rw [rootDegree, neg_one_mul]
  rfl

/-- **The coordinates intertwine `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` with `lowerPair`.** -/
theorem tensorF_mulVec_pairVec (i : Fin m) (g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :
    tensorF (typeA m) s (symRep m n s) i *ᵥ pairVec m n g =
      pairVec m n (lowerPair (s ^ (typeA m).index) (i : ℕ) g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, Matrix.mulVec_add, hf, hg]
  | single p c =>
    obtain ⟨a, b⟩ := p
    funext r
    rw [pairVec_apply, lowerPair, Finsupp.linearCombination_single, smul_add, Finsupp.add_apply,
      Finsupp.smul_single, Finsupp.smul_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hab : a ∈ (Finset.range (m + 1)).finsuppAntidiag n ∧
        b ∈ (Finset.range (m + 1)).finsuppAntidiag n
    · rw [show (single (a, b) c) = single ((⟨a, hab.1⟩ : Mono m n).1, (⟨b, hab.2⟩ : Mono m n).1) c
        from rfl, pairVec_single, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, tensorF,
        Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, symRep_F_apply,
        symRep_F_apply, symRep_K_neg_apply, Matrix.one_apply]
      simp only [op_smul_eq_smul, smul_eq_mul, Prod.mk.injEq, Subtype.ext_iff, ite_mul, mul_ite,
        one_mul, zero_mul, mul_zero, ← ite_and, mul_add]
      congr 1
      · exact if_congr (by grind) rfl rfl
      · exact if_congr (by grind) rfl rfl
    · have h0 : pairVec m n (single (a, b) c) = 0 := by
        funext x
        rw [pairVec_apply, Finsupp.single_apply, if_neg, Pi.zero_apply]
        intro h
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
        exact hab ⟨h1 ▸ x.1.2, h2 ▸ x.2.2⟩
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
      symm
      refine (add_eq_zero_iff_eq_neg.2 ?_)
      have hmem : ∀ {x : ℕ →₀ ℕ}, x (i : ℕ) ≠ 0 → ∀ y : Mono m n, lowerMono i x = y.1 →
          x ∈ (Finset.range (m + 1)).finsuppAntidiag n := by
        intro x hx y hy
        rw [← raiseMono_lowerMono hx, hy]
        refine raiseMono_mem y ?_
        rw [← hy]
        simp [lowerMono]
      split_ifs with h1 h2
      · by_cases ha : a (i : ℕ) = 0 <;> by_cases hb : b (i : ℕ) = 0
        · simp [ha, hb]
        · exact absurd ⟨(show a = r.1.1 from congrArg Prod.fst h2) ▸ r.1.2, hmem hb _ (congrArg
              Prod.snd h2)⟩ hab
        · exact absurd ⟨hmem ha _ (congrArg Prod.fst h1), (show b = r.2.1 from congrArg Prod.snd
              h1) ▸ r.2.2⟩ hab
        · exact absurd ⟨hmem ha _ (congrArg Prod.fst h1), (show b = r.2.1 from congrArg Prod.snd
              h1) ▸ r.2.2⟩ hab
      · by_cases ha : a (i : ℕ) = 0
        · simp [ha]
        · exact absurd ⟨hmem ha _ (congrArg Prod.fst h1), (show b = r.2.1 from congrArg Prod.snd
              h1) ▸ r.2.2⟩ hab
      · rename_i h2
        by_cases hb : b (i : ℕ) = 0
        · simp [hb]
        · exact absurd ⟨(show a = r.1.1 from congrArg Prod.fst h2) ▸ r.1.2, hmem hb _ (congrArg
              Prod.snd h2)⟩ hab
      · simp

end Intertwine

/-! ### The combinations stay among the indices -/

/-- The pairs of indices. -/
def pairSupported (K : Type*) [Field K] (m n : ℕ) :
    Submodule K ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :=
  Finsupp.supported K K {p | p.1 ∈ (Finset.range (m + 1)).finsuppAntidiag n ∧
    p.2 ∈ (Finset.range (m + 1)).finsuppAntidiag n}

/-- A pair of indices with its coefficient. -/
theorem single_mem_pairSupported {a b : ℕ →₀ ℕ}
    (ha : a ∈ (Finset.range (m + 1)).finsuppAntidiag n)
    (hb : b ∈ (Finset.range (m + 1)).finsuppAntidiag n) (c : K) :
    single (a, b) c ∈ pairSupported K m n :=
  Finsupp.single_mem_supported K c ⟨ha, hb⟩

variable (v : Kˣ)

/-- `lowerPair` keeps the combinations of indices. -/
theorem lowerPair_mem {i : ℕ} (hi : i < m) {g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K}
    (hg : g ∈ pairSupported K m n) : lowerPair v i g ∈ pairSupported K m n := by
  rw [lowerPair, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun p hp => Submodule.smul_mem _ _ ?_
  obtain ⟨ha, hb⟩ := (Finsupp.mem_supported K g).1 hg (Finsupp.mem_support_iff.2 hp)
  refine add_mem ?_ ?_
  · by_cases h : p.1 i = 0
    · simp [h]
    · exact single_mem_pairSupported (lowerMono_mem hi ⟨_, ha⟩ h) hb _
  · by_cases h : p.2 i = 0
    · simp [h]
    · exact single_mem_pairSupported ha (lowerMono_mem hi ⟨_, hb⟩ h) _

/-- The colour raised from lies below the last colour. -/
theorem lastStep_lt (b : Mono m n) (h : ¬ b.1.support ⊆ {0}) : lastStep b.1 < m := by
  by_contra hc
  exact apply_lastStep_succ_ne_zero h (b.apply_eq_zero (by omega))

/-- The braiding of two indices is a combination of pairs of indices. -/
theorem symBraid_mem (a b : Mono m n) : symBraid v a.1 b.1 ∈ pairSupported K m n := by
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraid]
    split_ifs with hb
    · exact single_mem_pairSupported b.2 a.2 _
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      let b' : Mono m n := ⟨_, raiseMono_mem b hr⟩
      refine Submodule.smul_mem _ _ (sub_mem (lowerPair_mem v hi (ih _ hlt a b' rfl)) ?_)
      by_cases ha : a.1 (lastStep b.1) = 0
      · simp [ha]
      · exact Submodule.smul_mem _ _ (ih _ hlt ⟨_, lowerMono_mem hi a ha⟩ b' rfl)

/-- The inverse braiding of two indices is a combination of pairs of indices. -/
theorem symBraidInv_mem (b a : Mono m n) : symBraidInv v b.1 a.1 ∈ pairSupported K m n := by
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraidInv]
    split_ifs with hb
    · exact single_mem_pairSupported a.2 b.2 _
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      let b' : Mono m n := ⟨_, raiseMono_mem b hr⟩
      refine Submodule.smul_mem _ _ (sub_mem (lowerPair_mem v hi (ih _ hlt b' a rfl)) ?_)
      by_cases ha : a.1 (lastStep b.1) = 0
      · simp [ha]
      · exact Submodule.smul_mem _ _ (ih _ hlt b' ⟨_, lowerMono_mem hi a ha⟩ rfl)

/-! ### The braiding -/

section Braiding

variable (s : Kˣ) (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin m)}
  (hw₀ : (typeA m).IsLongestWord w₀)

/-- The braiding of the monomial model with itself along a word. -/
abbrev symBraiding (n : ℕ) (s : Kˣ) (w₀ : List (Fin m)) :
    Matrix (Mono m n × Mono m n) (Mono m n × Mono m n) K :=
  braiding (typeA m) s (symRep m n s) (symRep m n s) w₀


include hs in
/-- The parameter of the quantum group is not a root of unity. -/
theorem not_isOfFinOrder_index : ¬ IsOfFinOrder (s ^ (typeA m).index) := fun h => by
  obtain ⟨j, hj, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs j hj.ne' h1

include hs hw₀ in
/-- The braiding commutes with the lowering operators and has the triangular values. -/
theorem isBraiding_symRep : IsBraiding (typeA m) s (symRep m n s) (symBraiding n s w₀) :=
  isBraiding_braiding (typeA m) s (pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs) _ _
    (isHighestWeightSum_symRep s (not_isOfFinOrder_index s hs)) w₀ hw₀

/-- An index with boxes in the colour `0` only is the highest one. -/
theorem eq_top_of_support {b : Mono m n} (h : b.1.support ⊆ {0}) : b = Mono.top m n := by
  by_contra hb
  obtain ⟨i, hi⟩ := exists_apply_succ_ne_zero hb
  have := Finset.mem_singleton.1 (h (Finsupp.mem_support_iff.2 hi))
  omega

include hs hw₀ in
/-- The braiding on a monomial times the highest one. -/
theorem braiding_mulVec_single_top (a : Mono m n) :
    (symBraiding n s w₀) *ᵥ Pi.single (a, Mono.top m n) 1 =
      ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) • (((s ^ (typeA m).index) ^ ((a.1 0 : ℤ) * n) : Kˣ) : K) •
        Pi.single (Mono.top m n, a) 1 := by
  have h := (isBraiding_symRep s hs hw₀ (n := n)).2.2.2 _ _ _ _ (isWeightVector_single s a)
    (isWeightVector_single s (Mono.top m n)) (isSingular_single_top s)
  have h1 : ∀ x y : Mono m n, (fun p : Mono m n × Mono m n =>
      (Pi.single x 1 : Mono m n → K) p.1 * (Pi.single y 1 : Mono m n → K) p.2) =
      Pi.single (x, y) 1 := by
    intro x y
    funext p
    simp only [Pi.single_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, ← ite_and]
  rw [h1, h1] at h
  rw [h, smul_smul, ← Units.val_mul, ← zpow_mul, ← zpow_add, monoWeight, monoWeight,
    scaledWeightForm_typeAWeight, index_typeA]
  have hsum : ∀ x : Mono m n, ∑ j : Fin (m + 1), x.vec (j : ℕ) = (n : ℤ) := by
    intro x
    rw [Fin.sum_univ_eq_sum_range fun j => x.vec j]
    have h2 := (Finset.mem_finsuppAntidiag.1 x.2).1
    simp only [Mono.vec, occ]
    exact_mod_cast h2
  have hdot : ∑ j : Fin (m + 1), a.vec (j : ℕ) * (Mono.top m n).vec (j : ℕ) =
      (a.1 0 : ℤ) * n := by
    rw [Finset.sum_eq_single 0]
    · simp [Mono.vec, Mono.top, occ]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [Mono.vec, Mono.top, occ, Ne.symm hj']
    · simp
  rw [hsum, hsum, hdot]
  congr 4
  ring

include hs hw₀ in
/-- **The braiding of the monomial model.** -/
theorem braiding_mulVec_single (a b : Mono m n) :
    (symBraiding n s w₀) *ᵥ Pi.single (a, b) 1 =
      ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) • pairVec m n (symBraid (s ^ (typeA m).index) a.1 b.1) := by
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraid]
    split_ifs with hb
    · obtain rfl := eq_top_of_support hb
      rw [braiding_mulVec_single_top s hs hw₀, pairVec_single, ← Pi.single_smul, ← Pi.single_smul,
        smul_eq_mul, smul_eq_mul, mul_one]
      simp only [Mono.top, Finsupp.single_eq_same, ← Pi.single_smul, smul_eq_mul]
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      set i : ℕ := lastStep b.1 with hidef
      let b' : Mono m n := ⟨_, raiseMono_mem b hr⟩
      have hne : qInt (s ^ (typeA m).index) (b'.1 i) ≠ 0 := qInt_ne_zero (not_isOfFinOrder_index s
          hs)
        (by simp [b', raiseMono_apply_self]; omega)
      have hF := congrArg (fun X => X *ᵥ Pi.single (a, b') 1)
        ((isBraiding_symRep s hs hw₀ (n := n)).2.1 ⟨i, hi⟩)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih _ hlt a b' rfl, Matrix.mulVec_smul,
        tensorF_mulVec_pairVec, ← pairVec_single a b' (1 : K), tensorF_mulVec_pairVec] at hF
      simp only [lowerPair, Finsupp.linearCombination_single, one_smul, map_add] at hF
      have hlow : lowerMono i b'.1 = b.1 := lowerMono_raiseMono hr
      simp only [lowerPair, map_smul, map_sub]
      rw [← pairVec_single a b (1 : K)]
      rw [hlow] at hF
      have hsplit : ∀ (x y : ℕ →₀ ℕ) (c : K), pairVec m n (single (x, y) c) =
          c • pairVec m n (single (x, y) (1 : K)) := fun x y c => by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsplit (lowerMono _ _), hsplit a.1, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul] at hF
      have hlow2 : (qInt (s ^ (typeA m).index) (a.1 i) * (((s ^ (typeA m).index) ^ (-rootDegree i
          b'.1) : Kˣ) : K)) •
          ((symBraiding n s w₀) *ᵥ pairVec m n (single (lowerMono i a.1, b'.1) (1 : K))) =
          (qInt (s ^ (typeA m).index) (a.1 i) * (((s ^ (typeA m).index) ^ (-rootDegree i b'.1) :
              Kˣ) : K)) •
            ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) •
              pairVec m n (symBraid (s ^ (typeA m).index) (lowerMono i a.1) b'.1) := by
        by_cases ha : a.1 i = 0
        · simp [ha]
        · have hm := lowerMono_mem hi a ha
          rw [← ih _ hlt ⟨_, hm⟩ b' rfl, ← pairVec_single ⟨_, hm⟩ b' (1 : K)]
      rw [hlow2] at hF
      have hfin : (qInt (s ^ (typeA m).index) (b'.1 i)) • ((symBraiding n s w₀) *ᵥ pairVec m n
          (single (a.1, b.1) (1 : K))) =
          ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) •
              pairVec m n (lowerPair (s ^ (typeA m).index) i (symBraid (s ^ (typeA m).index) a.1
                  b'.1)) -
            (qInt (s ^ (typeA m).index) (a.1 i) * (((s ^ (typeA m).index) ^ (-rootDegree i b'.1) :
                Kˣ) : K)) •
              ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) •
                pairVec m n (symBraid (s ^ (typeA m).index) (lowerMono i a.1) b'.1) :=
        eq_sub_of_add_eq' hF
      rw [← inv_smul_smul₀ hne ((symBraiding n s w₀) *ᵥ _), hfin, smul_sub, smul_sub, smul_sub]
      simp only [smul_smul, lowerPair, b']
      congr 1
      · rw [mul_comm]
      · congr 1
        ring

include hs hw₀ in
/-- The braiding on `symBraidInv`. -/
theorem braiding_mulVec_symBraidInv (b a : Mono m n) :
    (symBraiding n s w₀) *ᵥ pairVec m n (symBraidInv (s ^ (typeA m).index) b.1 a.1) =
      ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) • Pi.single (b, a) 1 := by
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraidInv]
    split_ifs with hb
    · obtain rfl := eq_top_of_support hb
      rw [pairVec_single, ← mul_one ((((s ^ (typeA m).index) ^ (-((a.1 0 : ℤ) * _)) : Kˣ)) : K), ←
          smul_eq_mul,
        Pi.single_smul, Matrix.mulVec_smul, braiding_mulVec_single_top s hs hw₀, smul_smul,
        smul_smul, mul_comm _ ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K), mul_assoc, ← Units.val_mul,
        ← zpow_add]
      simp [Mono.top]
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      set i : ℕ := lastStep b.1 with hidef
      let b' : Mono m n := ⟨_, raiseMono_mem b hr⟩
      have hne : qInt (s ^ (typeA m).index) (b'.1 i) ≠ 0 := qInt_ne_zero (not_isOfFinOrder_index s
          hs)
        (by simp [b', raiseMono_apply_self]; omega)
      have hF := congrArg (fun X => X *ᵥ pairVec m n (symBraidInv (s ^ (typeA m).index) b'.1 a.1))
        ((isBraiding_symRep s hs hw₀ (n := n)).2.1 ⟨i, hi⟩)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih _ hlt b' a rfl, Matrix.mulVec_smul,
        tensorF_mulVec_pairVec, ← pairVec_single b' a (1 : K), tensorF_mulVec_pairVec] at hF
      simp only [lowerPair, Finsupp.linearCombination_single, one_smul, map_add] at hF
      have hlow : lowerMono i b'.1 = b.1 := lowerMono_raiseMono hr
      rw [hlow] at hF
      simp only [lowerPair, map_smul, map_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      rw [hF]
      have hlow2 : qInt (s ^ (typeA m).index) (a.1 i) • ((symBraiding n s w₀) *ᵥ pairVec m n
          (symBraidInv (s ^ (typeA m).index) b'.1 (lowerMono i a.1))) =
          ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) •
            pairVec m n (single (b'.1, lowerMono i a.1) (qInt (s ^ (typeA m).index) (a.1 i))) := by
        by_cases ha : a.1 i = 0
        · simp [ha]
        · have hm := lowerMono_mem hi a ha
          rw [ih _ hlt b' ⟨_, hm⟩ rfl, smul_comm, ← pairVec_single b' ⟨_, hm⟩ (1 : K), ← map_smul,
            Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hlow2, ← smul_sub, add_sub_cancel_right, smul_comm, pairVec_single, ← Pi.single_smul,
        smul_eq_mul]
      congr 2
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul, ← Units.val_mul, ← zpow_add]
      simp

include hs hw₀ in
/-- **The entries of the braiding.** -/
theorem braiding_symRep_apply (r c : Mono m n × Mono m n) :
    (symBraiding n s w₀) r c = ((s ^ (-((n : ℤ) ^ 2)) : Kˣ) : K) * symBraid (s ^ (typeA m).index)
        c.1.1 c.2.1 (r.1.1, r.2.1) := by
  have h := congrFun (braiding_mulVec_single s hs hw₀ c.1 c.2) r
  rwa [Matrix.mulVec_single_one] at h

include hs hw₀ in
/-- **The entries of the inverse of the braiding.** -/
theorem braiding_symRep_inv_apply (r c : Mono m n × Mono m n) :
    (symBraiding n s w₀)⁻¹ r c = ((s ^ ((n : ℤ) ^ 2) : Kˣ) : K) * symBraidInv (s ^ (typeA m).index)
        c.1.1 c.2.1 (r.1.1, r.2.1) := by
  let X : Matrix (Mono m n × Mono m n) (Mono m n × Mono m n) K := Matrix.of fun r c =>
    ((s ^ ((n : ℤ) ^ 2) : Kˣ) : K) * symBraidInv (s ^ (typeA m).index) c.1.1 c.2.1 (r.1.1, r.2.1)
  have hX : (symBraiding n s w₀) * X = 1 := by
    ext r c
    have hcol : X.col c = ((s ^ ((n : ℤ) ^ 2) : Kˣ) : K) •
        pairVec m n (symBraidInv (s ^ (typeA m).index) c.1.1 c.2.1) := rfl
    rw [← Matrix.col_apply ((symBraiding n s w₀) * X), ← Matrix.mulVec_single_one, ←
        Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, hcol, Matrix.mulVec_smul,
      braiding_mulVec_symBraidInv s hs hw₀, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul, Pi.single_apply, Matrix.one_apply]
  rw [Matrix.inv_eq_right_inv hX]
  rfl

/-! ### Braid words -/

/-- The state of monomials of a tuple of indices. -/
def stateVal {k : ℕ} (f : Fin k → Mono m n) : Fin k → ℕ →₀ ℕ :=
  fun j => (f j).1

/-- A state determines the indices. -/
theorem stateVal_injective {k : ℕ} :
    Function.Injective (stateVal : (Fin k → Mono m n) → Fin k → ℕ →₀ ℕ) :=
  fun _ _ h => funext fun j => Subtype.ext (congrFun h j)

include hs hw₀ in
/-- A letter on the states. -/
theorem siteOp_symRep_apply {k : ℕ} (l : Fin (k - 1) × Bool) (f g : Fin k → Mono m n) :
    IsLinkValue.siteOp l.1 (if l.2 then (symBraiding n s w₀) else (symBraiding n s w₀)⁻¹) f g =
      ((s ^ ((if l.2 then -1 else 1) * (n : ℤ) ^ 2) : Kˣ) : K) *
        symSite (s ^ (typeA m).index) l (single (stateVal g) 1) (stateVal f) := by
  have hLR : siteLeft l ≠ siteRight l := fun h => by
    have := congrArg Fin.val h
    simp [siteLeft, siteRight] at this
  let upd : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) → Fin k → ℕ →₀ ℕ := fun p =>
    Function.update (Function.update (stateVal g) (siteLeft l) p.1) (siteRight l) p.2
  have hupd : Function.Injective upd := fun p p' h => by
    have h1 := congrFun h (siteLeft l)
    have h2 := congrFun h (siteRight l)
    simp [upd, Function.update_of_ne hLR] at h1 h2
    exact Prod.ext h1 h2
  rw [symSite, Finsupp.linearCombination_single, one_smul]
  simp only [IsLinkValue.siteOp, Matrix.of_apply]
  split_ifs with hfg hl
  all_goals try
    have hf : stateVal f = upd ((f (siteLeft l)).1, (f (siteRight l)).1) := by
      funext j
      by_cases hR : j = siteRight l
      · subst hR; simp [upd, stateVal]
      · by_cases hL : j = siteLeft l
        · subst hL; simp [upd, stateVal, Function.update_of_ne hLR]
        · simp only [upd, stateVal, Function.update_of_ne hR, Function.update_of_ne hL]
          rw [hfg j (fun h => hL (Fin.ext h)) (fun h => hR (Fin.ext h))]
  · rw [hf, Finsupp.mapDomain_apply hupd, braiding_symRep_apply s hs hw₀, neg_one_mul]
    rfl
  · rw [hf, Finsupp.mapDomain_apply hupd, braiding_symRep_inv_apply s hs hw₀, one_mul]
    rfl
  all_goals
    rw [Finsupp.mapDomain_of_notMem_range, mul_zero]
    rintro ⟨p, hp⟩
    refine hfg fun j hL hR => Subtype.ext ?_
    have := congrFun hp j
    simp only at this
    rw [Function.update_of_ne (fun h => hR (congrArg Fin.val h)),
      Function.update_of_ne (fun h => hL (congrArg Fin.val h))] at this
    exact this.symm

/-- A combination of states is the sum over the tuples of indices, if it is supported on them. -/
theorem eq_sum_single_stateVal {k : ℕ} (z : (Fin k → ℕ →₀ ℕ) →₀ K)
    (hz : ∀ e, z e ≠ 0 → ∀ j, e j ∈ (Finset.range (m + 1)).finsuppAntidiag n) :
    z = ∑ h : Fin k → Mono m n, z (stateVal h) • single (stateVal h) (1 : K) := by
  ext e
  rw [Finsupp.finsetSum_apply]
  by_cases he : ∀ j, e j ∈ (Finset.range (m + 1)).finsuppAntidiag n
  · rw [Finset.sum_eq_single (fun j => (⟨e j, he j⟩ : Mono m n))]
    · have : stateVal (fun j => (⟨e j, he j⟩ : Mono m n)) = e := rfl
      simp [this]
    · intro h _ hne
      have : stateVal h ≠ e := fun hh => hne (stateVal_injective hh)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero fun h _ => ?_, by_contra fun hne => he (hz e hne)]
    have : stateVal h ≠ e := fun hh => he fun j => hh ▸ (h j).2
    simp [this]

/-- A letter keeps the states among the indices. -/
theorem symSite_mem {k : ℕ} (l : Fin (k - 1) × Bool) (g : Fin k → Mono m n)
    (e : Fin k → ℕ →₀ ℕ) (he : symSite v l (single (stateVal g) 1) e ≠ 0) (j : Fin k) :
    e j ∈ (Finset.range (m + 1)).finsuppAntidiag n := by
  classical
  rw [symSite, Finsupp.linearCombination_single, one_smul] at he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 he))
  have hp' : p.1 ∈ (Finset.range (m + 1)).finsuppAntidiag n ∧
      p.2 ∈ (Finset.range (m + 1)).finsuppAntidiag n := by
    split_ifs at hp
    · exact (Finsupp.mem_supported K _).1 (symBraid_mem v _ _) hp
    · exact (Finsupp.mem_supported K _).1 (symBraidInv_mem v _ _) hp
  rw [Function.update_apply, Function.update_apply]
  split_ifs
  · exact hp'.2
  · exact hp'.1
  · exact (g j).2

/-- The writhe of a word with one more letter. -/
theorem wordWrithe_letter_cons {k : ℕ} (l : Fin (k - 1) × Bool) (u : List (Fin (k - 1) × Bool)) :
    wordWrithe (l :: u) = (if l.2 then 1 else -1) + wordWrithe u := by
  unfold wordWrithe
  rw [Braid.BraidGroup.toAdd_exponentSum_mk, Braid.BraidGroup.toAdd_exponentSum_mk,
    List.countP_cons, List.countP_cons]
  cases l.2 <;> simp <;> ring

include hs hw₀ in
/-- **The operator of a braid word on the monomial model.** -/
theorem wordOp_symRep_apply {k : ℕ} (u : List (Fin (k - 1) × Bool)) (f g : Fin k → Mono m n) :
    IsLinkValue.wordOp (symBraiding n s w₀) u f g = ((s ^ (-((n : ℤ) ^ 2) * wordWrithe u) : Kˣ) :
        K) *
      symWord (s ^ (typeA m).index) u (single (stateVal g) 1) (stateVal f) := by
  induction u generalizing f g with
  | nil =>
    have h : wordWrithe ([] : List (Fin (k - 1) × Bool)) = 0 := by
      unfold wordWrithe
      rw [Braid.BraidGroup.toAdd_exponentSum_mk]
      simp
    rw [IsLinkValue.wordOp, symWord, Matrix.one_apply, h, mul_zero, zpow_zero, Units.val_one,
      one_mul, LinearMap.id_apply, Finsupp.single_apply]
    exact if_congr ⟨fun h => h ▸ rfl, fun h => (stateVal_injective h).symm⟩ rfl rfl
  | cons l u ih =>
    rw [IsLinkValue.wordOp, symWord, Matrix.mul_apply, LinearMap.comp_apply]
    conv_rhs => rw [eq_sum_single_stateVal (symSite (s ^ (typeA m).index) l (single (stateVal g) 1))
      fun e he => symSite_mem _ l g e he]
    rw [map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ih f h, siteOp_symRep_apply s hs hw₀, map_smul, Finsupp.smul_apply, smul_eq_mul,
      wordWrithe_letter_cons, mul_add, zpow_add, Units.val_mul]
    have hexp : (if l.2 then (-1 : ℤ) else 1) * (n : ℤ) ^ 2 =
        -((n : ℤ) ^ 2) * if l.2 then 1 else -1 := by
      split_ifs <;> ring
    rw [hexp]
    ring

end Braiding

end Homfly.SymColour
