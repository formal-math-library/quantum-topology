/-
The braiding of two quantum symmetric powers in monomials.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding
import Canon.Lemmas.Links2.Proofs.QuantumSymmetricPower.Monomial
import Canon.Lemmas.QuantumInvariant.BraidingTwoModules

/-!
# The braiding of quantum symmetric powers in monomials

The proofs on the HOMFLY polynomial coloured by symmetric powers define the braiding and its inverse
on pairs of monomials by recursions (`Homfly.SymColour.symBraid`, `symBraidInv`), for all numbers of
colours at once.  The official braiding `QuantumGroup.braiding` of two modules comes from the
universal R-matrix.  On the quantum symmetric powers of degrees `n` and `n'` of the vector
representation in `m + 1` variables they differ by the factor `s ^ (n n')`, where `s ^ D` is the
parameter of the quantum group and `s` is no root of unity.

## Main results

* `Published2.Links.SymColour.symBraid_eq_sum`: the braiding of two monomials.
* `Published2.Links.SymColour.braiding_mul_symBraidInv`: the inverse braiding.
* `Published2.Links.SymColour.symBraiding_eq`: the matrix of the braiding in the proofs.
-/

noncomputable section

open Finsupp (single)
open QuantumGroup QuantumInvariant QuantumGroup.CartanDatum
open Homfly.SymColour hiding qInt qInt_zero
open Published2.QuantumSymmetricPower
open scoped Matrix Kronecker

namespace Published2.Links.SymColour

variable {K : Type*} [Field K] {m n n' : ℕ}

variable (m n n') in
/-- The coordinates of a combination of pairs of monomials at the pairs of monomials of degrees `n`
and `n'`. -/
def pairCoords : ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) →ₗ[K] (Mono m n × Mono m n' → K) :=
  LinearMap.pi fun r => Finsupp.lapply (r.1.1, r.2.1)

/-- The value of `pairCoords`. -/
theorem pairCoords_apply (g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) (r : Mono m n × Mono m n') :
    pairCoords m n n' g r = g (r.1.1, r.2.1) :=
  rfl

/-- A pair of monomials gives the basis vector. -/
theorem pairCoords_single (a : Mono m n) (b : Mono m n') (c : K) :
    pairCoords m n n' (single (a.1, b.1) c) = Pi.single (a, b) c := by
  funext r
  rw [pairCoords_apply, Finsupp.single_apply, Pi.single_apply]
  exact if_congr ⟨fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h.symm))
    (Subtype.ext (congrArg Prod.snd h.symm)), fun h => by rw [h]⟩ rfl rfl

variable (s : Kˣ)

/-- The coordinates intertwine `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` with the lowering operator. -/
theorem mulVec_pairCoords (i : Fin m) (g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :
    (symRep m n s (Uq.F K _ _ i) ⊗ₖ symRep m n' s (Uq.K K _ _ (-single i 1)) +
        (1 : Matrix (Mono m n) (Mono m n) K) ⊗ₖ symRep m n' s (Uq.F K _ _ i)) *ᵥ
          pairCoords m n n' g =
      pairCoords m n n' (lowerPair (s ^ (typeA m).index) (i : ℕ) g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, Matrix.mulVec_add, hf, hg]
  | single p c =>
    obtain ⟨a, b⟩ := p
    funext r
    rw [pairCoords_apply, lowerPair, Finsupp.linearCombination_single, smul_add, Finsupp.add_apply,
      Finsupp.smul_single, Finsupp.smul_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hab : a ∈ (Finset.range (m + 1)).finsuppAntidiag n ∧
        b ∈ (Finset.range (m + 1)).finsuppAntidiag n'
    · rw [show (single (a, b) c) = single ((⟨a, hab.1⟩ : Mono m n).1, (⟨b, hab.2⟩ : Mono m n').1) c
        from rfl, pairCoords_single, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, symRep_F_apply,
        symRep_F_apply, symRep_K_neg_apply, Matrix.one_apply]
      simp only [op_smul_eq_smul, smul_eq_mul, Prod.mk.injEq, Subtype.ext_iff, ite_mul, mul_ite,
        one_mul, zero_mul, mul_zero, ← ite_and, mul_add]
      congr 1
      · exact if_congr (by grind) rfl rfl
      · exact if_congr (by grind) rfl rfl
    · have h0 : pairCoords m n n' (single (a, b) c) = 0 := by
        funext x
        rw [pairCoords_apply, Finsupp.single_apply, if_neg, Pi.zero_apply]
        intro h
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
        exact hab ⟨h1 ▸ x.1.2, h2 ▸ x.2.2⟩
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
      symm
      have hmem : ∀ {l : ℕ} {x : ℕ →₀ ℕ}, x (i : ℕ) ≠ 0 → ∀ y : Mono m l, lowerMono i x = y.1 →
          x ∈ (Finset.range (m + 1)).finsuppAntidiag l := by
        intro l x hx y hy
        rw [← raiseMono_lowerMono hx, hy]
        refine raiseMono_mem y ?_
        rw [← hy]
        simp [lowerMono]
      have e1 : (if (lowerMono i a, b) = (r.1.1, r.2.1) then
          c • (Homfly.SymColour.qInt (s ^ (typeA m).index) (a i) *
            (((s ^ (typeA m).index) ^ (-rootDegree i b) : Kˣ) : K)) else 0) = 0 := by
        split_ifs with h1
        · by_cases ha : a (i : ℕ) = 0
          · simp [ha]
          · exact absurd ⟨hmem ha _ (congrArg Prod.fst h1),
              (show b = r.2.1 from congrArg Prod.snd h1) ▸ r.2.2⟩ hab
        · rfl
      have e2 : (if (a, lowerMono i b) = (r.1.1, r.2.1) then
          c • Homfly.SymColour.qInt (s ^ (typeA m).index) (b i) else 0) = 0 := by
        split_ifs with h1
        · by_cases hb : b (i : ℕ) = 0
          · simp [hb]
          · exact absurd ⟨(show a = r.1.1 from congrArg Prod.fst h1) ▸ r.1.2,
              hmem hb _ (congrArg Prod.snd h1)⟩ hab
        · rfl
      rw [e1, e2, add_zero]

section Braiding

variable (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin m)} (hw₀ : (typeA m).IsLongestWord w₀)
include hs hw₀

/-- The braiding on a monomial times the highest one. -/
theorem braiding_mulVec_top (a : Mono m n) :
    braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀ *ᵥ Pi.single (a, Mono.top m n') 1 =
      ((s ^ (-((n : ℤ) * n')) : Kˣ) : K) •
        (((s ^ (typeA m).index) ^ ((a.1 0 : ℤ) * n') : Kˣ) : K) •
          Pi.single (Mono.top m n', a) 1 := by
  have hq := pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs
  have hW (l : ℕ) := (isHighestWeightSum_symRep (m := m) (n := l) s
    (not_isOfFinOrder_index s hs)).iSup_weightVectors_eq_top hq
  have h := braiding_mulVec_of_isSingular hq (hW n) (hW n') hw₀ (isWeightVector_single s a)
    (isWeightVector_single s (Mono.top m n')) (isSingular_single_top s)
  have h1 : ∀ {l l' : ℕ} (x : Mono m l) (y : Mono m l'), (fun p : Mono m l × Mono m l' =>
      (Pi.single x 1 : Mono m l → K) p.1 * (Pi.single y 1 : Mono m l' → K) p.2) =
      Pi.single (x, y) 1 := by
    intro l l' x y
    funext p
    simp only [Pi.single_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, ← ite_and]
  rw [h1, h1] at h
  rw [h, smul_smul, ← Units.val_mul, ← zpow_mul, ← zpow_add, monoWeight, monoWeight,
    scaledWeightForm_typeAWeight, index_typeA]
  have hsum : ∀ {l : ℕ} (x : Mono m l), ∑ j : Fin (m + 1), x.vec (j : ℕ) = (l : ℤ) := by
    intro l x
    rw [Fin.sum_univ_eq_sum_range fun j => x.vec j]
    have h2 := (Finset.mem_finsuppAntidiag.1 x.2).1
    simp only [Mono.vec, occ]
    exact_mod_cast h2
  have hdot : ∑ j : Fin (m + 1), a.vec (j : ℕ) * (Mono.top m n').vec (j : ℕ) =
      (a.1 0 : ℤ) * n' := by
    rw [Finset.sum_eq_single 0]
    · simp [Mono.vec, Mono.top, occ]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [Mono.vec, Mono.top, occ, Ne.symm hj']
    · simp
  rw [hsum, hsum, hdot]
  congr 4
  ring

/-- The braiding carries the operator of `F_i` to the operator of `F_i`. -/
theorem braiding_mulVec_lowerPair (i : Fin m) (g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :
    braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀ *ᵥ
        pairCoords m n n' (lowerPair (s ^ (typeA m).index) i g) =
      (symRep m n' s (Uq.F K _ _ i) ⊗ₖ symRep m n s (Uq.K K _ _ (-single i 1)) +
        (1 : Matrix (Mono m n') (Mono m n') K) ⊗ₖ symRep m n s (Uq.F K _ _ i)) *ᵥ
          (braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀ *ᵥ pairCoords m n n' g) := by
  have hq := pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs
  have hW (l : ℕ) := (isHighestWeightSum_symRep (m := m) (n := l) s
    (not_isOfFinOrder_index s hs)).iSup_weightVectors_eq_top hq
  rw [← mulVec_pairCoords, Matrix.mulVec_mulVec, braiding_mul_tensorF hq (hW n) (hW n') hw₀ i,
    Matrix.mulVec_mulVec]

/-- **The braiding on two monomials.** -/
theorem braiding_mulVec_single (a : Mono m n) (b : Mono m n') :
    braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀ *ᵥ Pi.single (a, b) 1 =
      ((s ^ (-((n : ℤ) * n')) : Kˣ) : K) •
        pairCoords m n' n (symBraid (s ^ (typeA m).index) a.1 b.1) := by
  set v := s ^ (typeA m).index
  set R := braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀
  set c := ((s ^ (-((n : ℤ) * n')) : Kˣ) : K)
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraid]
    split_ifs with hb
    · obtain rfl := eq_top_of_support hb
      rw [braiding_mulVec_top s hs hw₀, pairCoords_single, ← Pi.single_smul, ← Pi.single_smul,
        smul_eq_mul, smul_eq_mul, mul_one]
      simp only [Mono.top, Finsupp.single_eq_same, ← Pi.single_smul, smul_eq_mul]
      rfl
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      let b' : Mono m n' := ⟨_, raiseMono_mem b hr⟩
      have hne : Homfly.SymColour.qInt v (b'.1 (lastStep b.1)) ≠ 0 :=
        qInt_ne_zero (not_isOfFinOrder_index s hs) (by simp [b', raiseMono_apply_self]; omega)
      have hlow : lowerMono (lastStep b.1) b'.1 = b.1 := lowerMono_raiseMono hr
      have h := braiding_mulVec_lowerPair s hs hw₀ (n := n) (n' := n') ⟨lastStep b.1, hi⟩
        (single (a.1, b'.1) 1)
      rw [pairCoords_single, ih _ hlt a b' rfl, Matrix.mulVec_smul, mulVec_pairCoords,
        lowerPair_single, map_add, map_smul, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul] at h
      have hlow' : (Homfly.SymColour.qInt v (a.1 (lastStep b.1)) *
          ((v ^ (-rootDegree (lastStep b.1) b'.1) : Kˣ) : K)) •
            (R *ᵥ pairCoords m n n' (single (lowerMono (lastStep b.1) a.1, b'.1) 1)) =
          (Homfly.SymColour.qInt v (a.1 (lastStep b.1)) *
            ((v ^ (-rootDegree (lastStep b.1) b'.1) : Kˣ) : K)) •
              c • pairCoords m n' n (symBraid v (lowerMono (lastStep b.1) a.1) b'.1) := by
        by_cases ha : a.1 (lastStep b.1) = 0
        · simp [ha]
        · rw [← ih _ hlt ⟨_, lowerMono_mem hi a ha⟩ b' rfl, ← pairCoords_single]
      simp only [one_mul] at h
      rw [hlow', hlow, pairCoords_single] at h
      rw [← inv_smul_smul₀ hne (R *ᵥ _), eq_sub_of_add_eq' h]
      simp only [map_smul, map_sub]
      module

/-- **The braiding on the inverse braiding of two monomials.** -/
theorem braiding_mulVec_symBraidInv (b : Mono m n') (a : Mono m n) :
    braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀ *ᵥ
        pairCoords m n n' (symBraidInv (s ^ (typeA m).index) b.1 a.1) =
      ((s ^ (-((n : ℤ) * n')) : Kˣ) : K) • Pi.single (b, a) 1 := by
  set v := s ^ (typeA m).index with hv
  set R := braiding (typeA m) s (symRep m n s) (symRep m n' s) w₀ with hR
  set c := ((s ^ (-((n : ℤ) * n')) : Kˣ) : K)
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraidInv]
    split_ifs with hb
    · obtain rfl := eq_top_of_support hb
      rw [pairCoords_single, ← mul_one ((v ^ (-((a.1 0 : ℤ) * _)) : Kˣ) : K), ← smul_eq_mul,
        Pi.single_smul, Matrix.mulVec_smul, hR, braiding_mulVec_top s hs hw₀, smul_comm]
      refine congrArg (c • ·) ?_
      rw [smul_smul, ← Units.val_mul, ← zpow_add]
      simp [Mono.top]
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      let b' : Mono m n' := ⟨_, raiseMono_mem b hr⟩
      have hne : Homfly.SymColour.qInt v (b'.1 (lastStep b.1)) ≠ 0 :=
        qInt_ne_zero (not_isOfFinOrder_index s hs) (by simp [b', raiseMono_apply_self]; omega)
      have hlow : lowerMono (lastStep b.1) b'.1 = b.1 := lowerMono_raiseMono hr
      have h := braiding_mulVec_lowerPair s hs hw₀ (n := n) (n' := n') ⟨lastStep b.1, hi⟩
        (symBraidInv v b'.1 a.1)
      rw [ih _ hlt b' a rfl, Matrix.mulVec_smul, ← pairCoords_single, mulVec_pairCoords,
        lowerPair_single, map_add, map_smul, map_smul] at h
      have hlow' : Homfly.SymColour.qInt v (a.1 (lastStep b.1)) •
            (R *ᵥ pairCoords m n n' (symBraidInv v b'.1 (lowerMono (lastStep b.1) a.1))) =
          Homfly.SymColour.qInt v (a.1 (lastStep b.1)) •
              c • pairCoords m n' n (single (b'.1, lowerMono (lastStep b.1) a.1) 1) := by
        by_cases ha : a.1 (lastStep b.1) = 0
        · simp [ha]
        · exact congrArg _ ((ih _ hlt b' ⟨_, lowerMono_mem hi a ha⟩ rfl).trans
            (congrArg _ (pairCoords_single b' ⟨_, lowerMono_mem hi a ha⟩ (1 : K)).symm))
      simp only [one_mul] at h
      simp only [map_smul, map_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      refine (congrArg _ (congrArg₂ _ h hlow')).trans ?_
      simp only [b'] at hne hlow ⊢
      rw [smul_add, smul_comm c (Homfly.SymColour.qInt v (a.1 (lastStep b.1))),
        add_sub_cancel_right, hlow, pairCoords_single, smul_comm]
      refine congrArg (c • ·) ?_
      rw [smul_smul, mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]

end Braiding

/-! ### The monomials that occur -/

section Support

variable {v : Kˣ}

variable (K m n n') in
/-- The combinations of pairs of monomials of degrees `n` and `n'` in the colours `0, …, m`. -/
def pairs : Submodule K ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :=
  Finsupp.supported K K {p | p.1 ∈ (Finset.range (m + 1)).finsuppAntidiag n ∧
    p.2 ∈ (Finset.range (m + 1)).finsuppAntidiag n'}

/-- The lowering operators keep the degrees. -/
theorem lowerPair_mem_pairs {i : ℕ} (hi : i < m) {g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K}
    (hg : g ∈ pairs K m n n') : lowerPair v i g ∈ pairs K m n n' := by
  rw [lowerPair, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun p hp => Submodule.smul_mem _ _ ?_
  obtain ⟨ha, hb⟩ := (Finsupp.mem_supported K g).1 hg (Finsupp.mem_support_iff.2 hp)
  refine add_mem ?_ ?_
  · by_cases h : p.1 i = 0
    · simp [h]
    · exact Finsupp.single_mem_supported K _ ⟨lowerMono_mem hi ⟨_, ha⟩ h, hb⟩
  · by_cases h : p.2 i = 0
    · simp [h]
    · exact Finsupp.single_mem_supported K _ ⟨ha, lowerMono_mem hi ⟨_, hb⟩ h⟩

/-- The braiding exchanges the degrees. -/
theorem symBraid_mem_pairs (a : Mono m n) (b : Mono m n') :
    symBraid v a.1 b.1 ∈ pairs K m n' n := by
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraid]
    split_ifs with hb
    · exact Finsupp.single_mem_supported K _ ⟨b.2, a.2⟩
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      let b' : Mono m n' := ⟨_, raiseMono_mem b hr⟩
      refine Submodule.smul_mem _ _ (sub_mem (lowerPair_mem_pairs hi (ih _ hlt a b' rfl)) ?_)
      by_cases ha : a.1 (lastStep b.1) = 0
      · simp [ha]
      · exact Submodule.smul_mem _ _ (ih _ hlt ⟨_, lowerMono_mem hi a ha⟩ b' rfl)

/-- The inverse braiding exchanges the degrees. -/
theorem symBraidInv_mem_pairs (b : Mono m n') (a : Mono m n) :
    symBraidInv v b.1 a.1 ∈ pairs K m n n' := by
  induction hk : pathWeight b.1 using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rw [symBraidInv]
    split_ifs with hb
    · exact Finsupp.single_mem_supported K _ ⟨a.2, b.2⟩
    · have hi := lastStep_lt b hb
      have hr := apply_lastStep_succ_ne_zero hb
      have hlt := hk ▸ pathWeight_raiseMono_lt hr
      let b' : Mono m n' := ⟨_, raiseMono_mem b hr⟩
      refine Submodule.smul_mem _ _ (sub_mem (lowerPair_mem_pairs hi (ih _ hlt b' a rfl)) ?_)
      by_cases ha : a.1 (lastStep b.1) = 0
      · simp [ha]
      · exact Submodule.smul_mem _ _ (ih _ hlt b' ⟨_, lowerMono_mem hi a ha⟩ rfl)

/-- A combination of pairs of monomials of degrees `n` and `n'` by its coefficients. -/
theorem eq_sum_of_mem_pairs {g : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K} (hg : g ∈ pairs K m n n') :
    g = ∑ r : Mono m n × Mono m n', single (r.1.1, r.2.1) (pairCoords m n n' g r) := by
  ext p
  rw [Finsupp.finsetSum_apply]
  by_cases hp : g p = 0
  · rw [hp, eq_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [pairCoords_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, hp]
    · rfl
  · obtain ⟨ha, hb⟩ := (Finsupp.mem_supported K g).1 hg (Finsupp.mem_support_iff.2 hp)
    rw [Finset.sum_eq_single ((⟨p.1, ha⟩, ⟨p.2, hb⟩) : Mono m n × Mono m n')]
    · simp [pairCoords_apply]
    · intro r _ hr
      refine Finsupp.single_eq_of_ne fun h => hr ?_
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h.symm))
        (Subtype.ext (congrArg Prod.snd h.symm))
    · simp

end Support

/-! ### The official modules -/

section Official

variable {s} (hs : ¬ IsOfFinOrder s)

include hs in
variable (m) in
/-- The parameter `v = s ^ D` is neither `1` nor `-1`. -/
theorem pow_index_sq_ne_one : (s ^ (typeA m).index) ^ 2 ≠ 1 :=
  pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs 2 two_ne_zero

variable (m n) in
/-- The `n`-th quantum symmetric power of the vector representation in `m + 1` variables, at the
parameter `v = s ^ D`, by matrices in the basis of monomials. -/
abbrev powerMatrix : Uq K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) →ₐ[K]
    Matrix (Mono m n) (Mono m n) K :=
  (LinearMap.toMatrixAlgEquiv (SymmetricPower.monoBasis m n K) : _ →ₐ[K] _).comp
    (slRep (s ^ (typeA m).index) (m + 1) n (pow_index_sq_ne_one m hs))

/-- The matrices of the proofs are those of the quantum symmetric power. -/
theorem symRep_eq_powerMatrix : symRep m n s = powerMatrix m n hs :=
  SymmetricPower.symRep_eq m n s (pow_index_sq_ne_one m hs)

/-- **The matrix of the braiding.**  The proofs take the official braiding of the `n`-th quantum
symmetric power with itself, written in the basis of monomials, along any word. -/
theorem symBraiding_eq (w₀ : List (Fin m)) :
    symBraiding n s w₀ = braiding (typeA m) s (powerMatrix m n hs) (powerMatrix m n hs) w₀ := by
  rw [← symRep_eq_powerMatrix]

variable {w₀ : List (Fin m)} (hw₀ : (typeA m).IsLongestWord w₀)
include hw₀

/-- **The braiding of two monomials.**  For monomials `x^a` and `x^b` of degrees `n` and `n'` in the
colours `0, …, m` the braiding of the proofs is `s ^ (n n')` times the official braiding of the
quantum symmetric powers of these degrees, applied to `x^a ⊗ x^b`. -/
theorem symBraid_eq_sum (a : Mono m n) (b : Mono m n') :
    symBraid (s ^ (typeA m).index) a.1 b.1 = ((s ^ ((n : ℤ) * n') : Kˣ) : K) •
      ∑ r : Mono m n' × Mono m n, single (r.1.1, r.2.1)
        (braiding (typeA m) s (powerMatrix m n hs) (powerMatrix m n' hs) w₀ r (a, b)) := by
  refine (eq_sum_of_mem_pairs (symBraid_mem_pairs a b)).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrFun (braiding_mulVec_single s hs hw₀ a b) r
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
    symRep_eq_powerMatrix hs, symRep_eq_powerMatrix hs] at h
  rw [h, Finsupp.smul_single, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, one_mul]

/-- **The inverse braiding of two monomials.**  On monomials `x^b` and `x^a` of degrees `n'` and `n`
the inverse braiding of the proofs has the matrix inverse to `s ^ (n n')` times the official
braiding of the quantum symmetric powers of degrees `n` and `n'`.  It takes no other monomials, by
`symBraidInv_mem_pairs`. -/
theorem braiding_mul_symBraidInv :
    braiding (typeA m) s (powerMatrix m n hs) (powerMatrix m n' hs) w₀ *
      (Matrix.of fun r c => ((s ^ ((n : ℤ) * n') : Kˣ) : K) *
        symBraidInv (s ^ (typeA m).index) c.1.1 c.2.1 (r.1.1, r.2.1) :
          Matrix (Mono m n × Mono m n') (Mono m n' × Mono m n) K) = 1 := by
  ext r c
  rw [← symRep_eq_powerMatrix, ← symRep_eq_powerMatrix, ← Matrix.col_apply (_ * _),
    ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  refine (congrFun (Matrix.mulVec_smul _ ((s ^ ((n : ℤ) * n') : Kˣ) : K)
    (pairCoords m n n' (symBraidInv (s ^ (typeA m).index) c.1.1 c.2.1))) r).trans ?_
  rw [braiding_mulVec_symBraidInv s hs hw₀, smul_smul, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, one_smul, Pi.single_apply, Matrix.one_apply]

end Official

end Published2.Links.SymColour
