import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.JohnsonKernel.Words
import Canon.Surface.Wajnryb.Proofs.Relations.ChainAction

/-!
# The chain on the tuple of the word

The tuple whose standard generators are the free generators has
`x l = (V l)⁻¹ * b l * V l` and `s l = (V l)⁻¹ * a l * V l` with `V l = b (l - 1) * ⋯ * b 0`.
On it the twists `beta k`, `gamma k` and the inverse of the last `alpha` have the rules of the
twists of a chain, and so does a conjugate of `(alpha 0)⁻¹` for the twist round two holes.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.exists_chainLifts`
-/

open Canon.CharacterVariety.HandlebodyDensity

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut sideEquiv)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g n : ℕ}

variable (g) in
/-- The tuple of loops whose standard generators are the free generators. -/
def wordTuple : Tuple (FreeGroup (Fin g ⊕ Fin g)) :=
  ofStandard g fun j => FreeGroup.of (sideEquiv g j)

/-- The product of the loops round the first holes of the tuple of the word. -/
def wordPrefix (g l : ℕ) : FreeGroup (Fin g ⊕ Fin g) := prefixProd (wordTuple g).x l

/-- The empty product. -/
theorem wordPrefix_zero : wordPrefix g 0 = 1 := rfl

/-- The tuple of the word has no loop across beyond the last hole. -/
theorem wordTuple_s_top : (wordTuple g).s g = 1 := by
  simp [wordTuple, ofStandard]

/-- The loops of the tuple of the word in the generators. -/
theorem wordTuple_eq {l : ℕ} (hl : l < g) :
    wordPrefix g (l + 1) = genB ⟨l, hl⟩ * wordPrefix g l ∧
    (wordTuple g).x l = (wordPrefix g l)⁻¹ * genB ⟨l, hl⟩ * wordPrefix g l ∧
      (wordTuple g).s l = (wordPrefix g l)⁻¹ * genA ⟨l, hl⟩ * wordPrefix g l := by
  have ha := congrFun (standard_ofStandard g fun j => FreeGroup.of (sideEquiv g j)) (⟨l, hl⟩, 0)
  have hb := congrFun (standard_ofStandard g fun j => FreeGroup.of (sideEquiv g j)) (⟨l, hl⟩, 1)
  change wordPrefix g l * (wordTuple g).s l * (wordPrefix g l)⁻¹ = genA ⟨l, hl⟩ at ha
  change wordPrefix g l * (wordTuple g).x l * (wordPrefix g l)⁻¹ = genB ⟨l, hl⟩ at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← hb, inv_mul_cancel_right]
    rfl
  · rw [← hb]; group
  · rw [← ha]; group

/-- A twist of a handle on the products of loops. -/
theorem beta_wordPrefix (i : Fin g) {l : ℕ} (hl : l ≤ g) :
    (beta i : Aut g) (wordPrefix g l) = wordPrefix g l := by
  induction l with
  | zero => simp [wordPrefix]
  | succ l ih =>
    rw [(wordTuple_eq (show l < g by omega)).1, map_mul, (alpha_beta_gen i _).2.2.2,
      ih (by omega)]

/-- The inverse twist of the last handle on the products of loops before it. -/
theorem alpha_inv_wordPrefix (i : Fin g) {l : ℕ} (hl : l ≤ i) :
    (alpha i : Aut g).symm (wordPrefix g l) = wordPrefix g l := by
  induction l with
  | zero => simp [wordPrefix]
  | succ l ih =>
    rw [(wordTuple_eq (show l < g by omega)).1, map_mul, ih (by omega)]
    congr 1
    rw [MulEquiv.symm_apply_eq]
    simp [(alpha_beta_gen i _).2.1, Fin.ext_iff, show l ≠ i by omega]

/-- The twist along a join on the products of loops. -/
theorem gamma_wordPrefix (k : Fin n) {l : ℕ} (hl : l ≤ n + 1) :
    (gamma k : Aut (n + 1)) (wordPrefix (n + 1) l) =
      if l = k + 1 then joinWord k * wordPrefix (n + 1) l else wordPrefix (n + 1) l := by
  induction l with
  | zero => simp [wordPrefix]
  | succ l ih =>
    rw [(wordTuple_eq (show l < n + 1 by omega)).1, map_mul, ih (by omega), genB, gamma_gen]
    simp only [joinImages, Sum.elim_inr, if_true, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      Nat.add_right_cancel_iff]
    rcases lt_trichotomy l k with h | h | h
    · simp [h.ne, show l ≠ (k : ℕ) + 1 by omega, genB]
    · simp [h, mul_assoc]
    · by_cases h' : l = k + 1
      · simp [h', mul_assoc, genB]
      · simp [h', h.ne', genB]

/-- The values of the inverse twists of a handle. -/
theorem alpha_beta_inv_gen (i j : Fin g) :
    (alpha i : Aut g).symm (genA j) = genA j ∧
      (alpha i : Aut g).symm (genB j) =
        (if j = i then genB j * (genA j)⁻¹ else genB j) ∧
    (beta i : Aut g).symm (genA j) =
        (if j = i then genA j * (genB j)⁻¹ else genA j) ∧
      (beta i : Aut g).symm (genB j) = genB j := by
  simp only [MulEquiv.symm_apply_eq]
  rcases eq_or_ne j i with rfl | h
  · simp [alpha_beta_gen]
  · simp [alpha_beta_gen, h]

/-- The values of the inverse twist along a join. -/
theorem gamma_inv_gen (k : Fin n) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    (gamma k : Aut (n + 1)).symm (FreeGroup.of x) = joinImages k false x := by
  rw [MulEquiv.symm_apply_eq]
  exact (lift_joinImages k true x).symm

variable (n) in
/-- The word of the twist round the first two holes. -/
def roundTwo : wordStabilizer (n + 2) :=
  alpha 1 * (beta 1)⁻¹ * (gamma 0)⁻¹ * (beta 0)⁻¹ * (alpha 0)⁻¹ *
    (alpha 1 * (beta 1)⁻¹ * (gamma 0)⁻¹ * (beta 0)⁻¹)⁻¹

/-- The word of the twist round the first two holes fixes the later handles. -/
theorem roundTwo_gen {j : Fin (n + 2)} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (roundTwo n : Aut (n + 2)) (genA j) = genA j ∧
      (roundTwo n : Aut (n + 2)) (genB j) = genB j := by
  have hg : (gamma (0 : Fin (n + 1)) : Aut (n + 2)) (genA j) = genA j ∧
      (gamma (0 : Fin (n + 1)) : Aut (n + 2)) (genB j) = genB j := by
    simp [genA, genB, gamma_gen, joinImages, h0, h1]
  have hg' : (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genA j) = genA j ∧
      (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genB j) = genB j := by
    simp [genA, genB, gamma_inv_gen, joinImages, h0, h1]
  have ha := alpha_beta_gen (1 : Fin (n + 2)) j
  have hb := alpha_beta_gen (0 : Fin (n + 2)) j
  have ha' := alpha_beta_inv_gen (1 : Fin (n + 2)) j
  have hb' := alpha_beta_inv_gen (0 : Fin (n + 2)) j
  simp only [h0, h1, if_false] at ha hb ha' hb'
  simp [roundTwo, mul_inv_rev, MulAut.mul_apply, hg, hg', ha, hb, ha', hb']

/-- The word of the twist round the first two holes on their generators. -/
theorem roundTwo_gen_two :
    (roundTwo n : Aut (n + 2)) (genA 0) = genA 0 * (genB 1 * genB 0) ∧
    (roundTwo n : Aut (n + 2)) (genB 0) = (genB 1 * genB 0)⁻¹ * genB 0 * (genB 1 * genB 0) ∧
    (roundTwo n : Aut (n + 2)) (genA 1) =
      (genB 0)⁻¹ * (genB 1)⁻¹ * genB 0 * genB 1 * genA 1 * genB 1 * genB 0 ∧
    (roundTwo n : Aut (n + 2)) (genB 1) = (genB 0)⁻¹ * genB 1 * genB 0 := by
  have hγ : ∀ j, (gamma (0 : Fin (n + 1)) : Aut (n + 2)) (genA j) = joinImages 0 true (.inl j) ∧
      (gamma (0 : Fin (n + 1)) : Aut (n + 2)) (genB j) = joinImages 0 true (.inr j) :=
    fun j => ⟨gamma_gen _ _, gamma_gen _ _⟩
  have hγ' : ∀ j, (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genA j) =
        joinImages 0 false (.inl j) ∧
      (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genB j) = joinImages 0 false (.inr j) :=
    fun j => ⟨gamma_inv_gen _ _, gamma_inv_gen _ _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [roundTwo, mul_inv_rev, MulAut.mul_apply, alpha_beta_gen, alpha_beta_inv_gen, hγ, hγ',
      joinImages, joinWord, map_mul, map_inv] <;>
    group

/-- The lifts of the twists of the chain. -/
def chainLift (n i : ℕ) : wordStabilizer (n + 2) :=
  if i = 0 then roundTwo n
  else if h : i % 2 = 1 ∧ i / 2 < n + 2 then beta ⟨i / 2, h.2⟩
  else if h : i / 2 - 1 < n + 1 then gamma ⟨i / 2 - 1, h⟩
  else (alpha (Fin.last (n + 1)))⁻¹

/-- **The lifts of the chain.** On the tuple of the word the lifts have the rules of the twists of
a chain. -/
theorem exists_chainLifts (n : ℕ) :
    Surface.Wajnryb.IsChainAction (n + 2) (wordTuple (n + 2))
      fun i => (chainLift n i : Aut (n + 2)) := by
  have hV1 : wordPrefix (n + 2) 1 = genB 0 := by
    rw [(wordTuple_eq (show 0 < n + 2 by omega)).1]
    simp [wordPrefix]
  have hV2 : wordPrefix (n + 2) 2 = genB 1 * genB 0 := by
    rw [(wordTuple_eq (show 1 < n + 2 by omega)).1, hV1]
    rfl
  have hX : (wordTuple (n + 2)).x 0 * (wordTuple (n + 2)).x 1 = genB 1 * genB 0 := by
    rw [← hV2, wordPrefix, prefixProd_succ, prefixProd_succ, prefixProd_zero, one_mul]
  obtain ⟨rA0, rB0, rA1, rB1⟩ := roundTwo_gen_two (n := n)
  have hR : ∀ l, 2 ≤ l → l ≤ n + 2 →
      (roundTwo n : Aut (n + 2)) (wordPrefix (n + 2) l) = wordPrefix (n + 2) l := by
    intro l h2 hl
    induction l, h2 using Nat.le_induction with
    | base => rw [hV2, map_mul, rB1, rB0]; group
    | succ l h2 ih =>
      rw [(wordTuple_eq (show l < n + 2 by omega)).1, map_mul, ih (by omega),
        (roundTwo_gen (j := ⟨l, _⟩) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)).2]
  have h0 : chainLift n 0 = roundTwo n := rfl
  have hodd : ∀ k (hk : k < n + 2), chainLift n (2 * k + 1) = beta ⟨k, hk⟩ := fun k hk => by
    simp [chainLift, show (2 * k + 1) / 2 = k by omega, hk]
  have heven : ∀ k (hk : k < n + 1), chainLift n (2 * k + 2) = gamma ⟨k, hk⟩ := fun k hk => by
    simp [chainLift, show (2 * k + 2) % 2 = 0 by omega, hk]
  have hlast : chainLift n (2 * (n + 1) + 2) = (alpha (Fin.last (n + 1)))⁻¹ := by
    simp [chainLift, show (2 * (n + 1) + 2) % 2 = 0 by omega]
  refine ⟨wordTuple_s_top, fun k hk l hl => ?_, fun k hk l hl => ?_, fun k hk l hl => ?_,
    fun k hk l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · simp only [hodd k hk, (wordTuple_eq hl).2.1, map_mul, map_inv, beta_wordPrefix _ hl.le,
      (alpha_beta_gen _ _).2.2.2]
  · simp only [hodd k hk, (wordTuple_eq hl).2.2, map_mul, map_inv, beta_wordPrefix _ hl.le,
      (alpha_beta_gen _ _).2.2.1, Fin.mk.injEq]
    split_ifs
    · rw [(wordTuple_eq hl).2.1]; group
    · rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · have hs := wordTuple_eq (show k + 1 < n + 2 by omega)
      have he := wordTuple_eq (show k < n + 2 by omega)
      simp only [heven k hk', (wordTuple_eq hl).2.1, map_mul, map_inv, gamma_wordPrefix _ hl.le,
        genB, gamma_gen, joinImages, Sum.elim_inr, if_true, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      rcases eq_or_ne l k with rfl | h1
      · simp only [if_true, if_neg (show l ≠ l + 1 by omega)]
        rw [he.2.2, hs.2.2, he.1]
        simp only [joinWord, Fin.castSucc_mk, Fin.succ_mk, genA, genB]
        group
      rcases eq_or_ne l (k + 1) with rfl | h2
      · simp only [if_true, if_neg h1]
        rw [he.2.2, hs.2.2, he.1]
        simp only [joinWord, Fin.castSucc_mk, Fin.succ_mk, genA, genB]
        group
      · simp [h1, h2]
    · simp only [hlast, InvMemClass.coe_inv, MulAut.inv_apply, (wordTuple_eq hl).2.1, map_mul,
        map_inv]
      rw [alpha_inv_wordPrefix _ (by simp; omega), (alpha_beta_inv_gen _ _).2.1,
        wordTuple_s_top, mul_one, if_neg (show l ≠ n + 1 + 1 by omega)]
      simp only [Fin.ext_iff, Fin.val_last]
      split_ifs with h
      · subst h; rw [(wordTuple_eq hl).2.2]; group
      · rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · simp only [heven k hk', (wordTuple_eq hl).2.2, map_mul, map_inv, gamma_wordPrefix _ hl.le,
        genA, gamma_gen, joinImages, Sum.elim_inl, if_true, Fin.ext_iff, Fin.val_succ]
      split_ifs <;> group
    · simp only [hlast, InvMemClass.coe_inv, MulAut.inv_apply, (wordTuple_eq hl).2.2, map_mul,
        map_inv]
      rw [alpha_inv_wordPrefix _ (by simp; omega), (alpha_beta_inv_gen _ _).1]
  all_goals simp only [h0, (wordTuple_eq hl).2.1, (wordTuple_eq hl).2.2, hX, map_mul, map_inv]
  all_goals rcases (by omega : l = 0 ∨ l = 1 ∨ 2 ≤ l) with rfl | rfl | h2
  all_goals first
    | (simp only [hR l h2 hl.le, if_neg (show ¬ l < 2 by omega),
        roundTwo_gen (j := ⟨l, hl⟩) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)])
    | (simp [hV1, wordPrefix_zero, rA0, rB0, rA1, rB1] <;> group)

end FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel
