/-
The centraliser of a product of two letters in a free product of two groups.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Centralisers of products of two letters

In a free product of two groups let `a`, `b` be letters of the two factors. An element that
commutes with a power of `a * b` other than the trivial one is a power of `a * b`: a reduced word
that commutes with that power begins with `a` or ends with `b`, and loses a letter when divided by
`a * b`.

## Main results

* `Monoid.CoprodI.mem_zpowers_of_commute_two_letters`
-/

namespace Monoid.CoprodI

variable {G : Bool → Type*} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]

/-- An element that commutes with a positive power of two letters is a power of their product. -/
private theorem mem_zpowers_of_commute_pow {a : G false} {b : G true} (ha : a ≠ 1) (hb : b ≠ 1)
    (n : ℕ) {u : CoprodI G} (h : Commute u ((of a * of b) ^ (n + 1))) :
    u ∈ Subgroup.zpowers (of a * of b) := by
  induction hs : syllableLength u using Nat.strong_induction_on generalizing u with
  | _ L ih =>
    subst hs
    by_cases hu : u = 1
    · rw [hu]
      exact one_mem _
    have hne : ∀ x : CoprodI G, x ≠ 1 → ∃ i j, ∃ w : NeWord G i j, w.prod = x := fun x hx => by
      obtain ⟨x, rfl⟩ : ∃ x' : Word G, x'.prod = x := ⟨_, Word.equiv.symm_apply_apply x⟩
      obtain ⟨i, j, w, rfl⟩ := NeWord.of_word x fun e => hx (by rw [e, Word.prod_empty])
      exact ⟨i, j, w, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : NeWord G true true, r.prod = of b * (of a * of b) ^ n := by
      rcases n with _ | m
      · exact ⟨NeWord.singleton b hb, by simp⟩
      · obtain ⟨v', hv', -⟩ := ((NeWord.singleton a ha).append Bool.false_ne_true
          (NeWord.singleton b hb)).exists_pow Bool.false_ne_true m
        simp only [NeWord.append_prod, NeWord.prod_singleton] at hv'
        exact ⟨(NeWord.singleton b hb).append Bool.false_ne_true.symm v', by
          rw [NeWord.append_prod, NeWord.prod_singleton, hv']⟩
    set v := (NeWord.singleton a ha).append Bool.false_ne_true r with hvdef
    have hv : v.prod = (of a * of b) ^ (n + 1) := by
      rw [hvdef, NeWord.append_prod, NeWord.prod_singleton, hr, pow_succ', mul_assoc]
    rw [← hv] at h
    -- the case of a word from the first factor to the second
    have key : ∀ x : CoprodI G, syllableLength x = syllableLength u → Commute x v.prod →
        ∀ w : NeWord G false true, w.prod = x → x ∈ Subgroup.zpowers (of a * of b) := by
      rintro x hx hxv w rfl
      have e : (v.append Bool.false_ne_true.symm w).toWord =
          (w.append Bool.false_ne_true.symm v).toWord := by
        refine Word.equiv.symm.injective ?_
        show NeWord.prod _ = NeWord.prod _
        simpa [NeWord.append_prod] using hxv.eq.symm
      have hhead : w.head = a := by
        have h1 := congrArg (fun x : Word G => x.toList.head?) e
        simpa [NeWord.toWord, NeWord.toList, hvdef, NeWord.toList_head?] using h1.symm
      obtain ⟨y, hy, hyp⟩ := w.exists_eq_head_cons
      rw [hhead] at hy hyp
      have hyf : y.fstIdx = some true := by
        rcases hy' : y.toList with _ | ⟨⟨k, m⟩, t⟩
        · have h1 := w.toList_getLast?
          rw [hy, hy'] at h1
          simp at h1
        · have h1 := w.toWord.chain_ne
          rw [show w.toWord.toList = w.toList from rfl, hy, hy', List.isChain_cons_cons] at h1
          cases k
          · exact absurd rfl h1.1
          · simp [Word.fstIdx, hy']
      have hlt : syllableLength ((of a * of b)⁻¹ * w.prod) < syllableLength u := by
        rw [← hx, w.syllableLength_prod, hy, hyp, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
          ← map_inv, syllableLength, mul_smul, Word.prod_smul_empty, List.length_cons]
        exact Nat.lt_succ_of_le (Word.length_of_smul_le_of_fstIdx b⁻¹ hyf)
      have hc : Commute ((of a * of b)⁻¹ * w.prod) v.prod :=
        (hv ▸ (Commute.pow_self (of a * of b) (n + 1)).symm.inv_left).mul_left hxv
      have h1 := ih _ hlt (hv ▸ hc) rfl
      simpa only [mul_inv_cancel_left] using mul_mem (Subgroup.mem_zpowers (of a * of b)) h1
    obtain ⟨i, j, w, rfl⟩ := hne u hu
    have hlen : syllableLength (w.prod * v.prod) = syllableLength (v.prod * w.prod) := by rw [h.eq]
    cases i <;> cases j
    · -- it ends in the first factor
      exfalso
      obtain ⟨y, hy, hyp⟩ := v.exists_eq_head_cons
      have h1 : syllableLength (w.prod * v.prod) ≤ w.toList.length + y.toList.length := by
        rw [hyp, ← mul_assoc]
        refine (syllableLength_mul_le _ _).trans (Nat.add_le_add ?_ (le_of_eq ?_))
        · rw [← syllableLength_inv, mul_inv_rev, ← map_inv, syllableLength, mul_smul,
            show w.prod⁻¹ = w.inv.prod from (NeWord.inv_prod w).symm, NeWord.prod,
            Word.prod_smul_empty]
          refine (Word.length_of_smul_le_of_fstIdx _ (by simp [Word.fstIdx, NeWord.toWord])).trans
            (le_of_eq ?_)
          rw [← NeWord.syllableLength_prod w, ← syllableLength_inv, ← NeWord.inv_prod,
            NeWord.syllableLength_prod]
          rfl
        · rw [syllableLength, Word.prod_smul_empty]
      rw [hlen, show v.prod * w.prod = (v.append Bool.false_ne_true.symm w).prod by simp,
        NeWord.syllableLength_prod] at h1
      simp [hy] at h1
      omega
    · exact key _ rfl h w rfl
    · have h1 := key _ (syllableLength_inv _) h.inv_left w.inv (NeWord.inv_prod w)
      simpa using inv_mem h1
    · -- it begins in the second factor
      exfalso
      have h1 : syllableLength (v.prod * w.prod) + 1 ≤ v.toList.length + w.toList.length := by
        obtain ⟨y, hy, hyp⟩ := v.inv.exists_eq_head_cons
        have h2 : v.prod = y.prod⁻¹ * of v.inv.head⁻¹ := by
          rw [← inv_inv v.prod, ← NeWord.inv_prod, hyp, mul_inv_rev, map_inv]
        have h3 : v.inv.toList.length = v.toList.length := by
          rw [← NeWord.syllableLength_prod, ← NeWord.syllableLength_prod, NeWord.inv_prod,
            syllableLength_inv]
        rw [h2, mul_assoc, ← h3, hy, List.length_cons]
        have h4 : syllableLength (of v.inv.head⁻¹ * w.prod) ≤ w.toList.length := by
          rw [syllableLength, mul_smul, NeWord.prod, Word.prod_smul_empty]
          exact Word.length_of_smul_le_of_fstIdx _ (by simp [Word.fstIdx, NeWord.toWord])
        have h5 : syllableLength y.prod⁻¹ = y.toList.length := by
          rw [syllableLength_inv, syllableLength, Word.prod_smul_empty]
        have := syllableLength_mul_le y.prod⁻¹ (of v.inv.head⁻¹ * w.prod)
        omega
      rw [← hlen, show w.prod * v.prod = (w.append Bool.false_ne_true.symm v).prod by simp,
        NeWord.syllableLength_prod] at h1
      simp at h1
      omega

/-- **An element that commutes with a power of two letters is a power of their product.** -/
theorem mem_zpowers_of_commute_two_letters {a : G false} {b : G true} (ha : a ≠ 1) (hb : b ≠ 1)
    {m : ℤ} (hm : m ≠ 0) {u : CoprodI G} (h : Commute u ((of a * of b) ^ m)) :
    u ∈ Subgroup.zpowers (of a * of b) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hm)
  refine mem_zpowers_of_commute_pow ha hb n ?_
  rcases Int.natAbs_eq m with e | e <;> rw [e, hn] at h
  · rwa [zpow_natCast] at h
  · rw [zpow_neg, zpow_natCast] at h
    simpa using h.inv_right

end Monoid.CoprodI
