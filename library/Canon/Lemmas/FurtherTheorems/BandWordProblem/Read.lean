import Canon.Braid.BandWord
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Push

/-!
# Reading a word from the right

Specifications of `decode` and `readWord`: a word in the band generators and their inverses is
turned into a power of `δ` and a padded list of canonical factors, one for each letter.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram Braid Braid.BraidGroup

variable {n B K : ℕ}

/-- `lowerStrand x` renumbers the strand in the variable `x` from `0` and lowers it cyclically by
the number `m` in the variable `4`. -/
theorem lowerStrand_spec (hB : 2 * n ≤ B) {s : Store} {x m : ℕ} {t : Fin n} (hx0 : x ≠ 0)
    (hx4 : x ≠ 4) (hn : s.var 0 = n) (h4 : s.var 4 = m) (hm : m < n)
    (hx : s.var x = ((t : ℕ) : ℤ) + 1) :
    Runs B (fun _ => K) (lowerStrand x) s 5 fun s' =>
      s'.var x = (((toPerm n (dualGarside n) ^ m) t : ℕ) : ℤ) ∧ Frame [x] [] s s' := by
  have ht := t.isLt
  have h0' : (0 : ℕ) ≠ x := hx0.symm
  have h4' : (4 : ℕ) ≠ x := hx4.symm
  have hv := toPerm_dualGarside_pow_apply hm.le t
  refine (Runs.of_ok _ ?_ ?_).weaken (T := (lowerStrand x).maxCost) (le_refl 5) fun _ h => h
  · simp only [lowerStrand, Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval,
      eval_const, eval_var, Store.setVar_var_ite, h0', h4', ↓reduceIte, hn, h4, hx,
      decide_eq_true_eq]
    and_intros
    any_goals first | trivial | omega
    split_ifs
    exact ⟨trivial, by omega⟩
  · simp only [lowerStrand, Stmt.block, Stmt.post, Op.eval, Cmp.eval,
      eval_const, eval_var, Store.setVar_var_ite, h0', h4', ↓reduceIte, hn, h4, hx,
      decide_eq_true_eq, Store.ite_setVar]
    refine ⟨?_, ?_⟩
    · rw [hv]
      split_ifs <;> omega
    · repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by simp) _)

/-- `decode` reads the letter `((t, u), b)` with the number `q` of the word in the array `9`: its
strands, lowered cyclically by `m`, go to the variables `7` and `8`; for an inverse letter, `9`
becomes `1`, the exponent of `δ` goes down by one and `m` goes up by one. -/
theorem decode_spec (hB : 2 * n ≤ B) {s : Store} {q m e : ℕ} {t u : Fin n} {b : Bool}
    (hn : s.var 0 = n) (h3 : s.var 3 = q) (h4 : s.var 4 = m) (hm : m < n) (h2 : s.var 2 = -(e : ℤ))
    (ht : s.arr 9 (q * 3) = ((t : ℕ) : ℤ) + 1) (hu : s.arr 9 (q * 3 + 1) = ((u : ℕ) : ℤ) + 1)
    (hb : s.arr 9 (q * 3 + 2) = if b then 1 else -1) (hK : q * 3 + 3 ≤ K) (hBq : q * 3 + 3 ≤ B)
    (hBe : e < B) :
    Runs B (fun _ => K) decode s 27 fun s' =>
      s'.var 7 = (((toPerm n (dualGarside n) ^ m) t : ℕ) : ℤ) ∧
      s'.var 8 = (((toPerm n (dualGarside n) ^ m) u : ℕ) : ℤ) ∧
      s'.var 9 = (if b then 0 else 1) ∧ s'.var 2 = (if b then -(e : ℤ) else -((e + 1 : ℕ) : ℤ)) ∧
      s'.var 4 = (if b then (m : ℤ) else if m + 1 = n then 0 else ((m + 1 : ℕ) : ℤ)) ∧
      Frame [2, 4, 7, 8, 9, 13] [] s s' := by
  have hl : Runs B (fun _ => K) loadLetter s 9 fun s' => s'.var 7 = ((t : ℕ) : ℤ) + 1 ∧
      s'.var 8 = ((u : ℕ) : ℤ) + 1 ∧ s'.var 9 = (if b then 1 else -1) ∧
        Frame [7, 8, 9, 13] [] s s' := by
    have e0 : ((q : ℤ) * 3).toNat = q * 3 := by omega
    have e1 : ((q : ℤ) * 3 + 1).toNat = q * 3 + 1 := by omega
    have e2 : ((q : ℤ) * 3 + 1 + 1).toNat = q * 3 + 2 := by omega
    refine (Runs.of_ok _ ?_ ?_).weaken (T := loadLetter.maxCost) (le_refl 9) fun _ h => h
    · simp only [loadLetter, Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval, eval_const,
        eval_var, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h3, e0, e1, e2]
      and_intros
      all_goals first | trivial | omega
    · simp only [loadLetter, Stmt.block, Stmt.post, Op.eval, eval_const, eval_var,
        Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, h3, e0, e1, e2, ht,
        hu, hb, true_and]
      repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)
  refine (Runs.seq hl fun s₁ ⟨v7, v8, v9, f₁⟩ => ?_).weaken (T := 9 + (5 + (5 + (8 + 0))))
    (le_refl 27) fun _ h => h
  refine Runs.seq (lowerStrand_spec hB (by decide) (by decide) ((f₁.1 0 (by decide)).trans hn)
    ((f₁.1 4 (by decide)).trans h4) hm v7) fun s₂ ⟨v7', f₂⟩ => ?_
  have f₁₂ : Frame [7, 8, 9, 13] [] s s₂ := f₁.trans (f₂.mono (by simp) (by simp))
  refine Runs.seq (lowerStrand_spec hB (by decide) (by decide) ((f₁₂.1 0 (by decide)).trans hn)
    ((f₁₂.1 4 (by decide)).trans h4) hm ((f₂.1 8 (by decide)).trans v8)) fun s₃ ⟨v8', f₃⟩ => ?_
  have f₁₃ : Frame [7, 8, 9, 13] [] s s₃ := f₁₂.trans (f₃.mono (by simp) (by simp))
  have n₃ := (f₁₃.1 0 (by decide)).trans hn
  have m₃ := (f₁₃.1 4 (by decide)).trans h4
  have e₃ := (f₁₃.1 2 (by decide)).trans h2
  have v7'' := (f₃.1 7 (by decide)).trans v7'
  have v9' := ((f₃.1 9 (by decide)).trans (f₂.1 9 (by decide))).trans v9
  refine Runs.seq (Q := fun s' => s'.var 7 = (((toPerm n (dualGarside n) ^ m) t : ℕ) : ℤ) ∧
      s'.var 8 = (((toPerm n (dualGarside n) ^ m) u : ℕ) : ℤ) ∧
      s'.var 9 = (if b then 0 else 1) ∧ s'.var 2 = (if b then -(e : ℤ) else -((e + 1 : ℕ) : ℤ)) ∧
      s'.var 4 = (if b then (m : ℤ) else if m + 1 = n then 0 else ((m + 1 : ℕ) : ℤ)) ∧
      Frame [2, 4, 7, 8, 9, 13] [] s s') ((Runs.of_ok _ ?_ ?_).weaken (T := readSign.maxCost)
        (le_refl 8) fun _ h => h) fun s' h => Runs.skip h
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at v9'
      simp only [readSign, Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval,
        eval_const, eval_var, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, v9', n₃, m₃, e₃,
        Int.reduceNeg, Int.reduceLT, decide_true, decide_eq_true_eq]
      refine ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩, ⟨trivial, by omega⟩, ?_, trivial⟩
      split_ifs
      exact ⟨trivial, Nat.zero_le _⟩
    · simp only [↓reduceIte] at v9'
      simp only [readSign, Stmt.set, Stmt.ok, Op.defined, Op.eval, Cmp.eval, eval_const, eval_var,
        ↓reduceIte, v9', Int.reduceLT, decide_false, Bool.false_eq_true]
      exact ⟨trivial, Nat.zero_le _⟩
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at v9' ⊢
      simp only [readSign, Stmt.block, Stmt.set, Stmt.post, Op.eval, Cmp.eval,
        eval_const, eval_var, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, v9', n₃, m₃, e₃,
        Int.reduceNeg, Int.reduceLT, decide_true, decide_eq_true_eq, Store.ite_setVar, add_zero]
      refine ⟨v7'', v8', trivial, by omega, by split_ifs <;> omega, ?_⟩
      repeat (first | exact f₁₃.mono (by simp) (by simp) | refine Frame.setVar ?_ (by decide) _)
    · simp only [↓reduceIte] at v9' ⊢
      simp only [readSign, Stmt.set, Stmt.post, Op.eval, Cmp.eval, eval_const, eval_var,
        Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, v9', Int.reduceLT, decide_false,
        Bool.false_eq_true, add_zero]
      exact ⟨v7'', v8', trivial, e₃, m₃, (f₁₃.mono (by simp) (by simp)).setVar (by decide) _⟩

/-- The array `r` of the state `s` holds the letters of the word `W`: three entries for each letter,
its two strands, numbered from `1`, and its sign. -/
def HoldsWord (s : Store) (r : ℕ) (W : List ((Fin n × Fin n) × Bool)) : Prop :=
  ∀ i (hi : i < W.length), s.arr r (i * 3) = ((W[i].1.1 : ℕ) : ℤ) + 1 ∧
    s.arr r (i * 3 + 1) = ((W[i].1.2 : ℕ) : ℤ) + 1 ∧
    s.arr r (i * 3 + 2) = if W[i].2 then 1 else -1

/-- The canonical factor `C` of a letter in front of a power of `δ`, and its inverse table as it is
written by `fillLetter`. -/
theorem exists_letterFactor (t u : Fin n) (b : Bool) (e : ℕ) :
    ∃ C ∈ Garside.simples (bandGenerators n) (dualGarside n), ∃ f : Fin n → Fin n,
      (∀ i : Fin n, (f i : ℕ) = if (i : ℕ) + (if b then 0 else 1) = n then 0 else
        (i : ℕ) + (if b then 0 else 1)) ∧
      Equiv.swap ((toPerm n (dualGarside n) ^ e) t) ((toPerm n (dualGarside n) ^ e) u) ∘ f =
        ((toPerm n C)⁻¹ : Equiv.Perm (Fin n)) ∧
      bandMk n (FreeGroup.mk [((t, u), b)]) * dualGarside n ^ (-(e : ℤ)) =
        dualGarside n ^ (-((if b then e else e + 1 : ℕ) : ℤ)) * C := by
  have h := dualGarside_pow_mul_band e t u
  set t' := (toPerm n (dualGarside n) ^ e) t
  set u' := (toPerm n (dualGarside n) ^ e) u
  have hx : band t u = (dualGarside n ^ e)⁻¹ * band t' u' * dualGarside n ^ e := by
    rw [mul_assoc, ← h, inv_mul_cancel_left]
  cases b
  · refine ⟨dualGarside n * (band t' u')⁻¹, ⟨?_, ?_⟩, ⇑(toPerm n (dualGarside n))⁻¹, fun i => ?_,
      ?_, ?_⟩
    · have h1 := DualGarside.dualGarside_conj_mem (Braid.DualSimples.band_mem_simples t' u').2
      have e1 : dualGarside n * ((band t' u')⁻¹ * dualGarside n) * (dualGarside n)⁻¹ =
          dualGarside n * (band t' u')⁻¹ := by group
      rwa [e1] at h1
    · have e1 : (dualGarside n * (band t' u')⁻¹)⁻¹ * dualGarside n = band t' u' := by group
      rw [e1]
      exact (Braid.DualSimples.band_mem_simples t' u').1
    · have h1 := toPerm_dualGarside_apply ((toPerm n (dualGarside n))⁻¹ i)
      rw [show toPerm n (dualGarside n) ((toPerm n (dualGarside n))⁻¹ i) = i from
        Equiv.apply_symm_apply _ i] at h1
      have h2 := ((toPerm n (dualGarside n))⁻¹ i).isLt
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs at h1 ⊢ <;> omega
    · rw [map_mul, map_inv, toPerm_band, mul_inv_rev, inv_inv]
      rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h3 : bandMk n (FreeGroup.mk [((t, u), false)]) = (band t u)⁻¹ := by
        simp [bandMk]
      rw [h3, hx, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ']
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]
  · refine ⟨band t' u', Braid.DualSimples.band_mem_simples _ _, id, fun i => ?_, ?_, ?_⟩
    · have := i.isLt
      simp only [↓reduceIte, add_zero, id_eq]
      rw [if_neg (by omega)]
    · rw [toPerm_band, Equiv.swap_inv]
      rfl
    · have h3 : bandMk n (FreeGroup.mk [((t, u), true)]) = band t u := by
        simp [bandMk]
      simp only [↓reduceIte]
      rw [h3, hx, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel, mul_one]

/-- `readWord` reads the word `W` in the array `9` and leaves the tables of a padded list of
canonical factors, one for each letter, whose product and a power of `δ` give the braid of `W`. -/
theorem readWord_spec (hn2 : 2 ≤ n) (hK : n * n ≤ K) (hB : n * n ≤ B) {s : Store}
    {W : List ((Fin n × Fin n) × Bool)} (hn : s.var 0 = n) (h1 : s.var 1 = W.length)
    (h9 : HoldsWord s 9 W) (hKW : W.length * n ≤ K) (hBW : W.length * n < B)
    (hKW' : W.length * 3 ≤ K) (hBW' : W.length * 3 ≤ B) :
    Runs B (fun _ => K) readWord s
      (W.length * (W.length * (95 * n + 18) + 21 * n + 38) + 5) fun s' =>
      ∃ (L : List (BraidGroup n)) (e : ℕ), e ≤ W.length ∧
        IsPadded (bandSubmonoid n) (dualGarside n) L ∧ L.length = W.length ∧
        bandMk n (FreeGroup.mk W) = dualGarside n ^ (-(e : ℤ)) * L.prod ∧ HoldsBraids s' L ∧
        s'.var 5 = W.length ∧ s'.var 2 = -(e : ℤ) ∧
        Frame [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7] s
          s' := by
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hnn2 : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
  have hWB : W.length < B := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hBW
  refine (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_
    (Runs.seq (Runs.loop (fun r s' => ∃ (L : List (BraidGroup n)) (e m : ℕ), e ≤ r ∧ m < n ∧
      toPerm n (dualGarside n) ^ e = toPerm n (dualGarside n) ^ m ∧
      IsPadded (bandSubmonoid n) (dualGarside n) L ∧ L.length = r ∧
      bandMk n (FreeGroup.mk (W.drop (W.length - r))) = dualGarside n ^ (-(e : ℤ)) * L.prod ∧
      HoldsBraids s' L ∧ s'.var 5 = r ∧ s'.var 2 = -(e : ℤ) ∧ s'.var 4 = m ∧
      s'.var 3 = W.length - r ∧
      Frame [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7] s s')
      W.length (W.length * (95 * n + 18) + 21 * n + 36) ?_ ?_ ?_) ?_))))).weaken
    (T := 1 + (1 + (1 + (1 + (W.length * (W.length * (95 * n + 18) + 21 * n + 36 + 2) + 1 + 0)))))
    (by ring_nf; omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · simp only [Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, eval_const, eval_var,
      Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h1, add_zero]
    exact ⟨trivial, by omega⟩
  · rintro r hr s' ⟨L, e, m, he, hm, hem, hL, hLr, hW, hHL, h5, h2, h4, h3, hfr⟩
    refine ⟨?_, ?_⟩
    · simp only [Cmp.eval, eval_const, eval_var, h3, decide_eq_true_eq]
      omega
    obtain ⟨q, hq⟩ : ∃ q, W.length = q + 1 + r := ⟨W.length - r - 1, by omega⟩
    have hqW : q < W.length := by omega
    have hdrop : W.drop (W.length - (r + 1)) = W[q] :: W.drop (W.length - r) := by
      rw [show W.length - (r + 1) = q by omega, show W.length - r = q + 1 by omega]
      exact List.drop_eq_getElem_cons hqW
    have n' := (hfr.1 0 (by decide)).trans hn
    obtain ⟨h9t, h9u, h9b⟩ := h9 q hqW
    rw [← hfr.2 9 (by decide)] at h9t h9u h9b
    obtain ⟨C, hC, f, hf, hfC, hCe⟩ := exists_letterFactor W[q].1.1 W[q].1.2 W[q].2 e
    rw [hem] at hfC
    refine (Runs.seq (Q := fun s₁ => s₁ = s'.setVar 3 ((q : ℕ) : ℤ)) (Runs.of_ok _ ?_ ?_) ?_).weaken
      (T := 1 + (27 + (13 * n + 2 + (r * (95 * n + 18) + 8 * n + 6 + 0)))) ?_ fun _ h => h
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_const, eval_var, h3]
      exact ⟨trivial, by omega⟩
    · simp only [Stmt.post, Op.eval, eval_const, eval_var, h3]
      congr 1
      omega
    · rintro s₁ rfl
      have f₁ : Frame [3] [] s' (s'.setVar 3 ((q : ℕ) : ℤ)) :=
        (Frame.refl _ _ s').setVar (by decide) _
      refine Runs.seq (decode_spec (hnn2.trans hB) ((f₁.1 0 (by decide)).trans n') (by simp)
        ((f₁.1 4 (by decide)).trans h4) hm ((f₁.1 2 (by decide)).trans h2) h9t h9u h9b (by omega)
        (by omega) (by omega)) fun s₂ ⟨v7, v8, v9, v2, v4, f₂⟩ => ?_
      have f₁₂ : Frame [2, 3, 4, 7, 8, 9, 13] [] s' s₂ :=
        (f₁.mono (by simp) (by simp)).trans (f₂.mono (by simp) (by simp))
      refine Runs.seq (fillLetter_spec (e := if W[q].2 then 0 else 1) (hnn.trans hK) (hnn.trans hB)
        ((f₁₂.1 0 (by decide)).trans n') v7 v8 ?_ ?_ hf) fun s₃ ⟨hs₃, f₃⟩ => ?_
      · rw [v9]
        split_ifs <;> rfl
      · split_ifs <;> omega
      rw [hfC] at hs₃
      have f₁₃ : Frame [2, 3, 4, 7, 8, 9, 12, 13] [2] s' s₃ :=
        (f₁₂.mono (by simp) (by simp)).trans (f₃.mono (by simp) (by simp))
      have hrn : (L.length + 1) * n ≤ W.length * n :=
        Nat.mul_le_mul_right n (by omega)
      refine Runs.seq ((push_spec hn2 hK hB hC hL ((f₁₃.1 0 (by decide)).trans n')
        ((f₁₃.1 5 (by decide)).trans (by rw [h5, hLr])) (hrn.trans hKW) (hrn.trans hBW.le) hs₃
          fun p hp => (hHL p hp).of_frame f₁₃ (by decide)).weaken (by rw [hLr]) fun _ h => h) ?_
      rintro s₄ ⟨L', hL', hprod, hlen, hHL', h5', f₄⟩
      have f₁₄ : Frame [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
          [1, 2, 3, 4, 5, 6, 7] s' s₄ :=
        (f₁₃.mono (by simp) (by simp)).trans (f₄.mono (by simp) (by simp))
      refine Runs.skip ⟨L', if W[q].2 then e else e + 1,
        if W[q].2 then m else if m + 1 = n then 0 else m + 1, ?_, ?_, ?_, hL', ?_, ?_, hHL', ?_, ?_,
          ?_, ?_, hfr.trans f₁₄⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs with hb hmn
        · exact hem
        · rw [pow_succ, hem, ← pow_succ, hmn, toPerm_dualGarside_pow_self, pow_zero]
        · rw [pow_succ, hem, ← pow_succ]
      · omega
      · rw [hdrop, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, hW, hprod, ← mul_assoc,
          ← mul_assoc]
        exact congrArg (· * L.prod) hCe
      · rw [h5', hlen, hLr]
      · rw [f₄.1 2 (by decide), f₃.1 2 (by decide), v2]
        split_ifs <;> rfl
      · rw [f₄.1 4 (by decide), f₃.1 4 (by decide), v4]
        split_ifs <;> rfl
      · rw [f₄.1 3 (by decide), f₃.1 3 (by decide), f₂.1 3 (by decide), Store.setVar_var_same]
        omega
    · have := Nat.mul_le_mul_right (95 * n + 18) hr.le
      omega
  · rintro s' ⟨L, e, m, -, -, -, -, -, -, -, -, -, -, h3, -⟩
    simp only [Cmp.eval, eval_const, eval_var, h3, decide_eq_false_iff_not]
    omega
  · refine ⟨[], 0, 0, le_rfl, by omega, rfl, trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [FreeGroup.one_eq_mk.symm]
    · intro q hq
      exact absurd hq (Nat.not_lt_zero q)
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, h1]
    · repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)
  · rintro s' ⟨L, e, m, he, -, -, hL, hLr, hW, hHL, h5, h2, -, -, hfr⟩
    rw [Nat.sub_self, List.drop_zero] at hW
    exact Runs.skip ⟨L, e, he, hL, hLr, hW, hHL, h5, h2, hfr⟩

end FurtherTheorems.BandWordProblem
