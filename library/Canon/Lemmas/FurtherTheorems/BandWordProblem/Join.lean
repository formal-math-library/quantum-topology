import Canon.Lemmas.FurtherTheorems.BandWordProblem.Read

/-!
# The word of a quotient

Specification of `joinWords`, which writes the letters of `V⁻¹ * W` for two words `V` and `W` in the
band generators and their inverses.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram

variable {n B K : ℕ}

/-- `copyLetter` copies the letter with the number `j` to the place of the letter with the number
`i`, with its exponent multiplied by `ε`. -/
theorem copyLetter_spec {s : Store} {i j : ℕ} {a b c ε : ℤ} (h12 : s.var 12 = i)
    (h13 : s.var 13 = j) (h18 : s.var 18 = ε) (ha : s.arr 0 (j * 3) = a)
    (hb : s.arr 0 (j * 3 + 1) = b) (hc : s.arr 0 (j * 3 + 2) = c) (hi : i * 3 + 3 ≤ K)
    (hj : j * 3 + 3 ≤ K) (hi' : i * 3 + 3 ≤ B) (hj' : j * 3 + 3 ≤ B) (haB : a.natAbs ≤ B)
    (hbB : b.natAbs ≤ B) (hcB : (c * ε).natAbs ≤ B) :
    Runs B (fun _ => K) copyLetter s 19 fun s' =>
      s'.arr 9 (i * 3) = a ∧ s'.arr 9 (i * 3 + 1) = b ∧ s'.arr 9 (i * 3 + 2) = c * ε ∧
      (∀ q, (q < i * 3 ∨ i * 3 + 2 < q) → s'.arr 9 q = s.arr 9 q) ∧
      Frame [13, 14, 15] [9] s s' := by
  have e0 : ((j : ℤ) * 3).toNat = j * 3 := by omega
  have e1 : ((j : ℤ) * 3 + 1).toNat = j * 3 + 1 := by omega
  have e2 : ((j : ℤ) * 3 + 1 + 1).toNat = j * 3 + 2 := by omega
  have d0 : ((i : ℤ) * 3).toNat = i * 3 := by omega
  have d1 : ((i : ℤ) * 3 + 1).toNat = i * 3 + 1 := by omega
  have d2 : ((i : ℤ) * 3 + 1 + 1).toNat = i * 3 + 2 := by omega
  refine (Runs.of_ok _ ?_ ?_).weaken (T := copyLetter.maxCost) (le_refl 19) fun _ h => h
  · simp only [copyLetter, Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval, eval_const,
      eval_var, Store.setVar_var_ite, Store.setArr_var, Store.setVar_arr, Store.setArr_arr_ite,
      Nat.reduceEqDiff, ↓reduceIte, h12, h13, h18, e0, e1, e2, d0, d1, d2, false_and, ha, hb, hc]
    and_intros
    all_goals first | trivial | omega
  · simp only [copyLetter, Stmt.block, Stmt.post, Op.eval, eval_const,
      eval_var, Store.setVar_var_ite, Store.setArr_var, Store.setVar_arr, Store.setArr_arr_ite,
      Nat.reduceEqDiff, ↓reduceIte, h12, h13, h18, e0, e1, e2, d0, d1, d2, false_and, ha, hb, hc,
      true_and]
    refine ⟨?_, ?_, fun q hq => ?_, ?_⟩
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by decide) _ _)

/-- `sourceLetter` finds the letter of `V` and `W` that becomes the letter with the number `i` of
`V⁻¹ * W`. -/
theorem sourceLetter_spec {s : Store} {i v : ℕ} (h12 : s.var 12 = i) (h22 : s.var 22 = v)
    (hi : i ≤ B) (hv : v ≤ B) (hB : 1 ≤ B) :
    Runs B (fun _ => K) sourceLetter s 7 fun s' =>
      s'.var 13 = (if i < v then v - i - 1 else i : ℕ) ∧ s'.var 18 = (if i < v then -1 else 1) ∧
      Frame [13, 18] [] s s' := by
  refine (Runs.of_ok _ ?_ ?_).weaken (T := sourceLetter.maxCost) (le_refl 7) fun _ h => h
  · simp only [sourceLetter, Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval,
      Cmp.eval, eval_const, eval_var, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h12, h22,
      add_zero, decide_eq_true_eq]
    and_intros
    any_goals first | trivial | omega
    split_ifs
    and_intros
    all_goals first | trivial | omega
  · simp only [sourceLetter, Stmt.block, Stmt.set, Stmt.post, Op.eval, Cmp.eval,
      eval_const, eval_var, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h12, h22, add_zero,
      decide_eq_true_eq, Nat.cast_lt]
    split_ifs with h
    · refine ⟨?_, by simp, ?_⟩
      · simp only [Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte]
        omega
      · repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)
    · refine ⟨by simp, by simp, ?_⟩
      repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)

/-- The letter with the number `i` of `V⁻¹ * W` comes from a letter of `V` and `W`. -/
theorem getElem_invRev_append {α : Type*} {V W : List (α × Bool)} {i : ℕ}
    (hi : i < (FreeGroup.invRev V ++ W).length) :
    ∃ (j : ℕ) (hj : j < (V ++ W).length), j = (if i < V.length then V.length - i - 1 else i) ∧
      (FreeGroup.invRev V ++ W)[i].1 = (V ++ W)[j].1 ∧
      (FreeGroup.invRev V ++ W)[i].2 = if i < V.length then !(V ++ W)[j].2 else (V ++ W)[j].2 := by
  have hi' : i < V.length + W.length := by simpa using hi
  by_cases h : i < V.length
  · refine ⟨V.length - i - 1, by rw [List.length_append]; omega, by rw [if_pos h], ?_, ?_⟩
    · rw [List.getElem_append_left (by simpa using h), List.getElem_append_left (by omega)]
      simp [FreeGroup.invRev, Nat.sub_right_comm]
    · rw [if_pos h, List.getElem_append_left (by simpa using h),
        List.getElem_append_left (by omega)]
      simp [FreeGroup.invRev, Nat.sub_right_comm]
  · refine ⟨i, by rw [List.length_append]; omega, by rw [if_neg h], ?_, ?_⟩
    · rw [List.getElem_append_right (by simpa using h), List.getElem_append_right (by omega)]
      simp
    · rw [if_neg h, List.getElem_append_right (by simpa using h),
        List.getElem_append_right (by omega)]
      simp

/-- `joinWords` writes the letters of `V⁻¹ * W` to the array `9`, from those of `V` and `W` in the
array `0`. -/
theorem joinWords_spec {s : Store} {V W : List ((Fin n × Fin n) × Bool)}
    (h1 : s.var 1 = (V.length + W.length : ℕ)) (h22 : s.var 22 = V.length)
    (h0 : HoldsWord s 0 (V ++ W)) (hK : (V.length + W.length) * 3 ≤ K)
    (hB : (V.length + W.length) * 3 ≤ B) (hnB : n ≤ B) (hB1 : 1 ≤ B) :
    Runs B (fun _ => K) joinWords s ((V.length + W.length) * 29 + 2) fun s' =>
      HoldsWord s' 9 (FreeGroup.invRev V ++ W) ∧ Frame [12, 13, 14, 15, 18] [9] s s' := by
  refine (Runs.of_ok_seq _ ?_ (Runs.seq (Runs.loop (fun i s' => s'.var 12 = i ∧
      (∀ j (hj : j < (FreeGroup.invRev V ++ W).length), j < i →
        s'.arr 9 (j * 3) = (((FreeGroup.invRev V ++ W)[j].1.1 : ℕ) : ℤ) + 1 ∧
        s'.arr 9 (j * 3 + 1) = (((FreeGroup.invRev V ++ W)[j].1.2 : ℕ) : ℤ) + 1 ∧
        s'.arr 9 (j * 3 + 2) = if (FreeGroup.invRev V ++ W)[j].2 then 1 else -1) ∧
      Frame [12, 13, 14, 15, 18] [9] s s') (V.length + W.length) 27 ?_ ?_ ?_) ?_)).weaken
    (T := 1 + ((V.length + W.length) * (27 + 2) + 1 + 0)) (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · rintro i hi s' ⟨h12, h9, hfr⟩
    have h1' := (hfr.1 1 (by decide)).trans h1
    have hi' : i < (FreeGroup.invRev V ++ W).length := by simpa using hi
    obtain ⟨j, hj, hjv, e1, e2⟩ := getElem_invRev_append hi'
    obtain ⟨ha, hb, hc⟩ := h0 j hj
    have hj' : j < V.length + W.length := by simpa using hj
    have ht := (V ++ W)[j].1.1.isLt
    have hu := (V ++ W)[j].1.2.isLt
    refine ⟨?_, ?_⟩
    · simp only [Cmp.eval, eval_var, h12, h1', decide_eq_true_eq]
      exact_mod_cast hi
    refine (Runs.seq (sourceLetter_spec h12 ((hfr.1 22 (by decide)).trans h22) (by omega) (by omega)
      hB1) ?_).weaken (T := 7 + (19 + (1 + 0))) (le_refl 27) fun _ h => h
    rintro s₁ ⟨h13, h18, f₁⟩
    rw [← hjv] at h13
    have f₁' : Frame [12, 13, 14, 15, 18] [9] s s₁ := hfr.trans (f₁.mono (by simp) (by simp))
    rw [← f₁'.2 0 (by decide)] at ha hb hc
    refine Runs.seq (copyLetter_spec ((f₁.1 12 (by decide)).trans h12) h13 h18 ha hb hc (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_) ?_
    · split_ifs <;> omega
    rintro s₂ ⟨ha', hb', hc', hout, f₂⟩
    have h12' : s₂.var 12 = i := by rw [f₂.1 12 (by decide), f₁.1 12 (by decide), h12]
    refine Runs.of_ok_seq _ ?_ (Runs.skip ⟨?_, fun q hq hqi => ?_, ?_⟩)
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_const, eval_var, h12']
      exact ⟨trivial, by omega⟩
    · simp [Stmt.post, Op.eval, Atom.eval, h12']
    · simp only [Stmt.post, Store.setVar_arr]
      by_cases hqi' : q = i
      · subst hqi'
        rw [e1, e2]
        refine ⟨ha', hb', hc'.trans ?_⟩
        by_cases hq' : q < V.length <;> cases (V ++ W)[j].2 <;> simp [hq']
      · have hlt : q < i := by omega
        rw [hout _ (Or.inl (by omega)), hout _ (Or.inl (by omega)), hout _ (Or.inl (by omega)),
          f₁.2 9 (by decide)]
        exact h9 q hq hlt
    · exact (f₁'.trans (f₂.mono (by simp) (by simp))).setVar (by decide) _
  · rintro s' ⟨h12, -, hfr⟩
    simp [Cmp.eval, Atom.eval, h12, (hfr.1 1 (by decide)).trans h1]
  · refine ⟨by simp [Stmt.set, Stmt.post, Op.eval, Atom.eval], fun j hj hj' =>
      absurd hj' (Nat.not_lt_zero _), ?_⟩
    exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨-, h9, hfr⟩
    exact Runs.skip ⟨fun j hj => h9 j hj (by simpa using hj), hfr⟩

end FurtherTheorems.BandWordProblem
