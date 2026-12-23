import Canon.Lemmas.FurtherTheorems.BandWordProblem.Cycles
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Tables
import Canon.Lemmas.RAM.WordProgram.Scans

/-!
# The tables of a letter and of a greatest common prefix

Specifications of `fillLetter`, which writes the table of the canonical factor of a letter, and of
`meetTable`, which finds the permutation of the greatest common prefix of two canonical factors from
the labels of their cycles, in one passage through the strands.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram

variable {n B K : ℕ}

/-- `fillLetter` writes the table of the transposition of the strands `t` and `u`, after the cyclic
shift `f` by the number `e` in the variable `9`, to the array `2`, within `13 * n + 2`
instructions. -/
theorem fillLetter_spec (hK : n ≤ K) (hB : n ≤ B) {s : Store} {t u : Fin n} {e : ℕ}
    {f : Fin n → Fin n} (hn : s.var 0 = n) (h7 : s.var 7 = ((t : ℕ) : ℤ))
    (h8 : s.var 8 = ((u : ℕ) : ℤ)) (h9 : s.var 9 = e) (he : e ≤ 1)
    (hf : ∀ i : Fin n, (f i : ℕ) = if (i : ℕ) + e = n then 0 else i + e) :
    Runs B (fun _ => K) fillLetter s (13 * n + 2) fun s' =>
      HoldsTable s' 2 0 (Equiv.swap t u ∘ f) ∧ Frame [12, 13] [2] s s' := by
  refine (runs_forStrands hn hB (fun i s' => (∀ j : Fin n, (j : ℕ) < i →
    s'.arr 2 j = ((Equiv.swap t u (f j) : ℕ) : ℤ)) ∧ Frame [12, 13] [2] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨h2, hfr⟩
    have h7' := (hfr.1 7 (by decide)).trans h7
    have h8' := (hfr.1 8 (by decide)).trans h8
    have h9' := (hfr.1 9 (by decide)).trans h9
    have hi := i.isLt
    have ht := t.isLt
    have hu := u.isLt
    have hfi := hf i
    have hfi' := (f i).isLt
    have e1 : (if ((i : ℕ) : ℤ) + (e : ℤ) = n then 0 else ((i : ℕ) : ℤ) + (e : ℤ)) =
        ((f i : ℕ) : ℤ) := by
      rw [hfi]
      split_ifs <;> omega
    have e2 : (Equiv.swap t u (f i) : ℕ) = if (f i : ℕ) = t then (u : ℕ) else
        if (f i : ℕ) = u then (t : ℕ) else f i := by
      simp only [Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    have e3 : (if (f i : ℕ) = t then ((u : ℕ) : ℤ) else
        if (f i : ℕ) = u then ((t : ℕ) : ℤ) else (f i : ℕ)) =
          ((Equiv.swap t u (f i) : ℕ) : ℤ) := by
      rw [e2]
      split_ifs <;> rfl
    have h3 := (Equiv.swap t u (f i)).isLt
    simp only [Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval, eval_const,
      eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr, Store.setArr_var,
      Store.ite_setVar, ite_setVar_setVar, Nat.reduceEqDiff, ↓reduceIte, h0, h12, h7', h8', h9',
      add_zero, decide_eq_true_eq, Int.toNat_natCast, e1, Nat.cast_inj, e3]
    refine ⟨?_, trivial, trivial, fun j hj => ?_, ?_⟩
    · and_intros
      · trivial
      · omega
      · split_ifs
        exact ⟨trivial, by omega⟩
      · split_ifs <;> exact ⟨trivial, by omega⟩
      all_goals first | trivial | omega
    · by_cases hji : j = i
      · subst hji
        simp
      · have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        simp only [this, and_false, ↓reduceIte]
        exact h2 j (by omega)
    · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by decide) _ _)
  · change n * (10 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h2, hfr⟩
    exact ⟨fun i => by rw [zero_add, h2 i i.isLt]; rfl, hfr⟩

/-- `insertStrand` inserts the strand `i` behind the strand `m` in the variable `16`, if `m < i` has
the same two labels as `i`; otherwise it changes nothing but the variable `18`. -/
theorem insertStrand_spec (hK : n ≤ K) (hB : n ≤ B) {s : Store} {i : Fin n} {a b : Fin n → Fin n}
    (h12 : s.var 12 = ((i : ℕ) : ℤ)) (h13 : s.var 13 = ((a i : ℕ) : ℤ))
    (h14 : s.var 14 = ((b i : ℕ) : ℤ)) (h3 : ∀ j : Fin n, s.arr 3 j = ((a j : ℕ) : ℤ))
    (h4 : ∀ j : Fin n, s.arr 4 j = ((b j : ℕ) : ℤ)) :
    insertStrand.ok B (fun _ => K) s ∧
      ((∃ m : Fin n, m < i ∧ a m = a i ∧ b m = b i ∧ s.var 16 = ((m : ℕ) : ℤ) ∧
          ∃ s₁, Frame [18] [] s s₁ ∧ insertStrand.post s =
            (s₁.setVar 17 (s.arr 5 m)).setArr 5 m ((i : ℕ) : ℤ)) ∨
        ((∀ m : Fin n, m < i → a m = a i → b m = b i → s.var 16 ≠ ((m : ℕ) : ℤ)) ∧
          Frame [18] [] s (insertStrand.post s))) := by
  have hi := i.isLt
  by_cases hv : 0 ≤ s.var 16 ∧ s.var 16 < ((i : ℕ) : ℤ)
  · obtain ⟨m, hm⟩ : ∃ m : Fin n, s.var 16 = ((m : ℕ) : ℤ) :=
      ⟨⟨(s.var 16).toNat, by omega⟩, (Int.toNat_of_nonneg hv.1).symm⟩
    have hmi : (m : ℕ) < i := by omega
    have hm' := m.isLt
    have heq : ∀ m' : Fin n, s.var 16 = ((m' : ℕ) : ℤ) → m' = m := fun m' h =>
      Fin.ext (by omega)
    have ham := h3 m
    have hbm := h4 m
    by_cases ha : (a m : ℕ) = a i
    · by_cases hb : (b m : ℕ) = b i
      · rw [ha] at ham
        rw [hb] at hbm
        refine ⟨?_, Or.inl ⟨m, hmi, Fin.ext ha, Fin.ext hb, hm,
          (s.setVar 18 (a i : ℕ)).setVar 18 (b i : ℕ),
          ((Frame.refl _ _ s).setVar (by decide) _).setVar (by decide) _, ?_⟩⟩
        · simp only [insertStrand, Stmt.block, Stmt.ok, Stmt.post, Cmp.eval, eval_const, eval_var,
            Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, h12, h13, h14,
            hm, decide_eq_true_eq, Int.toNat_natCast, Nat.cast_lt, hmi, ham, hbm, Nat.cast_nonneg]
          and_intros
          all_goals first | trivial | omega
        · simp only [insertStrand, Stmt.block, Stmt.post, Cmp.eval, eval_const, eval_var,
            Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, h12, h13, h14,
            hm, decide_eq_true_eq, Int.toNat_natCast, Nat.cast_lt, hmi, ham, hbm, Nat.cast_nonneg]
      · rw [ha] at ham
        refine ⟨?_, Or.inr ⟨fun m' _ _ hb' hm' => hb (by rw [← hb', heq m' hm']), ?_⟩⟩
        · simp only [insertStrand, Stmt.block, Stmt.ok, Stmt.post, Cmp.eval, eval_const, eval_var,
            Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, h12, h13, h14,
            hm, decide_eq_true_eq, Int.toNat_natCast, Nat.cast_lt, hmi, ham, hbm, Nat.cast_nonneg,
            Nat.cast_inj, hb]
          and_intros
          all_goals first | trivial | omega
        · simp only [insertStrand, Stmt.block, Stmt.post, Cmp.eval, eval_const, eval_var,
            Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, h12, h13, h14,
            hm, decide_eq_true_eq, Int.toNat_natCast, Nat.cast_lt, hmi, ham, hbm, Nat.cast_nonneg,
            Nat.cast_inj, hb]
          exact ((Frame.refl _ _ s).setVar (by decide) _).setVar (by decide) _
    · refine ⟨?_, Or.inr ⟨fun m' _ ha' _ hm' => ha (by rw [← ha', heq m' hm']), ?_⟩⟩
      · simp only [insertStrand, Stmt.block, Stmt.ok, Stmt.post, Cmp.eval, eval_const, eval_var,
          Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h12, h13, hm, decide_eq_true_eq,
          Int.toNat_natCast, Nat.cast_lt, hmi, ham, Nat.cast_nonneg, Nat.cast_inj, ha]
        and_intros
        all_goals first | trivial | omega
      · simp only [insertStrand, Stmt.block, Stmt.post, Cmp.eval, eval_const, eval_var,
          Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h12, h13, hm, decide_eq_true_eq,
          Int.toNat_natCast, Nat.cast_lt, hmi, ham, Nat.cast_nonneg, Nat.cast_inj, ha]
        exact (Frame.refl _ _ s).setVar (by decide) _
  · have h16 : ∀ m : Fin n, m < i → a m = a i → b m = b i → s.var 16 ≠ ((m : ℕ) : ℤ) :=
      fun m hmi _ _ hm => hv (by rw [hm]; exact ⟨by omega, Nat.cast_lt.2 hmi⟩)
    by_cases h0 : 0 ≤ s.var 16
    · have h1 : ¬ s.var 16 < ((i : ℕ) : ℤ) := fun h => hv ⟨h0, h⟩
      simp only [insertStrand, Stmt.ok, Stmt.post, Cmp.eval, eval_const, eval_var, h12,
        decide_eq_true_eq, h0, h1, ↓reduceIte]
      exact ⟨trivial, Or.inr ⟨h16, Frame.refl _ _ s⟩⟩
    · simp only [insertStrand, Stmt.ok, Stmt.post, Cmp.eval, eval_const, eval_var,
        decide_eq_true_eq, h0, ↓reduceIte]
      exact ⟨trivial, Or.inr ⟨h16, Frame.refl _ _ s⟩⟩

/-- `meetTable` writes the inverse of the permutation `τ` to the array `5`, when two strands lie on
one cycle of `τ` exactly if they have the same labels `a` and `b` in the arrays `3` and `4`, within
`32 * n + 2` instructions. -/
theorem meetTable_spec (hK : n * n ≤ K) (hB : n * n ≤ B) {s : Store} {a b : Fin n → Fin n}
    {τ : Equiv.Perm (Fin n)} (hτ : IsDescending τ) (hn : s.var 0 = n) (h3 : HoldsTable s 3 0 a)
    (h4 : HoldsTable s 4 0 b) (hab : ∀ x y, (a x = a y ∧ b x = b y) ↔ τ.SameCycle x y) :
    Runs B (fun _ => K) meetTable s (32 * n + 2) fun s' =>
      HoldsTable s' 5 0 (τ⁻¹ : Equiv.Perm (Fin n)) ∧
        Frame [12, 13, 14, 15, 16, 17, 18] [5, 7] s s' := by
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hkey : ∀ x y : Fin n, (a x : ℕ) * n + b x = a y * n + b y ↔ τ.SameCycle x y := by
    intro x y
    rw [← hab, Fin.ext_iff, Fin.ext_iff]
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have hx := (b x).isLt
    have hy := (b y).isLt
    rcases lt_trichotomy (a x : ℕ) (a y) with h1 | h1 | h1
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · rw [h1] at h
      exact ⟨h1, by omega⟩
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  refine (runs_forStrands hn (hnn.trans hB) (fun i s' =>
    IsBuilt τ (fun x => (a x : ℕ) * n + b x) i (s'.arr 7) (s'.arr 5) ∧
      Frame [12, 13, 14, 15, 16, 17, 18] [5, 7] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨hb, hfr⟩
    have h3' : ∀ j : Fin n, s'.arr 3 j = ((a j : ℕ) : ℤ) := fun j => by
      rw [hfr.2 3 (by decide), ← h3 j, zero_add]
    have h4' : ∀ j : Fin n, s'.arr 4 j = ((b j : ℕ) : ℤ) := fun j => by
      rw [hfr.2 4 (by decide), ← h4 j, zero_add]
    have hi := i.isLt
    have hai := (a i).isLt
    have hbi := (b i).isLt
    have hlt : (a i : ℕ) * n + b i < n * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hai)
      rw [Nat.succ_mul] at this
      omega
    have e : (((a i : ℕ) : ℤ) * (n : ℤ) + ((b i : ℕ) : ℤ)).toNat = a i * n + b i := by
      have : ((a i : ℕ) : ℤ) * (n : ℤ) + ((b i : ℕ) : ℤ) = ((a i * n + b i : ℕ) : ℤ) := by
        push_cast
        ring
      rw [this, Int.toNat_natCast]
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = ((((((s'.setVar 13 (a i : ℕ)).setVar 14 (b i : ℕ)).setVar 15
      ((a i : ℕ) * n)).setVar 15 ((a i : ℕ) * n + (b i : ℕ))).setVar 16
        (s'.arr 7 (a i * n + b i))).setArr 7 (a i * n + b i) (i : ℕ)).setVar 17 (i : ℕ) := ⟨_, rfl⟩
    have hv : s₁.var 0 = n ∧ s₁.var 12 = ((i : ℕ) : ℤ) ∧ s₁.var 13 = ((a i : ℕ) : ℤ) ∧
        s₁.var 14 = ((b i : ℕ) : ℤ) ∧ s₁.var 16 = s'.arr 7 (a i * n + b i) ∧
          s₁.var 17 = ((i : ℕ) : ℤ) := by
      simp only [hs₁, Store.setVar_var_ite, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h0, h12,
        and_self]
    have hr : s₁.arr 3 = s'.arr 3 ∧ s₁.arr 4 = s'.arr 4 ∧ s₁.arr 5 = s'.arr 5 ∧
        ∀ x, s₁.arr 7 x = if x = a i * n + b i then ((i : ℕ) : ℤ) else s'.arr 7 x := by
      rw [hs₁]
      refine ⟨rfl, rfl, rfl, fun x => ?_⟩
      simp only [Store.setArr_arr_ite, Store.setVar_arr, true_and]
    have hfr₁ : Frame [12, 13, 14, 15, 16, 17, 18] [5, 7] s s₁ := by
      rw [hs₁]
      repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by decide) _ _)
    obtain ⟨v0, v12, v13, v14, v16, v17⟩ := hv
    obtain ⟨r3, r4, r5, r7⟩ := hr
    obtain ⟨hok, hcase⟩ := insertStrand_spec (hnn.trans hK) (hnn.trans hB) v12 v13 v14
      (fun j => by rw [r3, h3' j]) (fun j => by rw [r4, h4' j])
    have hpost : (insertStrand.post s₁).var 0 = n ∧
        (insertStrand.post s₁).var 12 = ((i : ℕ) : ℤ) ∧
        (∃ k : Fin n, (insertStrand.post s₁).var 17 = ((k : ℕ) : ℤ)) ∧
        IsBuilt τ (fun x => (a x : ℕ) * n + b x) (i + 1) ((insertStrand.post s₁).arr 7)
          (((insertStrand.post s₁).setArr 5 i ((insertStrand.post s₁).var 17)).arr 5) ∧
        Frame [12, 13, 14, 15, 16, 17, 18] [5, 7] s (insertStrand.post s₁) := by
      rcases hcase with ⟨m, hmi, ham, hbm, hm16, s₂, hf₂, hp⟩ | ⟨hno, hf₂⟩
      · obtain ⟨k, -, -, hk, -⟩ := hb.next m hmi
        rw [hp]
        simp only [Store.setArr_var, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte,
          hf₂.1 0 (by decide), hf₂.1 12 (by decide), v0, v12, r5]
        refine ⟨trivial, trivial, ⟨k, hk⟩, hb.step_old hkey hmi ((hab m i).1 ⟨ham, hbm⟩)
          (v16.symm.trans hm16) (fun x => ?_) (fun x => ?_), ?_⟩
        · rw [Store.setArr_arr_ne_arr _ _ _ _ (by decide), Store.setVar_arr, hf₂.2 7 (by decide),
            r7]
        · simp only [Store.setArr_arr_ite, true_and, Store.setVar_arr, hf₂.2 5 (by decide), r5]
        · refine Frame.setArr (Frame.setVar (hfr₁.trans (hf₂.mono ?_ ?_)) (by decide) _)
            (by decide) _ _ <;> simp
      · rw [hf₂.1 0 (by decide), hf₂.1 12 (by decide), hf₂.1 17 (by decide)]
        refine ⟨v0, v12, ⟨i, v17⟩, hb.step_new hkey (fun m hmi hs hm => ?_) (fun x => ?_)
          (fun x => ?_), hfr₁.trans (hf₂.mono ?_ ?_)⟩
        · obtain ⟨ham, hbm⟩ := (hab m i).2 hs
          exact hno m hmi ham hbm (v16.trans hm)
        · rw [hf₂.2 7 (by decide), r7]
        · simp only [Store.setArr_arr_ite, true_and, hf₂.2 5 (by decide), r5, v17]
        · simp
        · simp
    obtain ⟨p0, p12, ⟨k, pk⟩, pb, pf⟩ := hpost
    have hk := k.isLt
    simp only [Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, eval_const,
      eval_var, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff,
      ↓reduceIte, h0, h12, add_zero, Int.toNat_natCast, h3', h4', e, ← hs₁, p0, p12, pk]
    rw [pk] at pb
    refine ⟨?_, trivial, trivial, ?_, ?_⟩
    · and_intros
      all_goals first | trivial | exact hok | omega
    · exact pb
    · exact (pf.setArr (by decide) _ _).setVar (by decide) _
  · change n * (29 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h, hfr⟩
    exact ⟨fun j => by rw [zero_add, h.inv_apply hτ j], hfr⟩

end FurtherTheorems.BandWordProblem
