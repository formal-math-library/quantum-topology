import Canon.Lemmas.FurtherTheorems.BandWordProblem.Letters
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Push

/-!
# Writing the left-canonical form

Specifications of `emitFactor`, `keepFactor` and `writeForm`: from the tables of a padded list of
canonical factors and a power of `δ` to the list of numbers that describes the left-canonical form.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram Braid Braid.BraidGroup

variable {n B K : ℕ}

/-- The numbers that stand for a positive word in the band generators: the two strands of each
letter, numbered from `1`. -/
def wordEntries (w : List (Fin n × Fin n)) : List ℤ :=
  w.flatMap fun x => [((x.1 : ℕ) : ℤ) + 1, ((x.2 : ℕ) : ℤ) + 1]

/-- There are two numbers for each letter. -/
theorem length_wordEntries (w : List (Fin n × Fin n)) : (wordEntries w).length = 2 * w.length := by
  simp [wordEntries, List.length_flatMap, mul_comm]

/-- A list of numbers is written behind another one. -/
theorem holds_append {s : Store} {r o : ℕ} {l l' : List ℤ} (h : WordProgram.Holds s r o l)
    (h' : WordProgram.Holds s r (o + l.length) l') : WordProgram.Holds s r o (l ++ l') := by
  intro i hi
  rcases Nat.lt_or_ge i l.length with hlt | hge
  · rw [h i hlt, List.getD_append _ _ _ _ hlt]
  · obtain ⟨j, rfl⟩ : ∃ j, i = l.length + j := ⟨i - l.length, by omega⟩
    rw [← add_assoc, h' j (by rw [List.length_append] at hi; omega),
      List.getD_append_right _ _ _ _ hge, Nat.add_sub_cancel_left]

/-- At most one letter comes from each strand. -/
theorem length_descents_le (π : Equiv.Perm (Fin n)) (r : ℕ) : (descents π r).length ≤ r := by
  rw [descents, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- `emitFactor` writes the letters of the canonical factor with the table of `π` at the place
`base` to the output, from the place `p + 1` on, and counts them. -/
theorem emitFactor_spec {s : Store} {base p : ℕ} {π : Equiv.Perm (Fin n)} (hn : s.var 0 = n)
    (h11 : s.var 11 = base) (h20 : s.var 20 = p) (h1 : HoldsTable s 1 base π) (hK1 : base + n ≤ K)
    (hB1 : base + n ≤ B) (hK : p + 1 + 2 * n ≤ K) (hB : p + 1 + 2 * n ≤ B) :
    Runs B (fun _ => K) emitFactor s (17 * n + 4) fun s' =>
      s'.var 19 = (descents π n).length ∧ s'.var 13 = (p + 1 + 2 * (descents π n).length : ℕ) ∧
      WordProgram.Holds s' 8 (p + 1) (wordEntries (descents π n)) ∧
      (∀ i ≤ p, s'.arr 8 i = s.arr 8 i) ∧ Frame [12, 13, 14, 15, 19] [8] s s' := by
  refine (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.seq (Runs.loop
    (fun r s' => s'.var 12 = n - r ∧ s'.var 19 = (descents π r).length ∧
      s'.var 13 = (p + 1 + 2 * (descents π r).length : ℕ) ∧
      WordProgram.Holds s' 8 (p + 1) (wordEntries (descents π r)) ∧
      (∀ i ≤ p, s'.arr 8 i = s.arr 8 i) ∧ Frame [12, 13, 14, 15, 19] [8] s s') n 15 ?_ ?_ ?_)
    fun s' h => Runs.skip h.2)))).weaken (T := 1 + (1 + (1 + (n * (15 + 2) + 1 + 0)))) (by omega)
    fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · simp only [Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, eval_const, eval_var,
      Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h20, add_zero]
    exact ⟨trivial, by omega⟩
  · simp only [Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, eval_const, eval_var,
      Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, hn, add_zero]
    exact ⟨trivial, by omega⟩
  · rintro r hr s' ⟨h12, h19, h13, h8, hp, hfr⟩
    have hlen := length_descents_le π r
    set i : Fin n := ⟨n - (r + 1), by omega⟩ with hi
    have hir : (i : ℕ) + (r + 1) = n := by simp [hi]; omega
    have e12 : s'.var 12 - 1 = ((i : ℕ) : ℤ) := by omega
    have h11' := (hfr.1 11 (by decide)).trans h11
    have e1 : ((base : ℤ) + ((i : ℕ) : ℤ)).toNat = base + i := by omega
    have hπ : s'.arr 1 (base + i) = ((π i : ℕ) : ℤ) := by rw [hfr.2 1 (by decide), h1 i]
    have hd := descents_succ π hir
    refine ⟨?_, ?_⟩
    · simp only [Cmp.eval, eval_const, eval_var, h12]
      exact decide_eq_true (by omega)
    by_cases hlt : (π i : ℕ) < i
    · rw [if_pos (show π i < i from hlt)] at hd
      have hl : (descents π (r + 1)).length = (descents π r).length + 1 := by simp [hd]
      have e2 : (((p + 1 + 2 * (descents π r).length : ℕ) : ℤ) + 1).toNat =
          p + 1 + 2 * (descents π r).length + 1 := by omega
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval, eval_const,
          eval_var, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff,
          ↓reduceIte, e12, h11', e1, hπ, h13, h19, decide_eq_true_eq, Nat.cast_lt, hlt]
        and_intros
        all_goals first | trivial | omega
      · simp only [Stmt.block, Stmt.post, Op.eval, Cmp.eval, eval_const,
          eval_var, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff,
          ↓reduceIte, e12, h11', e1, hπ, h13, h19, decide_eq_true_eq, Nat.cast_lt, hlt, hl, e2,
          Int.toNat_natCast]
        refine ⟨by omega, by omega, by omega, ?_, fun q hq => ?_, ?_⟩
        · have hw : wordEntries (descents π (r + 1)) = wordEntries (descents π r) ++
              [((i : ℕ) : ℤ) + 1, ((π i : ℕ) : ℤ) + 1] := by
            simp [hd, wordEntries]
          rw [hw]
          refine holds_append (h8.congr fun q hq => ?_) fun q hq => ?_
          · rw [length_wordEntries] at hq
            simp only [Store.setArr_arr_ite, Store.setVar_arr, true_and]
            rw [if_neg (by omega), if_neg (by omega)]
          · rw [length_wordEntries]
            simp only [Store.setArr_arr_ite, Store.setVar_arr, true_and]
            rcases q with _ | _ | q
            · simp
            · simp
            · simp at hq
        · simp only [Store.setArr_arr_ite, Store.setVar_arr, true_and]
          rw [if_neg (by omega), if_neg (by omega), hp q hq]
        · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
            refine Frame.setArr ?_ (by decide) _ _)
    · rw [if_neg (show ¬ π i < i from hlt), List.append_nil] at hd
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval, eval_const,
          eval_var, Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, e12, h11',
          e1, hπ, decide_eq_true_eq, Nat.cast_lt, hlt]
        and_intros
        all_goals first | trivial | omega
      · simp only [Stmt.block, Stmt.post, Op.eval, Cmp.eval, eval_const, eval_var,
          Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff, ↓reduceIte, e12, h11', e1, hπ,
          decide_eq_true_eq, Nat.cast_lt, hlt, hd]
        refine ⟨by omega, h19, h13, h8, hp, ?_⟩
        repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _)
  · rintro s' ⟨h12, -⟩
    simp [Cmp.eval, Atom.eval, h12]
  · refine ⟨?_, ?_, ?_, ?_, fun i _ => rfl, ?_⟩
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, hn]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, descents]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, descents, h20]
    · intro i hi
      simp [descents, wordEntries] at hi
    · repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)

/-- The numbers that stand for a list of canonical factors: for each factor, the number of its
letters and its letters. -/
noncomputable def formEntries (L : List (BraidGroup n)) : List ℤ :=
  L.flatMap fun A => ((descents (toPerm n A) n).length : ℤ) :: wordEntries (descents (toPerm n A) n)

/-- The numbers for a list with one more factor. -/
theorem formEntries_concat (L : List (BraidGroup n)) (A : BraidGroup n) :
    formEntries (L ++ [A]) = formEntries L ++ ((descents (toPerm n A) n).length : ℤ) ::
      wordEntries (descents (toPerm n A) n) := by
  simp [formEntries]

open scoped Classical in
/-- The factors of a list other than `1` and `δ`. -/
noncomputable def proper (L : List (BraidGroup n)) : List (BraidGroup n) :=
  L.filter fun A => A ≠ 1 ∧ A ≠ dualGarside n

open scoped Classical in
/-- `keepFactor` adds the canonical factor `A`, whose letters stand behind the place `p`, to the
output of the factors `T`, or to the exponent of `δ`. -/
theorem keepFactor_spec (hn2 : 2 ≤ n) {s : Store} {A : BraidGroup n} {T : List (BraidGroup n)}
    {e : ℤ} (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) (hn : s.var 0 = n)
    (h2 : s.var 2 = e + T.count (dualGarside n))
    (h20 : s.var 20 = (2 + (formEntries (proper T)).length : ℕ))
    (h21 : s.var 21 = (proper T).length) (h8 : WordProgram.Holds s 8 2 (formEntries (proper T)))
    (h19 : s.var 19 = (descents (toPerm n A) n).length)
    (h13 : s.var 13 =
      (2 + (formEntries (proper T)).length + 1 + 2 * (descents (toPerm n A) n).length : ℕ))
    (hw : WordProgram.Holds s 8 (2 + (formEntries (proper T)).length + 1)
      (wordEntries (descents (toPerm n A) n)))
    (hK : 2 + (formEntries (proper T)).length + 1 + 2 * n ≤ K)
    (hB : 2 + (formEntries (proper T)).length + 1 + 2 * n ≤ B) (hBe : e.natAbs + T.length < B) :
    Runs B (fun _ => K) keepFactor s 8 fun s' =>
      s'.var 2 = e + (T ++ [A]).count (dualGarside n) ∧
      s'.var 20 = (2 + (formEntries (proper (T ++ [A]))).length : ℕ) ∧
      s'.var 21 = (proper (T ++ [A])).length ∧
      WordProgram.Holds s' 8 2 (formEntries (proper (T ++ [A]))) ∧
      Frame [2, 14, 20, 21] [8] s s' := by
  have h0 := length_descents_eq_zero_iff hA
  have h1 := length_descents_add_one_eq_iff (by omega) hA
  have hT : (proper T).length ≤ T.length := List.length_filter_le _ _
  have hTc : T.count (dualGarside n) ≤ T.length := List.count_le_length
  have hlen := length_descents_le (toPerm n A) n
  refine (Runs.of_ok _ ?_ ?_).weaken (T := keepFactor.maxCost) (le_refl 8) fun _ h => h
  · simp only [keepFactor, Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval,
      eval_const, eval_var, Store.setVar_var_ite, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte,
      h19, h2, h20, h21, h13, hn, add_zero]
    split_ifs <;> and_intros <;> first | trivial | omega
  by_cases hAδ : A = dualGarside n
  · have hc : (T ++ [A]).count (dualGarside n) = T.count (dualGarside n) + 1 := by simp [hAδ]
    have hp : proper (T ++ [A]) = proper T := by simp [proper, hAδ]
    have h3 := h1.2 hAδ
    have h4 : (0 : ℤ) < ((descents (toPerm n A) n).length : ℤ) := by omega
    have h5 : ((descents (toPerm n A) n).length : ℤ) + 1 = n := by omega
    simp only [keepFactor, Stmt.block, Stmt.post, Op.eval, Cmp.eval, eval_const, eval_var,
      Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, h19, h2, hn, hc, hp, h4, h5,
      decide_true]
    refine ⟨by push_cast; ring, h20, h21, h8, ?_⟩
    repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)
  by_cases hA1 : A = 1
  · have hc : (T ++ [A]).count (dualGarside n) = T.count (dualGarside n) := by simp [hAδ]
    have hp : proper (T ++ [A]) = proper T := by simp [proper, hA1]
    have h4 : ¬ (0 : ℤ) < ((descents (toPerm n A) n).length : ℤ) := by
      rw [h0.2 hA1]
      exact lt_irrefl _
    simp only [keepFactor, Stmt.post, Cmp.eval, eval_const, eval_var, ↓reduceIte, h19, hc, hp, h4,
      decide_false, Bool.false_eq_true]
    exact ⟨h2, h20, h21, h8, Frame.refl _ _ s⟩
  · have hc : (T ++ [A]).count (dualGarside n) = T.count (dualGarside n) := by simp [hAδ]
    have hp : proper (T ++ [A]) = proper T ++ [A] := by simp [proper, hA1, hAδ]
    have h4 : (0 : ℤ) < ((descents (toPerm n A) n).length : ℤ) := by
      have := mt h0.1 hA1
      omega
    have h5 : ¬ ((descents (toPerm n A) n).length : ℤ) + 1 = n := fun h => hAδ (h1.1 (by omega))
    simp only [keepFactor, Stmt.block, Stmt.set, Stmt.post, Op.eval, Cmp.eval, eval_const, eval_var,
      Store.setVar_var_ite, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h19, h2, hn, hc, hp, h4,
      h5, h13, h20, h21, decide_true, decide_false, Bool.false_eq_true, add_zero]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩
    · rw [formEntries_concat, List.length_append, List.length_cons, length_wordEntries]
      congr 1
      omega
    · rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    · rw [formEntries_concat]
      refine holds_append (h8.congr fun q hq => ?_) fun q hq => ?_
      · simp only [Store.setVar_arr, Store.setArr_arr_ite, true_and, Int.toNat_natCast]
        rw [if_neg (by omega)]
      · simp only [Store.setVar_arr, Store.setArr_arr_ite, true_and, Int.toNat_natCast]
        rcases q with _ | q
        · simp
        · rw [if_neg (by omega), ← add_assoc, add_right_comm _ q 1, hw q (by simpa using hq),
            List.getD_cons_succ]
    repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _ |
      refine Frame.setArr ?_ (by decide) _ _)

/-- There are at most `2 * n + 1` numbers for each factor. -/
theorem length_formEntries_le (L : List (BraidGroup n)) :
    (formEntries L).length ≤ L.length * (2 * n + 1) := by
  induction L with
  | nil => simp [formEntries]
  | cons A L ih =>
    have h1 := length_descents_le (toPerm n A) n
    have h2 : formEntries (A :: L) = ((descents (toPerm n A) n).length : ℤ) ::
        wordEntries (descents (toPerm n A) n) ++ formEntries L := by simp [formEntries]
    rw [h2, List.length_append, List.length_cons, length_wordEntries, List.length_cons,
      add_one_mul]
    omega

open scoped Classical in
/-- `writeForm` writes the exponent of `δ`, the number of factors and the factors of the
left-canonical form to the array `8`, from the tables of a list `L` of canonical factors. -/
theorem writeForm_spec (hn2 : 2 ≤ n) {s : Store} {L : List (BraidGroup n)} {e : ℤ}
    (hL : ∀ A ∈ L, A ∈ Garside.simples (bandGenerators n) (dualGarside n)) (hn : s.var 0 = n)
    (h5 : s.var 5 = L.length) (h2 : s.var 2 = e) (h1 : HoldsBraids s L)
    (hK : (L.length + 1) * (2 * n + 1) + 2 ≤ K) (hB : (L.length + 1) * (2 * n + 1) + 2 ≤ B)
    (hBe : e.natAbs + L.length < B) :
    Runs B (fun _ => K) writeForm s (L.length * (17 * n + 16) + 8) fun s' =>
      WordProgram.Holds s' 8 0 ((e + L.count (dualGarside n)) :: ((proper L).length : ℤ) ::
        formEntries (proper L)) ∧
      s'.var 20 = (2 + (formEntries (proper L)).length : ℕ) ∧
      s'.var 2 = e + L.count (dualGarside n) ∧ s'.var 21 = (proper L).length ∧
      Frame [2, 10, 11, 12, 13, 14, 15, 19, 20, 21] [8] s s' := by
  refine (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.seq (Runs.loop
    (fun q s' => s'.var 10 = q ∧ s'.var 2 = e + (L.take q).count (dualGarside n) ∧
      s'.var 20 = (2 + (formEntries (proper (L.take q))).length : ℕ) ∧
      s'.var 21 = (proper (L.take q)).length ∧
      WordProgram.Holds s' 8 2 (formEntries (proper (L.take q))) ∧
      Frame [2, 10, 11, 12, 13, 14, 15, 19, 20, 21] [8] s s') L.length (17 * n + 14) ?_ ?_ ?_)
    ?_)))).weaken (T := 1 + (1 + (1 + (L.length * (17 * n + 14 + 2) + 1 + (2 + (2 + 0))))))
    (by ring_nf; omega) fun _ h => h
  · simp only [Stmt.set, Stmt.ok, Op.defined, Op.eval, eval_const]
    exact ⟨trivial, by omega⟩
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  · rintro q hq s' ⟨h10, h2', h20, h21, h8, hfr⟩
    have n' := (hfr.1 0 (by decide)).trans hn
    have l' := (hfr.1 5 (by decide)).trans h5
    have hT : (proper (L.take q)).length ≤ q :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    have hlen := length_formEntries_le (proper (L.take q))
    have hmul := Nat.mul_le_mul_right (2 * n + 1) (hT.trans hq.le)
    have hqn : q * n + n ≤ (L.length + 1) * (2 * n + 1) := by
      have := Nat.mul_le_mul (Nat.succ_le_succ hq.le) (show n ≤ 2 * n + 1 by omega)
      rwa [Nat.succ_mul] at this
    have hsucc : (L.length + 1) * (2 * n + 1) = L.length * (2 * n + 1) + (2 * n + 1) :=
      Nat.succ_mul _ _
    have htake : L.take (q + 1) = L.take q ++ [L[q]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some]
    have hA := hL _ (List.getElem_mem hq)
    refine ⟨by simp [Cmp.eval, Atom.eval, h10, l', hq], ?_⟩
    refine (Runs.seq (Q := fun s₁ => s₁ = s'.setVar 11 ((q * n : ℕ) : ℤ))
      (Runs.of_ok _ ?_ ?_) ?_).weaken (T := 1 + (17 * n + 4 + (8 + (1 + 0)))) (by omega)
        fun _ h => h
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_var, h10, n']
      exact ⟨trivial, by norm_cast; omega⟩
    · simp only [Stmt.post, Op.eval, eval_var, h10, n', Nat.cast_mul]
    rintro s₁ rfl
    have f₁ : Frame [11] [] s' (s'.setVar 11 ((q * n : ℕ) : ℤ)) :=
      (Frame.refl _ _ s').setVar (by decide) _
    refine Runs.seq (emitFactor_spec (base := q * n) (by rw [f₁.1 0 (by decide), n']) (by simp)
      (by rw [f₁.1 20 (by decide), h20]) ((h1 q hq).of_frame (hfr.setVar (by decide) _)
        (by decide)) (by omega) (by omega) (by omega) (by omega)) ?_
    rintro s₂ ⟨h19, h13, hw, hout, f₂⟩
    have f₁₂ : Frame [11, 12, 13, 14, 15, 19] [8] s' s₂ :=
      (f₁.mono (by simp) (by simp)).trans (f₂.mono (by simp) (by simp))
    refine Runs.seq (keepFactor_spec hn2 (T := L.take q) (e := e) hA
      ((f₁₂.1 0 (by decide)).trans n') ((f₁₂.1 2 (by decide)).trans h2')
      ((f₁₂.1 20 (by decide)).trans h20)
      ((f₁₂.1 21 (by decide)).trans h21) (h8.congr fun i hi => ?_) h19 h13 hw (by omega) (by omega)
      ?_) ?_
    · exact hout _ (by omega)
    · have := List.length_take_le q L
      omega
    rintro s₃ ⟨h2₃, h20₃, h21₃, h8₃, f₃⟩
    have h10₃ : s₃.var 10 = q := by rw [f₃.1 10 (by decide), f₁₂.1 10 (by decide), h10]
    refine Runs.seq (Q := fun s₄ => s₄ = s₃.setVar 10 ((q + 1 : ℕ) : ℤ)) (Runs.of_ok _ ?_ ?_) ?_
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_var, eval_const, h10₃]
      exact ⟨trivial, by omega⟩
    · simp only [Stmt.post, Op.eval, eval_var, eval_const, h10₃, Nat.cast_add, Nat.cast_one]
    rintro s₄ rfl
    rw [← htake] at h2₃ h20₃ h21₃ h8₃
    refine Runs.skip ⟨by simp, h2₃, h20₃, h21₃, h8₃, ?_⟩
    exact ((hfr.trans (f₁₂.mono (by simp) (by simp))).trans
      (f₃.mono (by simp) (by simp))).setVar (by decide) _
  · rintro s' ⟨h10, -, -, -, -, hfr⟩
    simp [Cmp.eval, Atom.eval, h10, (hfr.1 5 (by decide)).trans h5]
  · refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, h2]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, formEntries, proper]
    · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, proper]
    · simp [formEntries, proper] at hi
    · repeat (first | exact Frame.refl _ _ s | refine Frame.setVar ?_ (by decide) _)
  · rintro s' ⟨-, h2', h20, h21, h8, hfr⟩
    rw [List.take_length] at h2' h20 h21 h8
    have hT : (proper L).length ≤ L.length := List.length_filter_le _ _
    have hTc : L.count (dualGarside n) ≤ L.length := List.count_le_length
    refine Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.skip ⟨fun i hi => ?_, h20, h2', h21,
      (hfr.setArr (by decide) _ _).setArr (by decide) _ _⟩))
    · simp only [Stmt.ok, eval_const, eval_var, h2']
      exact ⟨le_rfl, by omega, by omega⟩
    · simp only [Stmt.ok, Stmt.post, eval_const, eval_var, Store.setArr_var, h21]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [Stmt.post, eval_const, eval_var, Store.setArr_var, Store.setArr_arr_ite, true_and,
        zero_add, h2', h21]
      rcases i with _ | _ | i
      · simp
      · simp
      · have := h8 i (by simpa using hi)
        rw [List.getD_cons_succ, List.getD_cons_succ, ← this, add_comm 2 i]
        simp

end FurtherTheorems.BandWordProblem
