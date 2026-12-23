import Canon.Lemmas.FurtherTheorems.BandWordProblem.Meet
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Padded
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Simples

/-!
# A canonical factor is pushed through a list of canonical factors

Specifications of `pairStep` and `push`: the tables of a padded list of canonical factors are
turned into those of a padded list for the product with one more canonical factor on the left.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram Braid Braid.BraidGroup

variable {n B K : ℕ}

/-- `pairStep` replaces the canonical factors `C`, whose inverse table is in the array `2`, and `A`,
whose table is at the place `base` of the array `1`, by `t⁻¹ * A` and `C * t`, for the greatest
common prefix `t` of `A` and of `C⁻¹ * δ`, within `95 * n + 14` instructions. -/
theorem pairStep_spec (hK : n * n ≤ K) (hB : n * n ≤ B) {s : Store} {base : ℕ} {C A : BraidGroup n}
    (hC : C ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) (hn : s.var 0 = n)
    (h11 : s.var 11 = base) (hKb : base + n ≤ K) (hBb : base + n ≤ B)
    (h2 : HoldsTable s 2 0 ((toPerm n C)⁻¹ : Equiv.Perm (Fin n)))
    (h1 : HoldsTable s 1 base (toPerm n A)) :
    Runs B (fun _ => K) pairStep s (95 * n + 14) fun s' =>
      ∃ t ∈ Garside.simples (bandGenerators n) (dualGarside n),
        (dualPrefixLE t A ∧ dualPrefixLE t (C⁻¹ * dualGarside n) ∧
          ∀ r ∈ Garside.simples (bandGenerators n) (dualGarside n),
            dualPrefixLE r A → dualPrefixLE r (C⁻¹ * dualGarside n) → dualPrefixLE r t) ∧
        HoldsTable s' 1 base (toPerm n (C * t)) ∧
        HoldsTable s' 2 0 ((toPerm n (t⁻¹ * A))⁻¹ : Equiv.Perm (Fin n)) ∧
        (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
        Frame [12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7] s s' := by
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hC' := Braid.DualSimples.complement_mem_simples hC
  obtain ⟨t, ht, hcyc, htC, htA, hmax⟩ := exists_meet hC' hA
  obtain ⟨a, ha, ha'⟩ := (isDescending_toPerm hC').exists_label
  obtain ⟨b, hb, hb'⟩ := (isDescending_toPerm hA).exists_label
  have hcomp : toPerm n (C⁻¹ * dualGarside n) = (toPerm n C)⁻¹ * toPerm n (dualGarside n) := by
    rw [map_mul, map_inv]
  refine (Runs.seq (complementTable_spec (hnn.trans hK) (hnn.trans hB) hn h2
    toPerm_dualGarside_apply)
    fun s₁ ⟨h6, f₁⟩ => ?_).weaken (T := 11 * n + 2 + (12 * n + 2 + (12 * n + 2 + (32 * n + 2 +
      (10 * n + 2 + (10 * n + 2 + (8 * n + 2 + 0))))))) (by omega) fun _ h => h
  have n₁ : s₁.var 0 = n := (f₁.1 0 (by decide)).trans hn
  have h6' : HoldsTable s₁ 6 0 (toPerm n (C⁻¹ * dualGarside n)) := by
    rw [hcomp]
    exact h6
  refine Runs.seq (labelCycles_spec (base := 0) (hnn.trans hB) n₁ (by decide) (fun _ _ => rfl) h6'
    ha (by omega) (by omega)) fun s₂ ⟨h3, f₂⟩ => ?_
  have n₂ : s₂.var 0 = n := (f₂.1 0 (by decide)).trans n₁
  have f₁₂ : Frame [12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7] s s₂ :=
    (f₁.mono (by simp) (by simp)).trans (f₂.mono (by simp) (by simp))
  have e₂ : s₂.var 11 = base := (f₁₂.1 11 (by decide)).trans h11
  refine Runs.seq (labelCycles_spec (hnn.trans hB) n₂ (by decide)
    (fun s' h => h.trans e₂) (h1.of_frame f₁₂ (by decide)) hb hKb hBb) fun s₃ ⟨h4, f₃⟩ => ?_
  have n₃ : s₃.var 0 = n := (f₃.1 0 (by decide)).trans n₂
  refine Runs.seq (meetTable_spec hK hB (isDescending_toPerm ht) n₃ (h3.of_frame f₃ (by decide)) h4
    fun x y => by rw [hcyc, ha', hb']) fun s₄ ⟨h5, f₄⟩ => ?_
  have n₄ : s₄.var 0 = n := (f₄.1 0 (by decide)).trans n₃
  have f₂₄ : Frame [12, 13, 14, 15, 16, 17, 18] [4, 5, 7] s₂ s₄ :=
    (f₃.mono (by simp) (by simp)).trans (f₄.mono (by simp) (by simp))
  have f₁₄ : Frame [12, 13, 14, 15, 16, 17, 18] [3, 4, 5, 6, 7] s s₄ :=
    ((f₁.mono (by simp) (by simp)).trans (f₂.mono (by simp) (by simp))).trans
      (f₂₄.mono (by simp) (by simp))
  have e₄ : s₄.var 11 = base := (f₁₄.1 11 (by decide)).trans h11
  refine Runs.seq (scatter_spec (base := 0) (hnn.trans hB) n₄ (by decide) (by decide)
    (fun _ _ => rfl) (h2.of_frame f₁₄ (by decide)) h5 (by omega) (by omega)) fun s₅ ⟨h6'', f₅⟩ => ?_
  have n₅ : s₅.var 0 = n := (f₅.1 0 (by decide)).trans n₄
  have f₁₅ : Frame [12, 13, 14, 15, 16, 17, 18] [3, 4, 5, 6, 7] s s₅ :=
    f₁₄.trans (f₅.mono (by simp) (by simp))
  have e₅ : s₅.var 11 = base := (f₁₅.1 11 (by decide)).trans h11
  refine Runs.seq (scatter_spec (hnn.trans hB) n₅ (by decide) (by decide)
    (fun s' h => h.trans e₅) (h1.of_frame f₁₅ (by decide)) (h5.of_frame f₅ (by decide)) hKb hBb)
      fun s₆ ⟨h2', f₆⟩ => ?_
  have n₆ : s₆.var 0 = n := (f₆.1 0 (by decide)).trans n₅
  have f₁₆ : Frame [12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7] s s₆ :=
    (f₁₅.mono (by simp) (by simp)).trans (f₆.mono (by simp) (by simp))
  refine Runs.seq (storeFactor_spec (hnn.trans hB) n₆ ((f₁₆.1 11 (by decide)).trans h11)
    (h6''.of_frame f₆ (by decide)) hKb hBb) fun s₇ ⟨h1', hout, f₇⟩ => Runs.skip ?_
  refine ⟨t, ht, ⟨htA, htC, fun r hr h h' => hmax r hr h' h⟩, ?_, ?_, fun i hi => ?_,
    (f₁₆.mono (by simp) (by simp)).trans (f₇.mono (by simp) (by simp))⟩
  · have e : ((toPerm n t)⁻¹ * (toPerm n C)⁻¹)⁻¹ = toPerm n (C * t) := by
      rw [map_mul]
      group
    rwa [e] at h1'
  · have e : ((toPerm n t)⁻¹ * toPerm n A)⁻¹ = (toPerm n (t⁻¹ * A))⁻¹ := by
      rw [map_mul, map_inv]
    rw [e] at h2'
    exact h2'.of_frame f₇ (by decide)
  · rw [hout i hi, f₁₆.2 1 (by decide)]

/-- The array `1` of the state `s` holds the tables of the permutations of the braids in the list
`L`, one after the other. -/
def HoldsBraids (s : Store) (L : List (BraidGroup n)) : Prop :=
  ∀ q (hq : q < L.length), HoldsTable s 1 (q * n) (toPerm n L[q])

/-- One table in the array `1` is replaced. -/
theorem HoldsBraids.replace {s s' : Store} {M N : List (BraidGroup n)} {A H : BraidGroup n}
    (h : HoldsBraids s (M ++ A :: N)) (hH : HoldsTable s' 1 (M.length * n) (toPerm n H))
    (hout : ∀ i, (i < M.length * n ∨ M.length * n + n ≤ i) → s'.arr 1 i = s.arr 1 i) :
    HoldsBraids s' (M ++ [H] ++ N) := by
  intro q hq
  rcases lt_trichotomy q M.length with hlt | rfl | hgt
  · have e : (M ++ [H] ++ N)[q] = (M ++ A :: N)[q]'(by simp at hq ⊢; omega) := by
      simp [hlt]
    rw [e]
    intro i
    rw [hout _ (Or.inl ?_), h q _ i]
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · simpa using hH
  · have e : (M ++ [H] ++ N)[q] = (M ++ A :: N)[q]'(by simp at hq ⊢; omega) := by
      simp only [List.append_assoc, List.singleton_append]
      rw [List.getElem_append_right hgt.le, List.getElem_append_right hgt.le]
      obtain ⟨m, hm⟩ : ∃ m, q - M.length = m + 1 := ⟨q - M.length - 1, by omega⟩
      simp [hm]
    rw [e]
    intro i
    rw [hout _ (Or.inr ?_), h q _ i]
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    omega

/-- One table is added at the end of the tables in the array `1`. -/
theorem HoldsBraids.append {s s' : Store} {M : List (BraidGroup n)} {D : BraidGroup n}
    (h : HoldsBraids s M) (hD : HoldsTable s' 1 (M.length * n) (toPerm n D))
    (hout : ∀ i < M.length * n, s'.arr 1 i = s.arr 1 i) : HoldsBraids s' (M ++ [D]) := by
  intro q hq
  rcases Nat.lt_or_ge q M.length with hlt | hge
  · intro i
    rw [List.getElem_append_left hlt, hout _ ?_, h q hlt i]
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · obtain rfl : q = M.length := by
      rw [List.length_append, List.length_singleton] at hq
      omega
    simpa using hD

/-- `push` turns the tables of a padded list `L` of canonical factors into those of a padded list
for `C * L.prod` with one more entry, for the canonical factor `C` with its inverse table in the
array `2`, within `L.length * (95 * n + 18) + 8 * n + 6` instructions. -/
theorem push_spec (hn2 : 2 ≤ n) (hK : n * n ≤ K) (hB : n * n ≤ B) {s : Store} {C : BraidGroup n}
    {L : List (BraidGroup n)} (hC : C ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hL : IsPadded (bandSubmonoid n) (dualGarside n) L) (hn : s.var 0 = n)
    (h5 : s.var 5 = L.length) (hKL : (L.length + 1) * n ≤ K) (hBL : (L.length + 1) * n ≤ B)
    (h2 : HoldsTable s 2 0 ((toPerm n C)⁻¹ : Equiv.Perm (Fin n))) (h1 : HoldsBraids s L) :
    Runs B (fun _ => K) push s (L.length * (95 * n + 18) + 8 * n + 6) fun s' =>
      ∃ L', IsPadded (bandSubmonoid n) (dualGarside n) L' ∧ L'.prod = C * L.prod ∧
        L'.length = L.length + 1 ∧ HoldsBraids s' L' ∧ s'.var 5 = L'.length ∧
        Frame [5, 10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7] s s' := by
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hG := (dualSummitHyp n hn2).isGarside
  have hLB : L.length ≤ B := by nlinarith
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 10 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (L.length * (95 * n + 16 + 2) + 1 + (1 + (8 * n + 2 + (1 + 0))))) (by ring_nf; omega)
    fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine Runs.seq (Runs.loop (fun q s' => ∃ (M : List (BraidGroup n)) (D : BraidGroup n),
    M.length = q ∧ D ∈ Garside.simples (bandGenerators n) (dualGarside n) ∧
      HoldsBraids s' (M ++ L.drop q) ∧
      HoldsTable s' 2 0 ((toPerm n D)⁻¹ : Equiv.Perm (Fin n)) ∧ s'.var 10 = q ∧
      (∀ N, IsPadded (bandSubmonoid n) (dualGarside n) N → N.prod = D * (L.drop q).prod →
        IsPadded (bandSubmonoid n) (dualGarside n) (M ++ N) ∧ (M ++ N).prod = C * L.prod) ∧
      Frame [10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7] s s') L.length (95 * n + 16)
    ?_ ?_ ?_) ?_
  · rintro q hq s' ⟨M, D, rfl, hD, h1', h2', h10, hind, hfr⟩
    have n' : s'.var 0 = n := (hfr.1 0 (by decide)).trans hn
    have l' : s'.var 5 = L.length := (hfr.1 5 (by decide)).trans h5
    refine ⟨by simp [Cmp.eval, Atom.eval, h10, l', hq], ?_⟩
    have hdrop : L.drop M.length = L[M.length] :: L.drop (M.length + 1) :=
      List.drop_eq_getElem_cons hq
    have hA : L[M.length] ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
      hL.isSimple _ (List.getElem_mem hq)
    have hLq := hL.drop M.length
    rw [hdrop] at h1' hind hLq
    have h1A : HoldsTable s' 1 (M.length * n) (toPerm n L[M.length]) := by
      simpa using h1' M.length (by simpa using hq)
    have hqn : M.length * n + n ≤ (L.length + 1) * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_succ hq.le)
      rwa [Nat.succ_mul] at this
    refine (Runs.seq (Q := fun s₁ => s₁ = s'.setVar 11 ((M.length * n : ℕ) : ℤ))
      (Runs.of_ok _ ?_ ?_) ?_).weaken (T := 1 + (95 * n + 14 + (1 + 0))) (by omega) fun _ h => h
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_var, h10, n']
      exact ⟨trivial, by norm_cast; omega⟩
    · simp only [Stmt.post, Op.eval, eval_var, h10, n', Nat.cast_mul]
    rintro s₁ rfl
    have f₁ : Frame [11] [] s' (s'.setVar 11 ((M.length * n : ℕ) : ℤ)) :=
      (Frame.refl _ _ s').setVar (by decide) _
    refine Runs.seq (pairStep_spec hK hB hD hA (by rw [f₁.1 0 (by decide), n']) (by simp)
      (hqn.trans hKL) (hqn.trans hBL) h2' h1A) ?_
    rintro s₂ ⟨t, ht, ⟨htA, htC, hmax⟩, hH, h2'', hout, f₂⟩
    have h10₂ : s₂.var 10 = M.length := by rw [f₂.1 10 (by decide), f₁.1 10 (by decide), h10]
    refine Runs.seq (Q := fun s₃ => s₃ = s₂.setVar 10 ((M.length + 1 : ℕ) : ℤ))
      (Runs.of_ok _ ?_ ?_) ?_
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_var, eval_const, h10₂]
      exact ⟨trivial, by omega⟩
    · simp only [Stmt.post, Op.eval, eval_var, eval_const, h10₂, Nat.cast_add, Nat.cast_one]
    rintro s₃ rfl
    refine Runs.skip ⟨M ++ [D * t], t⁻¹ * L[M.length], by simp,
      Braid.DualSimples.inv_mul_mem_simples hA (Braid.DualSimples.one_le_iff.2 ht.1) htA
        (dualPrefixLE_refl _), h1'.replace hH hout, h2'', by simp, fun N hN hp => ?_, ?_⟩
    · obtain ⟨h3, h4⟩ := IsPadded.push hG hD.1 hLq
        (isHead_mul_of_isMeet hG hD ht.1 htA htC hmax) (by group) hN hp
      rw [List.append_assoc, List.singleton_append]
      exact hind _ h3 h4
    · exact ((hfr.trans (f₁.mono (by simp) (by simp))).trans
        (f₂.mono (by simp) (by simp))).setVar (by decide) _
  · rintro s' ⟨M, D, hM, hD, h1', h2', h10, hind, hfr⟩
    have l' : s'.var 5 = L.length := (hfr.1 5 (by decide)).trans h5
    simp [Cmp.eval, Atom.eval, h10, l']
  · refine ⟨[], C, rfl, hC, ?_, h2, rfl, ?_, ?_⟩
    · exact h1
    · exact fun N hN hp => ⟨hN, hp⟩
    · exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨M, D, hM, hD, h1', h2', -, hind, hfr⟩
    have n' : s'.var 0 = n := (hfr.1 0 (by decide)).trans hn
    have l' : s'.var 5 = L.length := (hfr.1 5 (by decide)).trans h5
    rw [List.drop_length, List.append_nil] at h1'
    rw [List.drop_length] at hind
    have hqn : L.length * n + n ≤ (L.length + 1) * n := by rw [Nat.succ_mul]
    refine Runs.seq (Q := fun s₁ => s₁ = s'.setVar 11 ((L.length * n : ℕ) : ℤ))
      (Runs.of_ok _ ?_ ?_) ?_
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_var, l', n']
      exact ⟨trivial, by norm_cast; omega⟩
    · simp only [Stmt.post, Op.eval, eval_var, l', n', Nat.cast_mul]
    rintro s₁ rfl
    have f₁ : Frame [11] [] s' (s'.setVar 11 ((L.length * n : ℕ) : ℤ)) :=
      (Frame.refl _ _ s').setVar (by decide) _
    refine Runs.seq (appendFactor_spec (hnn.trans hB) (by rw [f₁.1 0 (by decide), n']) (by simp)
      h2' (hqn.trans hKL) (hqn.trans hBL)) ?_
    rintro s₂ ⟨h1'', hout, f₂⟩
    have l₂ : s₂.var 5 = L.length := by rw [f₂.1 5 (by decide), f₁.1 5 (by decide), l']
    refine Runs.seq (Q := fun s₃ => s₃ = s₂.setVar 5 ((L.length + 1 : ℕ) : ℤ))
      (Runs.of_ok _ ?_ ?_) ?_
    · simp only [Stmt.ok, Op.defined, Op.eval, eval_var, eval_const, l₂]
      exact ⟨trivial, by norm_cast; nlinarith⟩
    · simp only [Stmt.post, Op.eval, eval_var, eval_const, l₂, Nat.cast_add, Nat.cast_one]
    rintro s₃ rfl
    obtain ⟨h3, h4⟩ := hind [D] (isPadded_singleton hD) (by simp)
    refine Runs.skip ⟨M ++ [D], h3, h4, by simp [hM], ?_, by simp [hM], ?_⟩
    · refine HoldsBraids.append h1' ?_ fun i hi => hout i (Or.inl (by rwa [← hM]))
      rw [hM]
      rwa [inv_inv] at h1''
    · exact (((hfr.mono (by simp) (by simp)).trans (f₁.mono (by simp) (by simp))).trans
        (f₂.mono (by simp) (by simp))).setVar (by decide) _

end FurtherTheorems.BandWordProblem
