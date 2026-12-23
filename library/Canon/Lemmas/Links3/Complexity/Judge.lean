import Canon.Complexity.Decision
import Canon.Lemmas.Complexity.OracleClean
import Canon.Lemmas.Complexity.PolyFun.Basic

/-!
# A machine that judges how another one has halted

A stack machine may halt in any state and with letters on any of its stacks.  The machine
`Published3.Judge.machine tm good bad` carries out the program of `tm` and, where `tm` halts, looks
whether the output is the single letter `good`, with all other stacks empty and the internal state
back at the start.  It then halts itself in this way, with the output `good` if this was so and with
the output `bad` if not.

## Main results

* `Published3.Judge.outputsWithin_aux`: the answer of the machine, and its time.
* `Published3.Judge.polyFunOn_accepts`: on words on which a machine halts in polynomial time, the
  question whether it accepts is answered in polynomial time.
-/

open Turing StateTransition Complexity

namespace Published3.Judge

/-- Popping every stack once and branching on whether a letter was found, or the flag was set. -/
theorem stepAux_sweepPops_branch {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q₁ q₂ : TM2.Stmt Γ (Λ ⊕ CleanLabel) (σ × Bool)) {ks : List K} (hks : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (s : σ) (b : Bool) (S : ∀ k, List (Γ k)) :
    (b = false ∧ (∀ k, S k = []) →
      TM2.stepAux (sweepPops (.branch (fun s => s.2) q₁ q₂) ks) (s, b) S =
        TM2.stepAux q₂ (s, false) fun _ => []) ∧
    (¬(b = false ∧ ∀ k, S k = []) →
      TM2.stepAux (sweepPops (.branch (fun s => s.2) q₁ q₂) ks) (s, b) S =
        TM2.stepAux q₁ (s, true) fun k => (S k).tail) := by
  have hS : (fun k => if k ∈ ks then (S k).tail else S k) = fun k => (S k).tail :=
    funext fun k => if_pos (hall k)
  rw [stepAux_sweepPops _ hks, hS]
  have hflag : (b || ks.any fun k => (S k).head?.isSome) = false ↔ b = false ∧ ∀ k, S k = [] := by
    rw [Bool.or_eq_false_iff, List.any_eq_false]
    refine and_congr_right fun _ => ⟨fun h k => ?_, fun h k _ => by simp [h k]⟩
    have := h k (hall k)
    cases hk : S k with
    | nil => rfl
    | cons a l => simp [hk] at this
  constructor
  · intro h
    have h' := hflag.2 h
    simp only [TM2.stepAux, h', cond_false]
    congr 1
    funext k
    simp [h.2 k]
  · intro h
    have h' := Bool.eq_true_of_not_eq_false fun e => h (hflag.1 e)
    simp only [TM2.stepAux, h', cond_true]

/-- All stacks of a machine, each once. -/
noncomputable def allStacks (tm : FinTM2) : List tm.K :=
  letI := tm.kFin
  (Finset.univ : Finset tm.K).toList

/-- Every stack is listed. -/
theorem mem_allStacks (tm : FinTM2) (k : tm.K) : k ∈ allStacks tm := by
  simp [allStacks]

/-- No stack is listed twice. -/
theorem nodup_allStacks (tm : FinTM2) : (allStacks tm).Nodup :=
  Finset.nodup_toList _

open scoped Classical in
/-- The machine that runs `tm` and, where `tm` halts, answers with the letter `good` if `tm` is then
in the configuration `haltList` of the output `good`, with its internal state back at the start, and
with the letter `bad` otherwise. -/
noncomputable abbrev machine (tm : FinTM2) (good bad : tm.Γ tm.k₁) : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := tm.Γ
  Λ := tm.Λ ⊕ CleanLabel
  main := Sum.inl tm.main
  ΛFin := haveI := tm.ΛFin; inferInstance
  σ := tm.σ × Bool
  initialState := (tm.initialState, false)
  σFin := haveI := tm.σFin; inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m := fun l => match l with
    | Sum.inl l => cleanLift (tm.m l)
    | Sum.inr .drain =>
      .pop tm.k₁ (fun s o => (s.1, !decide (s.1 = tm.initialState ∧ o = some good)))
        (sweepPops (.branch (fun s => s.2) (.goto fun _ => Sum.inr .sweep)
          (.push tm.k₁ (fun _ => good) .halt)) (allStacks tm))
    | Sum.inr .sweep => .load (fun s => (s.1, false))
        (sweepPops (.branch (fun s => s.2) (.goto fun _ => Sum.inr .sweep)
          (.push tm.k₁ (fun _ => bad) (.load (fun _ => (tm.initialState, false)) .halt)))
          (allStacks tm))

variable (tm : FinTM2) (good bad : tm.Γ tm.k₁)

/-- A configuration of the old machine inside the judging machine; a halted one waits at `drain`. -/
def cfg (c : tm.Cfg) : (machine tm good bad).Cfg :=
  ⟨some (c.l.elim (Sum.inr .drain) Sum.inl), (c.var, false), c.stk⟩

/-- A step of the old machine is a step of the judging machine. -/
theorem step_cfg {c c' : tm.Cfg} (h : tm.step c = some c') :
    (machine tm good bad).step (cfg tm good bad c) = some (cfg tm good bad c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    exact congrArg some (stepAux_cleanLift _ _ _ _)

/-- The halting configuration with one letter `a` on the output stack. -/
theorem haltList_machine (a : tm.Γ tm.k₁) :
    haltList (machine tm good bad) [a] =
      ⟨none, (tm.initialState, false), Function.update (fun _ => []) tm.k₁ [a]⟩ := by
  have h : (haltList (machine tm good bad) [a]).stk =
      Function.update (fun k => ([] : List (tm.Γ k))) tm.k₁ [a] := by
    funext k
    by_cases hk : k = tm.k₁
    · subst hk
      rw [Function.update_self]
      exact FinTM2.haltList_stk_k₁ (machine tm good bad) [a]
    · rw [Function.update_of_ne hk]
      exact FinTM2.haltList_stk_of_ne (machine tm good bad) [a] hk
  exact congrArg (fun S => (⟨none, (tm.initialState, false), S⟩ : (machine tm good bad).Cfg)) h

/-- Sweeping: when no stack is longer than `N`, the machine halts after at most `N + 1` steps with
the answer `bad`. -/
theorem exists_stepsTo_sweep (N : ℕ) (s : tm.σ) (b : Bool) (S : ∀ k, List (tm.Γ k))
    (hN : ∀ k, (S k).length ≤ N) :
    ∃ m, m ≤ N + 1 ∧ StepsTo (machine tm good bad).step m
      ⟨some (Sum.inr .sweep), (s, b), S⟩ (haltList (machine tm good bad) [bad]) := by
  have key := stepAux_sweepPops_branch (Γ := tm.Γ) (Λ := tm.Λ) (.goto fun _ => Sum.inr .sweep)
    (.push tm.k₁ (fun _ => bad) (.load (fun _ => (tm.initialState, false)) .halt))
    (nodup_allStacks tm) (mem_allStacks tm)
  have hdone : ∀ (s : tm.σ) (b : Bool) (S : ∀ k, List (tm.Γ k)), (∀ k, S k = []) →
      StepsTo (machine tm good bad).step 1 ⟨some (Sum.inr .sweep), (s, b), S⟩
        (haltList (machine tm good bad) [bad]) := fun s b S hS =>
    StepsTo.single (congrArg some
      (((key s false S).1 ⟨rfl, hS⟩).trans (haltList_machine tm good bad bad).symm))
  induction N generalizing s b S with
  | zero => exact ⟨1, le_rfl, hdone s b S fun k =>
      List.length_eq_zero_iff.1 (Nat.le_zero.1 (hN k))⟩
  | succ N ih =>
    by_cases he : ∀ k, S k = []
    · exact ⟨1, by omega, hdone s b S he⟩
    · obtain ⟨m, hm, h⟩ := ih s true (fun k => (S k).tail) fun k => by
        rw [List.length_tail]
        exact Nat.sub_le_of_le_add (hN k)
      exact ⟨m + 1, Nat.succ_le_succ hm,
        StepsTo.head (congrArg some ((key s false S).2 fun h => he h.2)) h⟩

/-- Where the old machine has halted with the output `good`, the judging machine answers `good`. -/
theorem step_drain_good (b : Bool) :
    (machine tm good bad).step
        ⟨some (Sum.inr .drain), (tm.initialState, b), (haltList tm [good]).stk⟩ =
      some (haltList (machine tm good bad) [good]) := by
  classical
  have h₁ : (haltList tm [good]).stk tm.k₁ = [good] := FinTM2.haltList_stk_k₁ tm _
  refine congrArg some (((stepAux_sweepPops_branch (Γ := tm.Γ) (Λ := tm.Λ)
    (.goto fun _ => Sum.inr .sweep) (.push tm.k₁ (fun _ => good) .halt) (nodup_allStacks tm)
    (mem_allStacks tm) tm.initialState
    (!decide (tm.initialState = tm.initialState ∧
      ((haltList tm [good]).stk tm.k₁).head? = some good))
    (Function.update (haltList tm [good]).stk tm.k₁ ((haltList tm [good]).stk tm.k₁).tail)).1
    ⟨by simp [h₁], fun k => ?_⟩).trans (haltList_machine tm good bad good).symm)
  by_cases hk : k = tm.k₁
  · subst hk
    simp [h₁]
  · simp [hk, FinTM2.haltList_stk_of_ne]

/-- Where the old machine has halted otherwise, the judging machine turns to sweeping. -/
theorem exists_step_drain_bad {s : tm.σ} {S : ∀ k, List (tm.Γ k)} (b : Bool)
    (h : (⟨none, s, S⟩ : tm.Cfg) ≠ haltList tm [good]) :
    ∃ S' : ∀ k, List (tm.Γ k), (∀ k, (S' k).length ≤ (S k).length) ∧
      (machine tm good bad).step ⟨some (Sum.inr .drain), (s, b), S⟩ =
        some ⟨some (Sum.inr .sweep), (s, true), S'⟩ := by
  classical
  refine ⟨fun k => (Function.update S tm.k₁ (S tm.k₁).tail k).tail, fun k => ?_,
    congrArg some ((stepAux_sweepPops_branch (Γ := tm.Γ) (Λ := tm.Λ)
      (.goto fun _ => Sum.inr .sweep) (.push tm.k₁ (fun _ => good) .halt) (nodup_allStacks tm)
      (mem_allStacks tm) s (!decide (s = tm.initialState ∧ (S tm.k₁).head? = some good))
      (Function.update S tm.k₁ (S tm.k₁).tail)).2 fun ⟨hflag, hS⟩ => h ?_)⟩
  · rw [List.length_tail]
    by_cases hk : k = tm.k₁
    · subst hk
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne hk]
      omega
  rw [Bool.not_eq_false', decide_eq_true_iff] at hflag
  obtain ⟨rfl, hgood⟩ := hflag
  unfold haltList
  congr 1
  funext k
  have hk' := hS k
  by_cases hk : k = tm.k₁
  · subst hk
    rw [Function.update_self] at hk'
    cases hS₁ : S tm.k₁ with
    | nil => simp [hS₁] at hgood
    | cons a l =>
      simp only [hS₁, List.head?_cons, Option.some.injEq, List.tail_cons] at hgood hk'
      simp [hgood, hk']
  · rw [Function.update_of_ne hk] at hk'
    simp [hk, hk']

/-- The stack machine that answers `true` where the machine `M` accepts a word and `false` where it
halts on it otherwise. -/
noncomputable def aux {Γ₀ : Type} (M : TM2ComputableAux Γ₀ Bool) : TM2ComputableAux Γ₀ Bool where
  tm := machine M.tm (M.outputAlphabet.invFun true) (M.outputAlphabet.invFun false)
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

open scoped Classical in
/-- Where `M` halts on `w` within `t` steps, the judging machine tells whether `M` accepts `w`,
after at most a fixed multiple of `t` steps and one step for each letter more. -/
theorem outputsWithin_aux {Γ₀ : Type} (M : TM2ComputableAux Γ₀ Bool) {w : List Γ₀} {t : ℕ}
    (h : HaltsWithin M w t) :
    OutputsWithin (aux M) w [decide (∃ t, OutputsWithin M w [true] t)]
      (t + (w.length + TM2.opsBound M.tm * t) + 2) := by
  obtain ⟨n, hn, c, hc, hrun⟩ := h
  set good := M.outputAlphabet.invFun true
  set bad := M.outputAlphabet.invFun false
  have h₁ : StepsTo (machine M.tm good bad).step n
      (initList (machine M.tm good bad) (w.map M.inputAlphabet.invFun)) (cfg M.tm good bad c) :=
    StepsTo.map (cfg M.tm good bad) (fun a b hab => step_cfg M.tm good bad hab) hrun
  obtain ⟨l, v, S⟩ := c
  obtain rfl : l = none := hc
  by_cases hgood : (⟨none, v, S⟩ : M.tm.Cfg) = haltList M.tm [good]
  · have hacc : ∃ t, OutputsWithin M w [true] t :=
      ⟨n, FinTM2.nonempty_outputsInTime_iff.2 ⟨n, le_rfl, hgood ▸ hrun⟩⟩
    rw [decide_eq_true hacc]
    obtain ⟨-, rfl, rfl⟩ := TM2.Cfg.mk.inj hgood
    exact FinTM2.nonempty_outputsInTime_iff.2 ⟨n + 1, by omega,
      h₁.trans (StepsTo.single (step_drain_good M.tm good bad false))⟩
  · have hrej : ¬∃ t, OutputsWithin M w [true] t := fun ⟨t, ht⟩ => by
      obtain ⟨m, -, hm⟩ := FinTM2.nonempty_outputsInTime_iff.1 ht
      exact hgood (StepsTo.halt_unique hrun rfl hm (FinTM2.step_haltList _ _)).2
    rw [decide_eq_false hrej]
    obtain ⟨S', hS', h₂⟩ := exists_step_drain_bad M.tm good bad false hgood
    have hlen : ∀ k, (S' k).length ≤ w.length + TM2.opsBound M.tm * t := fun k => by
      have h₃ := (TM2.length_iterate_step M.tm n hrun k).1
      rw [TM2.length_initList_stk, List.length_map] at h₃
      have h₄ := Nat.mul_le_mul_left (TM2.opsBound M.tm) hn
      refine (hS' k).trans (h₃.trans (Nat.add_le_add ?_ h₄))
      split_ifs <;> omega
    obtain ⟨m, hm, h₅⟩ := exists_stepsTo_sweep M.tm good bad _ v true S' hlen
    exact FinTM2.nonempty_outputsInTime_iff.2 ⟨n + (1 + m), by omega,
      h₁.trans ((StepsTo.single h₂).trans h₅)⟩

open scoped Classical in
/-- If a machine halts in polynomial time on the words of a set, then one machine tells in
polynomial time, on these words, whether it accepts. -/
theorem polyFunOn_accepts {Γ₀ : Type} (M : TM2ComputableAux Γ₀ Bool) {D : Set (List Γ₀)}
    {p : Polynomial ℕ} (h : ∀ w ∈ D, HaltsWithin M w (p.eval w.length)) :
    PolyFunOn D fun w => [decide (∃ t, OutputsWithin M w [true] t)] :=
  ⟨aux M, p + (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p) + 2, fun w hw => by
    simpa using outputsWithin_aux M (h w hw)⟩

end Published3.Judge
