import Canon.Lemmas.Complexity.CircuitAcceptance.Karp
import Canon.Published3.Complexity.KarpMachine

/-!
# Two oracle machines of a Karp reduction

Both machines run the machine `M` that computes the reduction, ask the oracle the output of `M` and
return the answer. The official one asks the oracle from the output stack of `M`, the other one
copies the output of `M` and the answer. They differ in the number of steps alone.

## Main results

* `Published3.Links.KarpMachine.exists_stepsTo_iff`: with every oracle, the two machines halt on the
  same words with the same outputs.
-/

open Turing Turing.FinTM2 StateTransition
open Complexity (oracleStep oracleStep_of_answered oracleStep_of_unanswered oracleStep_of_ne)
open Complexity (TagStack TagLabel tagStacks tagMachine tagCfg)
open Complexity.CircuitAcceptance (askMachine)

namespace Published3.Links.KarpMachine

section Simulation

variable {σ τ : Type*} {f : σ → Option σ} {g : τ → Option τ} {e : σ → τ}

/-- When the steps of `f` are steps of `g`, a halting run of `g` contains one of `f`. -/
theorem exists_halt (he : ∀ a a', f a = some a' → g (e a) = some (e a')) {n : ℕ} {a : σ} {b : τ}
    (h : StepsTo g n (e a) b) (hb : g b = none) : ∃ t a', StepsTo f t a a' ∧ f a' = none := by
  induction n generalizing a with
  | zero =>
    refine ⟨0, a, .refl f a, ?_⟩
    cases ha : f a with
    | none => rfl
    | some a' =>
      rw [← stepsTo_zero.1 h, he a a' ha] at hb
      cases hb
  | succ n ih =>
    cases ha : f a with
    | none => exact ⟨0, a, .refl f a, ha⟩
    | some a' =>
      obtain ⟨c, hc, h⟩ := stepsTo_succ.1 h
      obtain rfl : e a' = c := Option.some.inj ((he a a' ha).symm.trans hc)
      obtain ⟨t, a'', ht, h'⟩ := ih h
      exact ⟨t + 1, a'', .head ha ht, h'⟩

/-- When the steps of `f` are steps of `g`, and `g` halts at `F a` after `f` has halted at `a`, the
halting runs of `g` are those of `f`, continued. -/
theorem exists_stepsTo_iff_of_simulation (he : ∀ a a', f a = some a' → g (e a) = some (e a'))
    {F : σ → τ} (hF : ∀ a, f a = none → ∃ m, StepsTo g m (e a) (F a)) (hg : ∀ a, g (F a) = none)
    {a : σ} {b : τ} (hb : g b = none) :
    (∃ n, StepsTo g n (e a) b) ↔ ∃ t a', StepsTo f t a a' ∧ f a' = none ∧ F a' = b := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨t, a', ht, ha'⟩ := exists_halt he h hb
    obtain ⟨m, hm⟩ := hF a' ha'
    exact ⟨t, a', ht, ha', (((ht.map e he).trans hm).halt_unique (hg a') h hb).2⟩
  · rintro ⟨t, a', ht, ha', rfl⟩
    obtain ⟨m, hm⟩ := hF a' ha'
    exact ⟨_, (ht.map e he).trans hm⟩

end Simulation

/-! ### The official machine -/

section Official

variable {tm : FinTM2} {Δ : Type}

/-- The statement of the official machine does on the old stacks what the old statement does, and
jumps to the query state where the old one halts. -/
theorem stepAux_thenAsk (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (T : Unit → List Δ) :
    TM2.stepAux (Published3.Complexity.thenAsk Δ q) v (TM2.liftStk S T) =
      ⟨some ((TM2.stepAux q v S).l.elim (.inr false) .inl), (TM2.stepAux q v S).var,
        TM2.liftStk (TM2.stepAux q v S).stk T⟩ := by
  induction q generalizing v S with
  | push k f q ih => simp [Published3.Complexity.thenAsk, TM2.stepAux, ih]
  | peek k f q ih => simp [Published3.Complexity.thenAsk, TM2.stepAux, ih]
  | pop k f q ih => simp [Published3.Complexity.thenAsk, TM2.stepAux, ih]
  | load a q ih => simp [Published3.Complexity.thenAsk, TM2.stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases h : p v <;> simp [Published3.Complexity.thenAsk, TM2.stepAux, h, ih₁, ih₂]
  | goto l => rfl
  | halt => rfl

/-- A configuration of the reduction as one of the official machine. -/
def asKarp (Δ : Type) (c : tm.Cfg) : (Published3.Complexity.karpMachine tm Δ).Cfg :=
  ⟨some (c.l.elim (.inr false) .inl), c.var, TM2.liftStk c.stk fun _ => []⟩

/-- The official machine carries out the steps of the reduction. -/
theorem karpStep_asKarp (O : List (tm.Γ tm.k₁) → Option (List Δ)) (c c' : tm.Cfg)
    (h : tm.step c = some c') :
    Published3.Complexity.karpStep tm Δ O (asKarp Δ c) = some (asKarp Δ c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl := Option.some.inj h
    refine (if_neg (show ¬ (Sum.inl l : tm.Λ ⊕ Bool) = .inr false from Sum.inl_ne_inr)).trans
      (congrArg some ?_)
    exact stepAux_thenAsk (tm.m l) v S fun _ => []

/-- The official machine starts where the reduction starts. -/
theorem asKarp_initList (w : List (tm.Γ tm.k₀)) :
    asKarp Δ (initList tm w) = initList (Published3.Complexity.karpMachine tm Δ) w := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  rcases k with k | k
  · by_cases h : k = tm.k₀
    · subst h
      exact (initList_stk_k₀ tm w).trans
        (initList_stk_k₀ (Published3.Complexity.karpMachine tm Δ) w).symm
    · exact (initList_stk_of_ne tm w h).trans (initList_stk_of_ne
        (Published3.Complexity.karpMachine tm Δ) w (k := .inl k) fun h' => h (Sum.inl.inj h')).symm
  · exact (initList_stk_of_ne (Published3.Complexity.karpMachine tm Δ) w (k := .inr k)
      Sum.inr_ne_inl).symm

/-- The configuration in which the official machine halts after the reduction has halted at `c`: the
query is erased and replaced by the answer, if there is one. -/
def officialEnd (O : List (tm.Γ tm.k₁) → Option (List Δ)) (c : tm.Cfg) :
    (Published3.Complexity.karpMachine tm Δ).Cfg :=
  ⟨none, c.var, TM2.liftStk (Function.update c.stk tm.k₁
    ((O (c.stk tm.k₁)).elim (c.stk tm.k₁) fun _ => [])) fun _ => (O (c.stk tm.k₁)).getD []⟩

/-- The official machine halts after the reduction has halted. -/
theorem exists_stepsTo_officialEnd (O : List (tm.Γ tm.k₁) → Option (List Δ)) (c : tm.Cfg)
    (h : tm.step c = none) :
    ∃ m, StepsTo (Published3.Complexity.karpStep tm Δ O) m (asKarp Δ c) (officialEnd O c) := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases hO : O (S tm.k₁) with
    | none =>
      refine ⟨1, .single ((oracleStep_of_unanswered (Published3.Complexity.karpMachine tm Δ)
        (.inl tm.k₁) (.inr ()) (.inr false) (.inr true) O v _ hO).trans (congrArg some ?_))⟩
      simp only [officialEnd, hO, Option.elim_none, Option.getD_none, Function.update_eq_self]
      rfl
    | some u =>
      refine ⟨2, .head (oracleStep_of_answered (Published3.Complexity.karpMachine tm Δ)
        (.inl tm.k₁) (.inr ()) (.inr false) (.inr true) O v _ (u := u) hO) (.single
        ((oracleStep_of_ne (Published3.Complexity.karpMachine tm Δ) (.inl tm.k₁) (.inr ())
          (.inr false) (.inr true) O (fun h' => Bool.noConfusion (Sum.inr.inj h')) _ _).trans
          (congrArg some ?_)))⟩
      simp only [officialEnd, hO, Option.elim_some, Option.getD_some]
      refine congrArg (TM2.Cfg.mk none v) (funext fun k => ?_)
      rcases k with k | k
      · refine (Function.update_of_ne Sum.inl_ne_inr _ _).trans ?_
        by_cases hk : k = tm.k₁
        · subst hk
          exact (Function.update_self _ _ _).trans (Function.update_self tm.k₁ [] S).symm
        · exact (Function.update_of_ne (fun h' => hk (Sum.inl.inj h')) _ _).trans
            (Function.update_of_ne hk _ _).symm
      · exact Function.update_self _ _ _
  · cases h

/-- An updated family of words is empty if and only if the new word and the other words are. -/
theorem update_eq_nil_iff (S : ∀ k, List (tm.Γ k)) (k : tm.K) (l : List (tm.Γ k)) :
    Function.update S k l = (fun _ => []) ↔ l = [] ∧ Function.update S k [] = fun _ => [] := by
  constructor
  · intro h
    obtain rfl : l = [] := (Function.update_self k l S).symm.trans (congrFun h k)
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact h

/-- The official machine has a given output if and only if the reduction has left nothing but its
output, the query is erased and the answer is that output. -/
theorem officialEnd_eq_haltList_iff (O : List (tm.Γ tm.k₁) → Option (List Δ)) (c : tm.Cfg)
    (u : List Δ) : officialEnd O c = haltList (Published3.Complexity.karpMachine tm Δ) u ↔
      c.var = tm.initialState ∧ Function.update c.stk tm.k₁ [] = (fun _ => []) ∧
        ((O (c.stk tm.k₁)).elim (c.stk tm.k₁) fun _ => []) = [] ∧
          (O (c.stk tm.k₁)).getD [] = u := by
  have h1 : haltList (Published3.Complexity.karpMachine tm Δ) u =
      ⟨none, tm.initialState, TM2.liftStk (fun _ => []) fun _ => u⟩ := by
    refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
    rcases k with k | k
    · exact haltList_stk_of_ne (Published3.Complexity.karpMachine tm Δ) u (k := .inl k)
        Sum.inl_ne_inr
    · exact haltList_stk_k₁ (Published3.Complexity.karpMachine tm Δ) u
  rw [h1, and_left_comm (b := _ = []), ← and_assoc (a := _ = []), ← update_eq_nil_iff]
  constructor
  · intro h
    have h2 := congrArg TM2.Cfg.stk h
    exact ⟨congrArg TM2.Cfg.var h, funext fun k => congrFun h2 (.inl k), congrFun h2 (.inr ())⟩
  · rintro ⟨h2, h3, h4⟩
    rw [officialEnd, h2, h3, h4]

end Official

/-! ### The machine that copies the output -/

section Copying

variable (M : TM2ComputableAux Bool Bool) (O : List Bool → Option (List Bool))

/-- The run of the machine that asks the oracle its input word, for every oracle: where the oracle
does not answer, the query is left and the output is empty. -/
theorem exists_stepsTo_askMachine (w : List Bool) :
    ∃ n, StepsTo
      (oracleStep askMachine TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O) n
      (initList askMachine w) ⟨none, (none, none),
        tagStacks (Γ := Bool) (Δ := Bool) (Γ' := Bool) [] ((O w).getD [])
          ((O w).elim w fun _ => []) [] [] []⟩ := by
  cases hO : O w with
  | some u =>
    have h := Complexity.tagMachine_stepsTo id [] false false O w (u := u) (by simpa using hO)
    rw [Complexity.tagMachine_haltList] at h
    exact ⟨_, h⟩
  | none =>
    have h₁ := Complexity.tagMachine_stepsTo_unload id [] false false O (none, none) w [] [] [] []
      []
    have h₂ := Complexity.tagMachine_stepsTo_reload id [] false false O (none, none) [] [] [] []
      ((w.map id).reverse ++ []) []
    rw [List.append_nil, List.reverse_reverse, List.map_id, List.append_nil, List.nil_append] at h₂
    have h₃ : Complexity.tagStep id [] false false O
        (tagCfg id [] false false (some .ask) (none, none) [] [] w [] [] []) =
          some (tagCfg id [] false false (some .fetch) (none, none) [] [] w [] [] []) :=
      oracleStep_of_unanswered askMachine TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch
        O _ _ hO
    have h₄ := Complexity.tagStep_fetch_nil id [] false false O (none, none) [] [] w [] []
    have h₅ := Complexity.tagStep_write_nil id [] false false O (none, none) [] [] w [] []
    rw [List.append_nil, List.map_id] at h₁
    have h := (h₁.trans h₂).trans (.head h₃ (.head h₄ (.single h₅)))
    rw [← Complexity.tagMachine_initList] at h
    exact ⟨_, h⟩

/-- The step function of the copying machine with the oracle `O`. -/
noncomputable abbrev copyingStep :
    (Complexity.CircuitAcceptance.karpMachine M).Cfg →
      Option (Complexity.CircuitAcceptance.karpMachine M).Cfg :=
  oracleStep (Complexity.CircuitAcceptance.karpMachine M) (.inl TagStack.query)
    (.inl TagStack.answer) (.inl TagLabel.ask) (.inl TagLabel.fetch) O

/-- The configuration in which the copying machine halts after the reduction has halted at `c`. -/
noncomputable def copyingEnd (c : M.tm.Cfg) : (Complexity.CircuitAcceptance.karpMachine M).Cfg :=
  let w := (c.stk M.tm.k₁).map M.outputAlphabet
  ⟨none, (((none, none) : Option Bool × Option Bool), c.var, none), seqStk M.tm askMachine
    (tagStacks (Γ := Bool) (Δ := Bool) (Γ' := Bool) [] ((O w).getD []) ((O w).elim w fun _ => [])
      [] [] []) (Function.update c.stk M.tm.k₁ []) []⟩

/-- When the first of two machines has halted, its output is given to the second one. -/
theorem exists_stepsTo_initList (tm₁ tm₂ : FinTM2) (tr : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀)
    (kq ka : tm₂.K) (qs as : tm₂.Λ) (O : List (tm₂.Γ kq) → Option (List (tm₂.Γ ka))) (v : tm₁.σ)
    (S : ∀ k, List (tm₁.Γ k)) :
    ∃ m, StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) m (seqCfg₁ tm₁ tm₂ tr ⟨none, v, S⟩)
      ((initList tm₂ ((S tm₁.k₁).map tr)).lift (v, none)
        (TM2.liftStk (Function.update S tm₁.k₁ []) fun _ => [])) := by
  have r₂ := seqOracle_unload_stepsTo tm₁ tm₂ tr kq ka qs as O tm₂.initialState v none
    (fun _ => []) S []
  have r₃ := seqOracle_reload_stepsTo tm₁ tm₂ tr kq ka qs as O tm₂.initialState v none
    (fun _ => []) (Function.update S tm₁.k₁ []) ((S tm₁.k₁).map tr).reverse
  rw [List.append_nil] at r₂
  rw [List.reverse_reverse, List.append_nil, ← initList_stk_eq_update] at r₃
  exact ⟨_, r₂.trans r₃⟩

/-- The copying machine halts after the reduction has halted. -/
theorem exists_stepsTo_copyingEnd (c : M.tm.Cfg) (h : M.tm.step c = none) :
    ∃ m, StepsTo (copyingStep M O) m (seqCfg₁ M.tm askMachine (fun γ => M.outputAlphabet γ) c)
      (copyingEnd M O c) := by
  obtain ⟨_ | l, v, S⟩ := c
  · obtain ⟨m, r⟩ := exists_stepsTo_initList M.tm askMachine (fun γ => M.outputAlphabet γ)
      TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O v S
    obtain ⟨n, r'⟩ := exists_stepsTo_askMachine O ((S M.tm.k₁).map M.outputAlphabet)
    exact ⟨_, r.trans (seqOracle_lift_stepsTo M.tm askMachine (fun γ => M.outputAlphabet γ)
      TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O (v, none)
      (TM2.liftStk (Function.update S M.tm.k₁ []) fun _ => []) r')⟩
  · cases h

/-- The copying machine has a given output if and only if the reduction has left nothing but its
output, the query is erased and the answer is that output. -/
theorem copyingEnd_eq_haltList_iff (c : M.tm.Cfg) (u : List Bool) :
    copyingEnd M O c = haltList (Complexity.CircuitAcceptance.karpMachine M) u ↔
      c.var = M.tm.initialState ∧ Function.update c.stk M.tm.k₁ [] = (fun _ => []) ∧
        ((O ((c.stk M.tm.k₁).map M.outputAlphabet)).elim ((c.stk M.tm.k₁).map M.outputAlphabet)
          fun _ => []) = [] ∧ (O ((c.stk M.tm.k₁).map M.outputAlphabet)).getD [] = u := by
  have h1 : haltList (Complexity.CircuitAcceptance.karpMachine M) u =
      ⟨none, (((none, none) : Option Bool × Option Bool), M.tm.initialState, none),
        seqStk M.tm askMachine (tagStacks (Γ := Bool) (Δ := Bool) (Γ' := Bool) [] u [] [] [] [])
          (fun _ => []) []⟩ :=
    (seqMachine_haltList M.tm askMachine (fun γ => M.outputAlphabet γ) u).trans
      (congrArg (fun c : askMachine.Cfg =>
        (⟨none, (askMachine.initialState, M.tm.initialState, none),
          seqStk M.tm askMachine c.stk (fun _ => []) []⟩ :
            (seqMachine M.tm askMachine fun γ => M.outputAlphabet γ).Cfg))
        (Complexity.tagMachine_haltList id [] false false u))
  rw [h1]
  constructor
  · intro h
    have h2 := congrArg TM2.Cfg.stk h
    exact ⟨congrArg (fun q => q.var.2.1) h, funext fun k => congrFun h2 (.inr (.inl k)),
      congrFun h2 (.inl TagStack.query), congrFun h2 (.inl TagStack.output)⟩
  · rintro ⟨h2, h3, h4, h5⟩
    rw [copyingEnd, h2, h3, h4, h5]

/-- **The two oracle machines of a Karp reduction agree**: with every oracle, they halt on the same
words with the same outputs. -/
theorem exists_stepsTo_iff (w : List (M.tm.Γ M.tm.k₀)) (u : List Bool) :
    (∃ n, StepsTo (copyingStep M O) n (initList (Complexity.CircuitAcceptance.karpMachine M) w)
      (haltList (Complexity.CircuitAcceptance.karpMachine M) u)) ↔
    ∃ n, StepsTo (Published3.Complexity.karpStep M.tm Bool fun y => O (y.map M.outputAlphabet)) n
      (initList (Published3.Complexity.karpMachine M.tm Bool) w)
      (haltList (Published3.Complexity.karpMachine M.tm Bool) u) := by
  have h1 := exists_stepsTo_iff_of_simulation
    (fun a a' => seqOracleStep_first M.tm askMachine (fun γ => M.outputAlphabet γ) TagStack.query
      TagStack.answer TagLabel.ask TagLabel.fetch O (c := a) (c' := a'))
    (exists_stepsTo_copyingEnd M O) (fun _ => rfl) (a := initList M.tm w)
    (b := haltList (Complexity.CircuitAcceptance.karpMachine M) u) rfl
  have h2 := exists_stepsTo_iff_of_simulation
    (karpStep_asKarp (tm := M.tm) (Δ := Bool) fun y => O (y.map M.outputAlphabet))
    (exists_stepsTo_officialEnd _) (fun _ => rfl) (a := initList M.tm w)
    (b := haltList (Published3.Complexity.karpMachine M.tm Bool) u) rfl
  have h0 : initList (Complexity.CircuitAcceptance.karpMachine M) w =
      seqCfg₁ M.tm askMachine (fun γ => M.outputAlphabet γ) (initList M.tm w) :=
    seqMachine_initList M.tm askMachine (fun γ => M.outputAlphabet γ) w
  rw [asKarp_initList] at h2
  rw [h0]
  refine h1.trans (Iff.trans ?_ h2.symm)
  refine exists_congr fun _ => exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  refine (copyingEnd_eq_haltList_iff M O c u).trans
    (Iff.trans ?_ (officialEnd_eq_haltList_iff _ c u).symm)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  cases O ((c.stk M.tm.k₁).map M.outputAlphabet) with
  | none => exact List.map_eq_nil_iff
  | some _ => exact iff_of_true rfl rfl

end Copying

end Published3.Links.KarpMachine
