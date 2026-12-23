import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.TM2.Const

/-!
# Oracle machines with separate stacks

An oracle machine may use its input stack for the queries, or give an answer of its oracle as its
output, and it may count on an answer to every query. `Published2.separateMachine` carries out such
a program with an input stack and an output stack of its own, and with an oracle that is a partial
function: a query that is not answered is replaced by a fixed word that has an answer. It moves its
input to the old input stack and, where the old machine halts, the old output to its output stack.

## Main results

* `Published2.separateMachine_stepsTo`: the run of this machine.
-/

open Turing StateTransition Complexity

namespace Published2

section Move

variable {K : Type} {Γ : K → Type} {Λ σ₁ σ₂ : Type}

/-- Move the top letter of the stack `k` to the stack `k'` and start again; when `k` is empty, go on
with the next statement. -/
def moveStmt (k k' : K) (f : Γ k → Bool) (g : Bool → Γ k') (again : Λ)
    (next : TM2.Stmt Γ Λ (σ₁ × σ₂ × Option Bool)) : TM2.Stmt Γ Λ (σ₁ × σ₂ × Option Bool) :=
  .pop k (fun s o => (s.1, s.2.1, o.map f)) <| .branch (fun s => s.2.2.isSome)
    (.push k' (fun s => g (s.2.2.getD false)) (.goto fun _ => again)) next

/-- The loop moves the whole stack, mirrored. -/
theorem move_stepsTo [DecidableEq K] {k k' : K} (hk : k ≠ k') {f : Γ k → Bool} {g : Bool → Γ k'}
    {again : Λ} {next : TM2.Stmt Γ Λ (σ₁ × σ₂ × Option Bool)}
    {step : TM2.Cfg Γ Λ (σ₁ × σ₂ × Option Bool) → Option (TM2.Cfg Γ Λ (σ₁ × σ₂ × Option Bool))}
    (h : ∀ v S, step ⟨some again, v, S⟩ = some (TM2.stepAux (moveStmt k k' f g again next) v S))
    (s₁ : σ₁) (s₂ : σ₂) (r : Option Bool) (S : ∀ k, List (Γ k)) :
    StepsTo step ((S k).length + 1) ⟨some again, (s₁, s₂, r), S⟩
      (TM2.stepAux next (s₁, s₂, none) (Function.update (Function.update S k []) k'
        (((S k).map fun x => g (f x)).reverse ++ S k'))) := by
  generalize hx : S k = x
  induction x generalizing r S with
  | nil =>
    have e : Function.update (Function.update S k []) k' (S k') = Function.update S k [] :=
      Function.update_eq_iff.2 ⟨(Function.update_of_ne hk.symm _ _).symm, fun _ _ => rfl⟩
    refine StepsTo.single ((h _ _).trans (congrArg some ?_))
    simp [moveStmt, TM2.stepAux, hx, e]
  | cons a x ih =>
    have hS : Function.update (Function.update S k x) k' (g (f a) :: S k') k = x := by simp [hk]
    have e := ih (some (f a)) _ hS
    have e' : Function.update (Function.update (Function.update (Function.update S k x) k'
        (g (f a) :: S k')) k []) k' ((x.map fun x => g (f x)).reverse ++
          Function.update (Function.update S k x) k' (g (f a) :: S k') k') =
        Function.update (Function.update S k []) k'
          (((a :: x).map fun x => g (f x)).reverse ++ S k') := by
      funext j
      by_cases h' : j = k'
      · subst h'; simp
      · by_cases h : j = k
        · subst h; simp [h']
        · simp [h, h']
    rw [e'] at e
    refine StepsTo.head ((h _ _).trans (congrArg some ?_)) e
    simp [moveStmt, TM2.stepAux, hx, hk.symm]

end Move

/-- The labels that are added: the input is moved in two rounds, the machine goes on after an
answer, the query stack is emptied, and the output is moved in two rounds. -/
inductive SeparateLabel
  | load | reload | back | drain | unload | reunload

instance : Fintype SeparateLabel :=
  ⟨⟨{.load, .reload, .back, .drain, .unload, .reunload}, by simp⟩, fun l => by cases l <;> simp⟩

variable (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Bool)
  (e₁ : tm.Γ tm.k₁ ≃ Bool) (w₀ : List (tm.Γ kq))

/-- The machine that carries out the program of `tm` with an input stack `inl ()` and an output
stack `inr (inr ())` of its own. A query that is not answered is replaced by the query `w₀`. -/
noncomputable def separateMachine : FinTM2 where
  K := Unit ⊕ (tm.K ⊕ Unit)
  kDecidableEq := haveI := tm.kDecidableEq; inferInstance
  kFin := haveI := tm.kFin; inferInstance
  k₀ := .inl ()
  k₁ := .inr (.inr ())
  Γ := TM2.sumΓ (fun _ => Bool) (TM2.sumΓ tm.Γ fun _ => Bool)
  Λ := tm.Λ ⊕ SeparateLabel
  main := .inr .load
  ΛFin := haveI := tm.ΛFin; inferInstance
  σ := Unit × tm.σ × Option Bool
  initialState := ((), tm.initialState, none)
  σFin := haveI := tm.σFin; inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun l => match l with
    | .inl l => open Classical in if l = qs then .goto fun _ => .inr .drain else
        (tm.m l).sub (.inr .unload) .inl
    | .inr .load => moveStmt (.inl ()) (.inr (.inr ())) id id (.inr .load)
        (.goto fun _ => .inr .reload)
    | .inr .reload => moveStmt (.inr (.inr ())) (.inr (.inl tm.k₀)) id e₀.symm (.inr .reload)
        (.goto fun _ => .inl tm.main)
    | .inr .back => .goto fun _ => .inl as
    | .inr .drain => .pop (.inr (.inl kq)) (fun s o => (s.1, s.2.1, o.map fun _ => false)) <|
        .branch (fun s => s.2.2.isSome) (.goto fun _ => .inr .drain) <|
          TM2.Stmt.pushWord (.inr (.inl kq)) w₀ (.goto fun _ => .inl qs)
    | .inr .unload => moveStmt (.inr (.inl tm.k₁)) (.inl ()) e₁ id (.inr .unload)
        (.goto fun _ => .inr .reunload)
    | .inr .reunload => moveStmt (.inl ()) (.inr (.inr ())) id id (.inr .reunload) .halt

/-- The stacks: an input, the old stacks and an output. -/
abbrev separateStk (a : List Bool) (S : ∀ k, List (tm.Γ k)) (b : List Bool) :
    ∀ k, List (TM2.sumΓ (fun _ : Unit => Bool) (TM2.sumΓ tm.Γ fun _ : Unit => Bool) k) :=
  TM2.liftStk (fun _ => a) (TM2.liftStk S fun _ => b)

/-- An old stack is changed. -/
theorem update_separateStk (a : List Bool) (S : ∀ k, List (tm.Γ k)) (b : List Bool) (k : tm.K)
    (x : List (tm.Γ k)) : Function.update (separateStk tm a S b) (.inr (.inl k)) x =
      separateStk tm a (Function.update S k x) b := by
  simp only [TM2.update_liftStk_inr, TM2.update_liftStk_inl]

variable (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))

/-- The step function of this machine with the oracle `O`. -/
noncomputable def separateStep : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg →
    Option (separateMachine tm kq qs as e₀ e₁ w₀).Cfg :=
  oracleStep (separateMachine tm kq qs as e₀ e₁ w₀) (.inr (.inl kq)) (.inr (.inl ka)) (.inl qs)
    (.inr .back) O

/-- A configuration of the old machine; a halted one waits at `unload`. -/
def separateCfg (c : tm.Cfg) : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg :=
  ⟨some (c.l.elim (.inr .unload) .inl), ((), c.var, none),
    separateStk tm [] c.stk []⟩

/-- At an added label the oracle is not asked. -/
theorem separateStep_inr (l : SeparateLabel) (v : Unit × tm.σ × Option Bool)
    (S : ∀ k, List ((separateMachine tm kq qs as e₀ e₁ w₀).Γ k)) :
    separateStep tm kq ka qs as e₀ e₁ w₀ O ⟨some (.inr l), v, S⟩ =
      some (TM2.stepAux ((separateMachine tm kq qs as e₀ e₁ w₀).m (.inr l)) v S) :=
  oracleStep_of_ne (separateMachine tm kq qs as e₀ e₁ w₀) (.inr (.inl kq)) (.inr (.inl ka))
    (.inl qs) (.inr .back) O Sum.inr_ne_inl v S

/-- A query that is answered is carried out in two steps. -/
theorem separateStep_answered {v : tm.σ} {S : ∀ k, List (tm.Γ k)} {u : List (tm.Γ ka)}
    (hu : O (S kq) = some u) :
    StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) 2
      (separateCfg tm kq qs as e₀ e₁ w₀ ⟨some qs, v, S⟩)
      (separateCfg tm kq qs as e₀ e₁ w₀
        ⟨some as, v, Function.update (Function.update S kq []) ka u⟩) := by
  refine StepsTo.head (oracleStep_of_answered (separateMachine tm kq qs as e₀ e₁ w₀)
    (.inr (.inl kq)) (.inr (.inl ka)) (.inl qs) (.inr .back) O _ _ (u := u) hu)
    (StepsTo.single ((separateStep_inr ..).trans (congrArg some ?_)))
  exact congrArg (fun R => (⟨some (.inl as), ((), v, none), R⟩ :
    (separateMachine tm kq qs as e₀ e₁ w₀).Cfg)) ((congrArg (Function.update · _ _)
      (update_separateStk ..)).trans (update_separateStk ..))

/-- The query stack is emptied and the fixed word is written on it. -/
theorem separateStep_drain (v : tm.σ) (r : Option Bool) (S : ∀ k, List (tm.Γ k)) :
    StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) ((S kq).length + 1)
      ⟨some (.inr .drain), ((), v, r), separateStk tm [] S []⟩
      (separateCfg tm kq qs as e₀ e₁ w₀ ⟨some qs, v, Function.update S kq w₀⟩) := by
  generalize hx : S kq = x
  induction x generalizing r S with
  | nil =>
    refine StepsTo.single ((separateStep_inr ..).trans (congrArg some ?_))
    simp only [separateMachine, TM2.stepAux, TM2.liftStk_inr, TM2.liftStk_inl, hx, List.head?_nil,
      Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
    refine (TM2.stepAux_pushWord (Γ := TM2.sumΓ (fun _ => Bool) (TM2.sumΓ tm.Γ fun _ => Bool))
      (.inr (.inl kq)) w₀ _ _ _).trans ?_
    have e : Function.update (Function.update (separateStk tm [] S []) (.inr (.inl kq)) [])
        (.inr (.inl kq)) (w₀ ++ Function.update (separateStk tm [] S []) (.inr (.inl kq)) []
          (.inr (.inl kq))) = separateStk tm [] (Function.update S kq w₀) [] := by
      rw [Function.update_self, List.append_nil, Function.update_idem, update_separateStk]
    exact congrArg (fun R => (⟨some (.inl qs), ((), v, none), R⟩ :
      (separateMachine tm kq qs as e₀ e₁ w₀).Cfg)) e
  | cons a x ih =>
    have hS : Function.update S kq x kq = x := Function.update_self _ _ _
    have e := ih (some false) _ hS
    rw [Function.update_idem] at e
    refine StepsTo.head ((separateStep_inr ..).trans (congrArg some ?_)) e
    simp only [separateMachine, TM2.stepAux, TM2.liftStk_inr, TM2.liftStk_inl, hx, List.head?_cons,
      Option.map_some, Option.isSome_some, cond_true, List.tail_cons]
    exact congrArg (fun R => (⟨some (.inr .drain), ((), v, some false), R⟩ :
      (separateMachine tm kq qs as e₀ e₁ w₀).Cfg)) (update_separateStk ..)

/-- A step of the old machine, with an oracle that answers every query that `O` does not answer as
`O` answers `w₀`, is carried out in at most `q + 4` steps, `q` being the length of the query. -/
theorem separateStep_step {u₀ : List (tm.Γ ka)} (h₀ : O w₀ = some u₀) {c c' : tm.Cfg}
    (h : oracleStep tm kq ka qs as (fun q => some ((O q).getD u₀)) c = some c') :
    ∃ m ≤ (c.stk kq).length + 4, StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) m
      (separateCfg tm kq qs as e₀ e₁ w₀ c) (separateCfg tm kq qs as e₀ e₁ w₀ c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  by_cases hl : l = qs
  · subst hl
    rw [oracleStep_of_answered tm kq ka l as _ v S rfl] at h
    obtain rfl := Option.some.inj h
    cases hO : O (S kq) with
    | some u => exact ⟨2, by omega, separateStep_answered tm kq ka l as e₀ e₁ w₀ O hO⟩
    | none =>
      have h₁ : separateStep tm kq ka l as e₀ e₁ w₀ O
          (separateCfg tm kq l as e₀ e₁ w₀ ⟨some l, v, S⟩) =
          some ⟨some (.inr .drain), ((), v, none),
            separateStk tm [] S []⟩ := by
        refine (oracleStep_of_unanswered (separateMachine tm kq l as e₀ e₁ w₀)
          (.inr (.inl kq)) (.inr (.inl ka)) (.inl l) (.inr .back) O _ _ hO).trans
          (congrArg some ?_)
        simp [separateMachine, TM2.stepAux]
      have h₂ := separateStep_answered tm kq ka l as e₀ e₁ w₀ O (v := v)
        (S := Function.update S kq w₀) (u := u₀) (by rw [Function.update_self, h₀])
      rw [Function.update_idem] at h₂
      exact ⟨_, by dsimp only; omega,
        ((StepsTo.single h₁).trans (separateStep_drain ..)).trans h₂⟩
  · rw [oracleStep_of_ne tm kq ka qs as _ hl v S] at h
    obtain rfl := Option.some.inj h
    refine ⟨1, by omega, StepsTo.single ((oracleStep_of_ne (separateMachine tm kq qs as e₀ e₁ w₀)
      (.inr (.inl kq)) (.inr (.inl ka)) (.inl qs) (.inr .back) O
      (fun h => hl (Sum.inl.inj h)) _ _).trans (congrArg some ?_))⟩
    simp only [separateMachine, if_neg hl]
    exact TM2.stepAux_sub ..

/-- A run of the old machine is carried out with a bounded number of further steps for each
query. -/
theorem separateStep_stepsTo (hqa : kq ≠ ka) {u₀ : List (tm.Γ ka)} (h₀ : O w₀ = some u₀) {n L : ℕ}
    {c c' : tm.Cfg}
    (h : StepsTo (oracleStep tm kq ka qs as fun q => some ((O q).getD u₀)) n c c')
    (hL : (c.stk kq).length + TM2.opsBound tm * n ≤ L) :
    ∃ m ≤ n * (L + 4), StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) m
      (separateCfg tm kq qs as e₀ e₁ w₀ c) (separateCfg tm kq qs as e₀ e₁ w₀ c') := by
  induction n generalizing c with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    exact ⟨0, by omega, StepsTo.refl ..⟩
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := stepsTo_succ.1 h
    have h₁ := length_oracleStep_le tm kq ka qs as _ hb hqa
    rw [Nat.mul_succ] at hL
    obtain ⟨m₁, hm₁, r₁⟩ := separateStep_step tm kq ka qs as e₀ e₁ w₀ O h₀ hb
    obtain ⟨m₂, hm₂, r₂⟩ := ih h (by omega)
    refine ⟨m₁ + m₂, ?_, r₁.trans r₂⟩
    rw [Nat.succ_mul]
    omega

/-- The input is moved to the old input stack. -/
theorem separateStep_load (x : List Bool) :
    StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) (x.length + 1 + (x.length + 1))
      (initList (separateMachine tm kq qs as e₀ e₁ w₀) x)
      (separateCfg tm kq qs as e₀ e₁ w₀ (initList tm (x.map e₀.symm))) := by
  have r₁ := move_stepsTo (k := .inl ()) (k' := .inr (.inr ())) (f := id) (g := id)
    Sum.inl_ne_inr (separateStep_inr tm kq ka qs as e₀ e₁ w₀ O .load) () tm.initialState none
    (separateStk tm x (fun _ => []) [])
  have r₂ := move_stepsTo (k := .inr (.inr ())) (k' := .inr (.inl tm.k₀)) (f := id) (g := e₀.symm)
    (fun h => Sum.inr_ne_inl (Sum.inr.inj h)) (separateStep_inr tm kq ka qs as e₀ e₁ w₀ O .reload)
    () tm.initialState none (separateStk tm [] (fun _ => []) x.reverse)
  have h₀ : (initList (separateMachine tm kq qs as e₀ e₁ w₀) x).stk =
      separateStk tm x (fun _ => []) [] := by
    refine (FinTM2.initList_stk_eq_update _ _).trans (funext fun k => ?_)
    rcases k with _ | _ | _
    · exact Function.update_self ..
    · exact Function.update_of_ne Sum.inr_ne_inl ..
    · exact Function.update_of_ne Sum.inr_ne_inl ..
  have h₁ : Function.update (Function.update (separateStk tm x (fun _ => []) []) (.inl ()) [])
      (.inr (.inr ())) ((x.map fun a => id (id a)).reverse ++ []) =
        separateStk tm [] (fun _ => []) x.reverse := by
    funext k
    rcases k with _ | _ | _ <;> simp
  have h₂ : Function.update (Function.update (separateStk tm [] (fun _ => []) x.reverse)
      (.inr (.inr ())) []) (.inr (.inl tm.k₀)) ((x.reverse.map fun a => e₀.symm (id a)).reverse ++
        []) = separateStk tm [] (initList tm (x.map e₀.symm)).stk [] := by
    rw [FinTM2.initList_stk_eq_update]
    funext k
    rcases k with _ | _ | _ <;> simp
  let cfg (l : SeparateLabel) (R) : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg :=
    ⟨some (.inr l), ((), tm.initialState, none), R⟩
  have r₁' : StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) (x.length + 1)
      (initList (separateMachine tm kq qs as e₀ e₁ w₀) x)
      (cfg .reload (separateStk tm [] (fun _ => []) x.reverse)) :=
    cast (congrArg₂ (StepsTo _ _) (congrArg (cfg .load) h₀.symm) (congrArg (cfg .reload) h₁)) r₁
  have r₂' : StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) (x.reverse.length + 1)
      (cfg .reload (separateStk tm [] (fun _ => []) x.reverse))
      (separateCfg tm kq qs as e₀ e₁ w₀ (initList tm (x.map e₀.symm))) :=
    cast (congrArg (StepsTo _ _ _) (congrArg (fun R => (⟨some (.inl tm.main),
      ((), tm.initialState, none), R⟩ : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg)) h₂)) r₂
  rw [List.length_reverse] at r₂'
  exact r₁'.trans r₂'

/-- Where the old machine halts, its output is moved to the new output stack. -/
theorem separateStep_unload {c : tm.Cfg} (hc : c.l = none) :
    ∃ c' : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg, c'.l = none ∧
      c'.stk (.inr (.inr ())) = (c.stk tm.k₁).map e₁ ∧
      StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O)
        ((c.stk tm.k₁).length + 1 + ((c.stk tm.k₁).length + 1))
        (separateCfg tm kq qs as e₀ e₁ w₀ c) c' := by
  obtain ⟨l, v, S⟩ := c
  obtain rfl : l = none := hc
  have r₁ := move_stepsTo (k := .inr (.inl tm.k₁)) (k' := .inl ()) (f := e₁) (g := id)
    Sum.inr_ne_inl (separateStep_inr tm kq ka qs as e₀ e₁ w₀ O .unload) () v none
    (separateStk tm [] S [])
  have r₂ := move_stepsTo (k := .inl ()) (k' := .inr (.inr ())) (f := id) (g := id)
    Sum.inl_ne_inr (separateStep_inr tm kq ka qs as e₀ e₁ w₀ O .reunload) () v none
    (separateStk tm ((S tm.k₁).map e₁).reverse (Function.update S tm.k₁ []) [])
  have h₁ : Function.update (Function.update (separateStk tm [] S []) (.inr (.inl tm.k₁)) [])
      (.inl ()) (((S tm.k₁).map fun a => id (e₁ a)).reverse ++ []) =
        separateStk tm ((S tm.k₁).map e₁).reverse (Function.update S tm.k₁ []) [] := by
    funext k
    rcases k with _ | _ | _ <;> simp
  have h₂ : Function.update (Function.update (separateStk tm ((S tm.k₁).map e₁).reverse
      (Function.update S tm.k₁ []) []) (.inl ()) []) (.inr (.inr ()))
      ((((S tm.k₁).map e₁).reverse.map fun a => id (id a)).reverse ++ []) =
        separateStk tm [] (Function.update S tm.k₁ []) ((S tm.k₁).map e₁) := by
    funext k
    rcases k with _ | _ | _ <;> simp
  have r₁' := cast (congrArg (StepsTo _ _ _) (congrArg (fun R => (⟨some (.inr .reunload),
    ((), v, none), R⟩ : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg)) h₁)) r₁
  have r₂' : StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O)
      (((S tm.k₁).map e₁).reverse.length + 1) _ _ := cast (congrArg (StepsTo _ _ _)
    (congrArg (fun R => (⟨none, ((), v, none), R⟩ :
      (separateMachine tm kq qs as e₀ e₁ w₀).Cfg)) h₂)) r₂
  rw [List.length_reverse, List.length_map] at r₂'
  exact ⟨_, rfl, rfl, r₁'.trans r₂'⟩

/-- **The run of the machine with separate stacks.** Let the oracle `O` answer the query `w₀` by
`u₀`. When the old machine, with the oracle that answers by `u₀` every query that `O` does not
answer, halts after `n` steps on the word `x`, then the new machine with the oracle `O` halts on `x`
with the same output, in a time bounded by `n` and by the lengths of `x` and of the output. -/
theorem separateMachine_stepsTo (hqa : kq ≠ ka) {u₀ : List (tm.Γ ka)} (h₀ : O w₀ = some u₀)
    {x : List Bool} {n : ℕ} {c : tm.Cfg} (hc : c.l = none)
    (h : StepsTo (oracleStep tm kq ka qs as fun q => some ((O q).getD u₀)) n
      (initList tm (x.map e₀.symm)) c) :
    ∃ m ≤ 2 * (x.length + 1) + n * (x.length + TM2.opsBound tm * n + 4) +
      2 * ((c.stk tm.k₁).length + 1), ∃ c' : (separateMachine tm kq qs as e₀ e₁ w₀).Cfg,
        c'.l = none ∧ c'.stk (.inr (.inr ())) = (c.stk tm.k₁).map e₁ ∧
        StepsTo (separateStep tm kq ka qs as e₀ e₁ w₀ O) m
          (initList (separateMachine tm kq qs as e₀ e₁ w₀) x) c' := by
  obtain ⟨m, hm, r⟩ := separateStep_stepsTo tm kq ka qs as e₀ e₁ w₀ O hqa h₀ h
    (L := x.length + TM2.opsBound tm * n) (Nat.add_le_add_right (by
      rw [TM2.length_initList_stk]
      split_ifs <;> simp) _)
  obtain ⟨c', hc', hout, r'⟩ := separateStep_unload tm kq ka qs as e₀ e₁ w₀ O hc
  exact ⟨_, by omega, c', hc', hout, ((separateStep_load ..).trans r).trans r'⟩

end Published2
