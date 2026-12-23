import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Pi
import Canon.Lemmas.Complexity.Window.OfTM2

/-!
# The run of a stack machine for a given number of steps

A stack machine is fixed. Its output on a word `w` within `t` steps, if there is one, is computed in
polynomial time from `w` and `t` letters. So a machine that is fast on some words only may be
replaced by a function on all words.

## Main results

* `Published2.exists_polyTime_run`: the run of a machine with a clock.
-/

namespace Published2

open Complexity Complexity.PCode Turing

namespace BoundedRun

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (L : Set (Σ k, Γ k))

open Classical in
/-- A letter of the stack `k`, as a member of the set `L` if it lies there. -/
noncomputable def code (k : K) (x : Γ k) : Option L :=
  if h : (⟨k, x⟩ : Σ k, Γ k) ∈ L then some ⟨⟨k, x⟩, h⟩ else none

/-- The letter of the stack `k` with a given code. -/
def decode (k : K) (a : Option L) : Option (Γ k) :=
  a.bind fun p => if h : p.1.1 = k then some (h ▸ p.1.2) else none

variable {L}

/-- A letter of `L` is read back from its code. -/
theorem decode_code {k : K} {x : Γ k} (h : (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    decode L k (code L k x) = some x := by
  simp [decode, code, h]

/-- A word of letters of `L` is read back from the codes of its letters. -/
theorem filterMap_decode_map {k : K} {l : List (Γ k)} (h : ∀ x ∈ l, (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    (l.map (code L k)).filterMap (decode L k) = l := by
  rw [List.filterMap_map]
  conv_rhs => rw [← List.filterMap_some (l := l)]
  exact List.filterMap_congr fun x hx => decode_code (h x hx)

/-- The image of a word of letters of `L` is found from the codes of its letters. -/
theorem flatMap_decode_map {β : Type*} {k : K} {l : List (Γ k)} (f : Γ k → β)
    (h : ∀ x ∈ l, (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    ((l.map (code L k)).flatMap fun a => ((decode L k a).map f).toList) = l.map f := by
  rw [List.flatMap_map, List.map_eq_flatMap]
  exact List.flatMap_congr fun x hx => by rw [decode_code (h x hx)]; rfl

/-- The first `s` members of a list are read off the values at the first `s` places. -/
theorem filterMap_getElem?_finRange {α : Type*} (l : List α) (s : ℕ) :
    ((List.finRange s).filterMap fun i : Fin s => l[(i : ℕ)]?) = l.take s := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map, List.take_succ_cons, ← ih l]
      rfl

variable (L)

/-- The configurations with coded letters. -/
abbrev State (K Λ σ : Type) {Γ : K → Type} (L : Set (Σ k, Γ k)) : Type :=
  (Option Λ × σ) × (K → List (Option L))

/-- The code of a configuration. -/
noncomputable def encCfg (c : TM2.Cfg Γ Λ σ) : State K Λ σ L :=
  ((c.l, c.var), fun k => (c.stk k).map (code L k))

/-- The label, the internal state and the top letters of the stacks. -/
def window (s : ℕ) (x : State K Λ σ L) : (Option Λ × σ) × (K → Fin s → Option (Option L)) :=
  (x.1, fun k i => (x.2 k)[(i : ℕ)]?)

/-- The configuration whose stacks are the given top letters. -/
def topCfg (s : ℕ) (w : (Option Λ × σ) × (K → Fin s → Option (Option L))) : TM2.Cfg Γ Λ σ :=
  ⟨w.1.1, w.1.2, fun k => ((List.finRange s).filterMap (w.2 k)).filterMap (decode L k)⟩

/-- One step of a program on codes. -/
noncomputable def step (m : Λ → TM2.Stmt Γ Λ σ) (s : ℕ) (x : State K Λ σ L) : State K Λ σ L :=
  ((encCfg L (TM2.next m (topCfg L s (window L s x)))).1, fun k =>
    (encCfg L (TM2.next m (topCfg L s (window L s x)))).2 k ++ (x.2 k).drop s)

variable {L}

/-- On the code of a configuration with letters in `L` a step on codes gives the code of the next
configuration. -/
theorem step_encCfg {m : Λ → TM2.Stmt Γ Λ σ} {s : ℕ} (hs : ∀ l, TM2.stackOps (m l) < s)
    {c : TM2.Cfg Γ Λ σ} (hc : ∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    step L m s (encCfg L c) = encCfg L (TM2.next m c) := by
  have htop : topCfg L s (window L s (encCfg L c)) = ⟨c.l, c.var, fun k => (c.stk k).take s⟩ := by
    unfold topCfg window encCfg
    congr 1
    funext k
    rw [filterMap_getElem?_finRange, ← List.map_take]
    exact filterMap_decode_map fun x hx => hc k x (List.mem_of_mem_take hx)
  rw [step, htop, TM2.next_eq_append_drop m hs c]
  simp only [encCfg, List.map_append, List.map_drop]

/-- On the code of a configuration with letters in `L` steps on codes follow the program, halted
configurations staying as they are. -/
theorem iterate_step_encCfg {m : Λ → TM2.Stmt Γ Λ σ} {s : ℕ} (hs : ∀ l, TM2.stackOps (m l) < s)
    (hm : ∀ l, TM2.pushed (m l) ⊆ L) {c : TM2.Cfg Γ Λ σ}
    (hc : ∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) (t : ℕ) :
    (step L m s)^[t] (encCfg L c) = encCfg L ((TM2.next m)^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_encCfg hs hc]
    exact ih fun k => TM2.mem_of_mem_next_stk hm hc k

/-- Where `t` steps lead, halted configurations staying as they are, a run of at most `t` steps
leads. -/
theorem exists_stepsTo_of_iterate_next {m : Λ → TM2.Stmt Γ Λ σ} {c c' : TM2.Cfg Γ Λ σ} {t : ℕ}
    (h : (TM2.next m)^[t] c = c') : ∃ n ≤ t, StateTransition.StepsTo (TM2.step m) n c c' := by
  induction t generalizing c with
  | zero => exact ⟨0, le_rfl, StateTransition.stepsTo_zero.2 h⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨n, hn, hsteps⟩ := ih h
    cases hc : TM2.step m c with
    | none =>
      rw [TM2.next_eq_of_step_eq_none hc] at hsteps
      exact ⟨n, by omega, hsteps⟩
    | some b =>
      rw [TM2.next_eq_of_step_eq_some hc] at hsteps
      exact ⟨n + 1, by omega, hsteps.head hc⟩

/-- A set of letters that contains the letters of a program and of a configuration contains those of
all later configurations. -/
theorem mem_of_mem_iterate_next_stk {m : Λ → TM2.Stmt Γ Λ σ} (hm : ∀ l, TM2.pushed (m l) ⊆ L)
    {c : TM2.Cfg Γ Λ σ} (hc : ∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) (t : ℕ) (k : K) :
    ∀ x ∈ ((TM2.next m)^[t] c).stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L := by
  induction t generalizing k with
  | zero => exact hc k
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact TM2.mem_of_mem_next_stk hm ih k

/-- In each step a stack grows by less than the depth `s`. -/
theorem length_iterate_next_le {m : Λ → TM2.Stmt Γ Λ σ} {s : ℕ}
    (hs : ∀ l, TM2.stackOps (m l) < s) (c : TM2.Cfg Γ Λ σ) (k : K) (t : ℕ) :
    (((TM2.next m)^[t] c).stk k).length ≤ (c.stk k).length + t * s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine (TM2.length_next_stk_le hs _ k).trans ?_
    rw [Nat.succ_mul]
    omega

section PolyTime

variable [Fintype K] [PCode Λ] [Finite Λ] [PCode σ] [Finite σ] [PCode L] [Finite L]

/-- A step on codes takes polynomial time. -/
theorem polyTime_step (m : Λ → TM2.Stmt Γ Λ σ) (s : ℕ) : PolyTime (step L m s) := by
  have hdrop : ∀ (k : K) (i : ℕ), PolyTime fun x : State K Λ σ L => (x.2 k).drop i := fun k i =>
    PolyTime.drop (polyTime_const _) (by fun_prop)
  have hwindow : PolyTime (window (K := K) (Λ := Λ) (σ := σ) L s) := by
    refine PolyTime.prodMk (by fun_prop) (PolyTime.pi fun k => PolyTime.pi fun i => ?_)
    exact (hdrop k i).head?.congr fun x => List.head?_drop
  have hnext : PolyTime fun x : State K Λ σ L =>
      encCfg L (TM2.next m (topCfg L s (window L s x))) :=
    (PolyTime.of_finite fun w => encCfg L (TM2.next m (topCfg L s w))).comp hwindow
  exact hnext.fst.prodMk (PolyTime.pi fun k => (hnext.snd.apply k).append (hdrop k s))

omit [DecidableEq K] [Finite Λ] [Finite σ] in
/-- The size of the code of a configuration is linear in the height of its stacks. -/
theorem exists_size_encCfg_le [Finite (Option Λ × σ)] : ∃ a b : ℕ, ∀ (c : TM2.Cfg Γ Λ σ) (N : ℕ),
    (∀ k, (c.stk k).length ≤ N) → size (encCfg L c) ≤ a + b * N := by
  obtain ⟨s, hs⟩ := PCode.exists_size_le (Option Λ × σ)
  obtain ⟨r, hr⟩ := PCode.exists_size_le (Option L)
  have hlist : ∀ l : List (Option L), size l ≤ (r + 1) * l.length := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      rw [size_cons, List.length_cons, Nat.mul_succ]
      have := hr a
      omega
  refine ⟨s + Fintype.card K, Fintype.card K * (r + 1), fun c N hN => ?_⟩
  rw [size_prod, PCode.size_pi]
  have h : ∑ k, (size ((encCfg L c).2 k) + 1) ≤ ∑ _k : K, ((r + 1) * N + 1) :=
    Finset.sum_le_sum fun k _ => Nat.add_le_add_right ((hlist _).trans
      (Nat.mul_le_mul_left _ (by simpa [encCfg] using hN k))) 1
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have := hs (encCfg L c).1
  nlinarith

end PolyTime

end BoundedRun

open BoundedRun in
/-- **The run of a machine with a clock.** For a stack machine `M` there is a function, computed in
polynomial time, that finds the output of `M` on a word within a given number of steps, or the fact
that there is none. -/
theorem exists_polyTime_run {Γ₀ Γ₁ : Type} [PCode Γ₀] [Finite Γ₀] [PCode Γ₁] [Finite Γ₁]
    (M : TM2ComputableAux Γ₀ Γ₁) :
    ∃ run : List Γ₀ × List Unit → Option (List Γ₁), PolyTime run ∧
      ∀ w u v, run (w, u) = some v ↔ OutputsWithin M w v u.length := by
  classical
  let _ := M.tm.kFin
  let _ := M.tm.ΛFin
  let _ := M.tm.σFin
  let _ : PCode M.tm.Λ := PCode.ofFintype _
  let _ : PCode M.tm.σ := PCode.ofFintype _
  have : Finite (M.tm.Γ M.tm.k₀) := Finite.of_equiv Γ₀ M.inputAlphabet.symm
  have : Finite (M.tm.Γ M.tm.k₁) := Finite.of_equiv Γ₁ M.outputAlphabet.symm
  -- the letters that can occur
  obtain ⟨L, hL⟩ : ∃ L : Set (Σ k, M.tm.Γ k), L = (⋃ l, TM2.pushed (M.tm.m l)) ∪
      (Set.range (Sigma.mk M.tm.k₀) ∪ Set.range (Sigma.mk M.tm.k₁)) := ⟨_, rfl⟩
  have hLfin : L.Finite := by
    rw [hL]
    exact (Set.finite_iUnion fun l => TM2.finite_pushed (M.tm.m l)).union
      ((Set.finite_range _).union (Set.finite_range _))
  have hm : ∀ l, TM2.pushed (M.tm.m l) ⊆ L := fun l p hp => by
    rw [hL]
    exact Or.inl (Set.mem_iUnion.2 ⟨l, hp⟩)
  have h₀ : ∀ x : M.tm.Γ M.tm.k₀, (⟨M.tm.k₀, x⟩ : Σ k, M.tm.Γ k) ∈ L := fun x => by
    rw [hL]
    exact Or.inr (Or.inl ⟨x, rfl⟩)
  have h₁ : ∀ x : M.tm.Γ M.tm.k₁, (⟨M.tm.k₁, x⟩ : Σ k, M.tm.Γ k) ∈ L := fun x => by
    rw [hL]
    exact Or.inr (Or.inr ⟨x, rfl⟩)
  have : Fintype L := hLfin.fintype
  let _ : PCode L := PCode.ofFintype _
  have hs : ∀ l, TM2.stackOps (M.tm.m l) < TM2.opsBound M.tm + 1 := fun l =>
    Nat.lt_succ_of_le (TM2.stackOps_le_opsBound M.tm l)
  -- the start
  let start : List Γ₀ → TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ := fun w =>
    initList M.tm (w.map M.inputAlphabet.invFun)
  have hstart : PolyTime fun w => encCfg L (start w) := by
    refine PolyTime.prodMk (polyTime_const (some M.tm.main, M.tm.initialState))
      (PolyTime.pi fun k => ?_)
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hcode : PolyTime fun a => code L M.tm.k₀ (M.inputAlphabet.invFun a) := .of_finite _
      refine (PolyTime.map (g := fun (_ : List Γ₀) a => code L M.tm.k₀ (M.inputAlphabet.invFun a))
        (hcode.comp PolyTime.snd') polyTime_id).congr fun w => ?_
      rw [FinTM2.initList_stk_k₀, List.map_map]
      rfl
    · exact (polyTime_const []).congr fun w => by
        rw [FinTM2.initList_stk_of_ne _ _ hk, List.map_nil]
  have hletters : ∀ w k, ∀ x ∈ (start w).stk k, (⟨k, x⟩ : Σ k, M.tm.Γ k) ∈ L := by
    intro w k x hx
    by_cases hk : k = M.tm.k₀
    · subst hk
      exact h₀ x
    · rw [FinTM2.initList_stk_of_ne _ _ hk] at hx
      simp at hx
  -- the end
  let halted : State M.tm.K M.tm.Λ M.tm.σ L → Prop := fun x =>
    x.1 = (none, M.tm.initialState) ∧ ∀ k, k ≠ M.tm.k₁ → x.2 k = []
  let out : State M.tm.K M.tm.Λ M.tm.σ L → Option (List Γ₁) := fun x =>
    if halted x then
      some ((x.2 M.tm.k₁).flatMap fun a => ((decode L M.tm.k₁ a).map M.outputAlphabet).toList)
    else none
  have hout : PolyTime out := by
    have hhalted : PolyTime fun x => decide (halted x) := by
      refine ((PolyTime.of_finite fun y : (Option M.tm.Λ × M.tm.σ) × (M.tm.K → Bool) =>
        decide (y.1 = (none, M.tm.initialState) ∧ ∀ k, k ≠ M.tm.k₁ → y.2 k = true)).comp
          (PolyTime.fst'.prodMk (PolyTime.pi fun k =>
            (PolyTime.snd'.apply k).isEmpty))).congr fun x => ?_
      simp [halted]
    have hletter : PolyTime fun a : Option L =>
        ((decode L M.tm.k₁ a).map M.outputAlphabet).toList := .of_finite _
    have hword : PolyTime fun x : State M.tm.K M.tm.Λ M.tm.σ L => (x.2 M.tm.k₁).flatMap fun a =>
        ((decode L M.tm.k₁ a).map M.outputAlphabet).toList :=
      PolyTime.flatMap (g := fun (_ : State M.tm.K M.tm.Λ M.tm.σ L) a =>
        ((decode L M.tm.k₁ a).map M.outputAlphabet).toList) (hletter.comp PolyTime.snd')
        (PolyTime.snd'.apply M.tm.k₁)
    exact PolyTime.ite hhalted (hword.cons (polyTime_const [])).head? (polyTime_const none)
  have hout_enc : ∀ (c : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) (v : List Γ₁),
      (∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, M.tm.Γ k) ∈ L) →
      (out (encCfg L c) = some v ↔ c = haltList M.tm (v.map M.outputAlphabet.invFun)) := by
    intro c v hc
    have hhalted : halted (encCfg L c) ↔
        c.l = none ∧ c.var = M.tm.initialState ∧ ∀ k, k ≠ M.tm.k₁ → c.stk k = [] := by
      simp [halted, encCfg, and_assoc]
    have hval : out (encCfg L c) = if halted (encCfg L c) then
        some ((c.stk M.tm.k₁).map M.outputAlphabet) else none := by
      simp only [out]
      rw [← flatMap_decode_map M.outputAlphabet (hc M.tm.k₁)]
      rfl
    rw [hval]
    split_ifs with h
    · rw [Option.some_inj]
      constructor
      · rintro rfl
        obtain ⟨h₂, h₃, h₄⟩ := hhalted.1 h
        obtain ⟨l, x, S⟩ := c
        obtain rfl : l = none := h₂
        obtain rfl : x = M.tm.initialState := h₃
        refine congrArg (TM2.Cfg.mk none M.tm.initialState) (funext fun k => ?_)
        by_cases hk : k = M.tm.k₁
        · subst hk
          refine Eq.trans ?_ (FinTM2.haltList_stk_k₁ M.tm _).symm
          simp
        · exact (h₄ k hk).trans (FinTM2.haltList_stk_of_ne M.tm _ hk).symm
      · rintro rfl
        rw [FinTM2.haltList_stk_k₁]
        simp
    · refine iff_of_false (by simp) fun e => h (hhalted.2 ?_)
      subst e
      exact ⟨rfl, rfl, fun k hk => FinTM2.haltList_stk_of_ne M.tm _ hk⟩
  have hrun : PolyTime fun p : List Γ₀ × List Unit =>
      (BoundedRun.step L M.tm.m (TM2.opsBound M.tm + 1))^[p.2.length] (encCfg L (start p.1)) := by
    obtain ⟨a, b, hab⟩ := exists_size_encCfg_le (K := M.tm.K) (Λ := M.tm.Λ) (σ := M.tm.σ) (L := L)
    refine PolyTime.iterate (f := fun _ => BoundedRun.step L M.tm.m (TM2.opsBound M.tm + 1))
      (n := fun p : List Γ₀ × List Unit => p.2.length) ((polyTime_step _ _).comp PolyTime.snd')
      (hstart.comp PolyTime.fst') (by fun_prop) (Polynomial.C a + Polynomial.C b *
        (Polynomial.X + Polynomial.X * Polynomial.C (TM2.opsBound M.tm + 1))) fun p i hi => ?_
    rw [iterate_step_encCfg hs hm (hletters p.1)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine hab _ _ fun k => (length_iterate_next_le hs _ k i).trans ?_
    have h := size_prod p
    have hw := length_le_size p.1
    have hu := length_le_size p.2
    have h₁ : ((start p.1).stk k).length ≤ size p := by
      refine (TM2.length_initList_stk M.tm (p.1.map M.inputAlphabet.invFun) k).le.trans ?_
      rw [List.length_map]
      split_ifs <;> omega
    have h₂ : i ≤ size p := by omega
    exact Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂)
  refine ⟨_, hout.comp hrun, fun w u v => ?_⟩
  rw [iterate_step_encCfg hs hm (hletters w),
    hout_enc _ _ (mem_of_mem_iterate_next_stk hm (hletters w) _)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn, h⟩ := exists_stepsTo_of_iterate_next h
    exact FinTM2.nonempty_outputsInTime_iff.2 ⟨n, hn, h⟩
  · obtain ⟨n, hn, h⟩ := FinTM2.nonempty_outputsInTime_iff.1 h
    exact TM2.iterate_next_eq_of_stepsTo h (FinTM2.step_haltList _ _) hn

end Published2
