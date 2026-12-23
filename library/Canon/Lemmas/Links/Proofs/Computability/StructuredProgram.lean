/-
Structured programs for random access machines: the two semantics agree.
-/
import Canon.Lemmas.RAM.Code
import Canon.Published.Computability.WordRAM

/-!
# Structured programs for random access machines

The proofs about running times write their programs in the language `RAM.Stmt`, whose assignments
read or write at most one entry of an array, and count the instructions of the machine to which a
program is translated.  The language is a part of the one of `Published.Computability.WordRAM`.  On
a store whose arrays respect the bound a program has the same result in both, and the two running
times differ at most by the factor two.

## Main results

* `Published.Links.StructuredProgram.exists_run_iff`: the results of a program are the same.
* `Published.Links.StructuredProgram.exists_run`, `exists_run_of_run`: the running times differ at
  most by the factor two.
-/

namespace Published.Links.StructuredProgram

open Published.Computability Published.Computability.WordRAM

/-- The store of the proofs as a store with variables and arrays numbered by natural numbers. -/
def store (s : RAM.Store) : Store ℕ ℕ := ⟨s.var, s.arr⟩

/-- A constant or a variable as an operand. -/
def operand : RAM.Atom → Operand ℕ ℕ
  | .const c => .inl c
  | .var v => .inr (.inl v)

/-- The entry of an array whose index is a constant or a variable. -/
def entry (r : ℕ) : RAM.Atom → Ref ℕ ℕ
  | .const c => .inr (r, .inl c)
  | .var v => .inr (r, .inr v)

/-- The four operations. -/
def operation : RAM.Op → Computability.RAM.ArithOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

/-- The six comparisons. -/
def comparison : RAM.Cmp → Computability.RAM.Cmp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .gt => .gt
  | .le => .le
  | .ge => .ge

/-- A program of the proofs as a structured program. -/
def program : RAM.Stmt → WhileProgram (Assignment ℕ ℕ) (Comparison ℕ ℕ)
  | .op x o a b => .instr (.inl x, operation o, operand a, operand b)
  | .load x r i => .instr (.inl x, .add, .inr (entry r i), .inl 0)
  | .store r i a => .instr (entry r i, .add, operand a, .inl 0)
  | .seq p q => .seq (program p) (program q)
  | .ite c a b p q => .ite (operand a, comparison c, operand b) (program p) (program q)
  | .loop c a b p => .loop (operand a, comparison c, operand b) (program p)
  | .skip => .skip

variable {B : ℕ} {cap : ℕ → ℕ}

theorem value_operand (s : RAM.Store) (a : RAM.Atom) :
    value cap (store s) (operand a) = some (a.eval s) := by
  cases a <;> rfl

theorem cell_entry (s : RAM.Store) (r : ℕ) (i : RAM.Atom) : cell cap (store s) (entry r i) =
    if 0 ≤ i.eval s ∧ i.eval s < cap r then some (.inr (r, (i.eval s).toNat)) else none := by
  cases i <;> rfl

theorem value_entry (s : RAM.Store) (r : ℕ) (i : RAM.Atom) :
    value cap (store s) (.inr (entry r i)) =
      if 0 ≤ i.eval s ∧ i.eval s < cap r then some (s.arr r (i.eval s).toNat) else none := by
  rw [value, cell_entry]
  split_ifs <;> rfl

theorem abs_le_iff (v : ℤ) : |v| ≤ (B : ℤ) ↔ v.natAbs ≤ B := by
  rw [Int.abs_eq_natAbs, Nat.cast_le]

theorem apply_operation (o : RAM.Op) (x y : ℤ) :
    (operation o).apply x y = if o.defined x y then some (o.eval x y) else none := by
  cases o <;> simp [operation, Computability.RAM.ArithOp.apply, RAM.Op.defined, RAM.Op.eval]

theorem test_comparison (s : RAM.Store) (c : RAM.Cmp) (a b : RAM.Atom) :
    test cap (operand a, comparison c, operand b) (store s) =
      some (c.eval (a.eval s) (b.eval s)) := by
  rw [test, value_operand, value_operand]
  cases c <;> rfl

theorem write_var (s : RAM.Store) (x : ℕ) (v : ℤ) :
    write (store s) (.inl x) v = store (s.setVar x v) := by
  ext y <;> simp [write, store, RAM.Store.setVar, eq_comm]

theorem write_entry (s : RAM.Store) (r i : ℕ) (v : ℤ) :
    write (store s) (.inr (r, i)) v = store (s.setArr r i v) := by
  ext y <;> simp [write, store, RAM.Store.setArr, eq_comm]

theorem assign_op (s : RAM.Store) (x : ℕ) (o : RAM.Op) (a b : RAM.Atom) :
    assign cap B (.inl x, operation o, operand a, operand b) (store s) =
      if o.defined (a.eval s) (b.eval s) ∧ (o.eval (a.eval s) (b.eval s)).natAbs ≤ B then
        some (store (s.setVar x (o.eval (a.eval s) (b.eval s)))) else none := by
  rw [assign, value_operand, value_operand, Option.bind_some, Option.bind_some, apply_operation]
  by_cases h : o.defined (a.eval s) (b.eval s)
  · simp [h, cell, write_var, abs_le_iff]
  · simp [h]

theorem assign_load (s : RAM.Store) (x r : ℕ) (i : RAM.Atom) :
    assign cap B (.inl x, .add, .inr (entry r i), .inl 0) (store s) =
      if (0 ≤ i.eval s ∧ i.eval s < cap r) ∧ (s.arr r (i.eval s).toNat).natAbs ≤ B then
        some (store (s.setVar x (s.arr r (i.eval s).toNat))) else none := by
  rw [assign, value_entry]
  by_cases h : 0 ≤ i.eval s ∧ i.eval s < cap r
  · simp [h, value, cell, Computability.RAM.ArithOp.apply, write_var, abs_le_iff]
  · simp [h]

theorem assign_store (s : RAM.Store) (r : ℕ) (i a : RAM.Atom) :
    assign cap B (entry r i, .add, operand a, .inl 0) (store s) =
      if (0 ≤ i.eval s ∧ i.eval s < cap r) ∧ (a.eval s).natAbs ≤ B then
        some (store (s.setArr r (i.eval s).toNat (a.eval s))) else none := by
  rw [assign, value_operand, value, cell_entry]
  by_cases h : 0 ≤ i.eval s ∧ i.eval s < cap r
  · simp [h, Computability.RAM.ArithOp.apply, write_entry, abs_le_iff]
  · simp [h, Computability.RAM.ArithOp.apply]

/-- The entries of the arrays respect the bound. -/
def Respects (B : ℕ) (cap : ℕ → ℕ) (s : RAM.Store) : Prop :=
  ∀ r, ∀ i < cap r, (s.arr r i).natAbs ≤ B

/-- A program that ends in the language of the proofs ends in the same store as a structured
program, which takes at most the same time and at least half of it. -/
theorem exists_run {p : RAM.Stmt} {s s' : RAM.Store} {t : ℕ} (h : RAM.Run B cap p s t s')
    (hs : Respects B cap s) : Respects B cap s' ∧
      ∃ t', t' ≤ t ∧ t ≤ 2 * t' ∧ Run cap B (program p) (store s) t' (store s') := by
  induction h with
  | @op x o a b s hdef hB =>
    exact ⟨hs, 1, le_rfl, by omega, .instr ((assign_op s x o a b).trans (if_pos ⟨hdef, hB⟩))⟩
  | @load x r i s j hj hcap =>
    refine ⟨hs, 1, by omega, by omega, .instr ((assign_load s x r i).trans ?_)⟩
    rw [hj, Int.toNat_natCast]
    exact if_pos ⟨⟨by omega, by omega⟩, hs r j hcap⟩
  | @store r i a s j hj hcap hB =>
    refine ⟨fun r' i' hi' => ?_, 1, by omega, by omega, .instr ((assign_store s r i a).trans ?_)⟩
    · by_cases h : r' = r ∧ i' = j
      · obtain ⟨rfl, rfl⟩ := h
        simpa using hB
      · rw [RAM.Store.setArr_arr_ne _ _ h]
        exact hs r' i' hi'
    · rw [hj, Int.toNat_natCast]
      exact if_pos ⟨⟨by omega, by omega⟩, hB⟩
  | seq _ _ ih ih' =>
    obtain ⟨h1, t1, h2, h3, h4⟩ := ih hs
    obtain ⟨h5, t2, h6, h7, h8⟩ := ih' h1
    exact ⟨h5, t1 + t2, by omega, by omega, .seq h4 h8⟩
  | ite_true hc _ ih =>
    obtain ⟨h1, t1, h2, h3, h4⟩ := ih hs
    exact ⟨h1, 1 + t1, by omega, by omega, .iteTrue ((test_comparison _ _ _ _).trans
      (congrArg some hc)) h4⟩
  | ite_false hc _ ih =>
    obtain ⟨h1, t1, h2, h3, h4⟩ := ih hs
    exact ⟨h1, 1 + t1, by omega, by omega, .iteFalse ((test_comparison _ _ _ _).trans
      (congrArg some hc)) h4⟩
  | loop_false hc =>
    exact ⟨hs, 1, le_rfl, by omega, .loopFalse ((test_comparison _ _ _ _).trans
      (congrArg some hc))⟩
  | loop_true hc _ _ ih ih' =>
    obtain ⟨h1, t1, h2, h3, h4⟩ := ih hs
    obtain ⟨h5, t2, h6, h7, h8⟩ := ih' h1
    exact ⟨h5, 1 + t1 + t2, by omega, by omega, .loopTrue ((test_comparison _ _ _ _).trans
      (congrArg some hc)) h4 h8⟩
  | skip => exact ⟨hs, 0, le_rfl, by omega, .skip _⟩

/-- A program that ends as a structured program ends in the same store in the language of the
proofs, and takes there at least the same time and at most twice as long. -/
theorem exists_run_of_run {p : RAM.Stmt} {s : RAM.Store} {σ : Store ℕ ℕ} {t : ℕ}
    (h : Run cap B (program p) (store s) t σ) (hs : Respects B cap s) :
    ∃ s' t', store s' = σ ∧ t ≤ t' ∧ t' ≤ 2 * t ∧ RAM.Run B cap p s t' s' := by
  obtain ⟨P, hP⟩ : ∃ P, P = program p := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = store s := ⟨_, rfl⟩
  rw [← hP, ← hρ] at h
  induction h generalizing p s with
  | skip ρ =>
    cases p <;> cases hP
    exact ⟨s, 0, hρ.symm, le_rfl, le_rfl, .skip⟩
  | @instr i ρ ρ' h =>
    subst hρ
    cases p with
    | op x o a b =>
      cases hP
      rw [assign_op, Option.ite_none_right_eq_some] at h
      exact ⟨_, 1, Option.some.inj h.2, le_rfl, by omega, .op h.1.1 h.1.2⟩
    | load x r i =>
      cases hP
      rw [assign_load, Option.ite_none_right_eq_some] at h
      exact ⟨_, 2, Option.some.inj h.2, by omega, le_rfl, .load (Int.toNat_of_nonneg h.1.1.1).symm
        (by omega)⟩
    | store r i a =>
      cases hP
      rw [assign_store, Option.ite_none_right_eq_some] at h
      exact ⟨_, 2, Option.some.inj h.2, by omega, le_rfl, .store (Int.toNat_of_nonneg h.1.1.1).symm
        (by omega) h.1.2⟩
    | _ => cases hP
  | seq _ _ ih ih' =>
    cases p <;> cases hP
    obtain ⟨s1, t1, rfl, h1, h2, h3⟩ := ih hs rfl hρ
    obtain ⟨s2, t2, rfl, h4, h5, h6⟩ := ih' (exists_run h3 hs).1 rfl rfl
    exact ⟨s2, t1 + t2, rfl, by omega, by omega, .seq h3 h6⟩
  | iteTrue hc _ ih =>
    cases p <;> cases hP
    obtain ⟨s1, t1, rfl, h1, h2, h3⟩ := ih hs rfl hρ
    rw [hρ, test_comparison] at hc
    exact ⟨s1, t1 + 2, rfl, by omega, by omega, .ite_true (Option.some.inj hc) h3⟩
  | iteFalse hc _ ih =>
    cases p <;> cases hP
    obtain ⟨s1, t1, rfl, h1, h2, h3⟩ := ih hs rfl hρ
    rw [hρ, test_comparison] at hc
    exact ⟨s1, t1 + 1, rfl, by omega, by omega, .ite_false (Option.some.inj hc) h3⟩
  | loopFalse hc =>
    cases p <;> cases hP
    rw [hρ, test_comparison] at hc
    exact ⟨s, 1, hρ.symm, le_rfl, by omega, .loop_false (Option.some.inj hc)⟩
  | loopTrue hc _ _ ih ih' =>
    cases p <;> cases hP
    rw [hρ, test_comparison] at hc
    obtain ⟨s1, t1, rfl, h1, h2, h3⟩ := ih hs rfl hρ
    obtain ⟨s2, t2, rfl, h4, h5, h6⟩ := ih' (p := .loop _ _ _ _) (exists_run h3 hs).1 rfl rfl
    exact ⟨s2, t1 + t2 + 2, rfl, by omega, by omega, .loop_true (Option.some.inj hc) h3 h6⟩

theorem store_injective : Function.Injective store := fun s s' h => by
  cases s
  cases s'
  cases h
  rfl

/-- **The semantics agree.**  On a store whose arrays respect the bound, a program of the language
`RAM.Stmt` has the same results for `RAM.Run` and for `Published.Computability.WordRAM.Run`. -/
theorem exists_run_iff {p : RAM.Stmt} {s s' : RAM.Store} (hs : Respects B cap s) :
    (∃ t, RAM.Run B cap p s t s') ↔ ∃ t, Run cap B (program p) (store s) t (store s') := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨-, t', -, -, h'⟩ := exists_run h hs
    exact ⟨t', h'⟩
  · rintro ⟨t, h⟩
    obtain ⟨s'', t', h1, -, -, h2⟩ := exists_run_of_run h hs
    exact ⟨t', store_injective h1 ▸ h2⟩

end Published.Links.StructuredProgram
