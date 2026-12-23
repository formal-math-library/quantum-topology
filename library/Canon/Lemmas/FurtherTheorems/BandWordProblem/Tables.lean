import Canon.Lemmas.FurtherTheorems.BandWordProblem.Program
import Canon.Lemmas.RAM.WordProgram.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The loops of the program that write tables

Specifications of the pieces of `Canon.Lemmas.FurtherTheorems.BandWordProblem.Program` that run
through all strands once and write a table: what they leave in the arrays, what they change, and a
bound for their running time.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram

variable {n B K : ℕ}

/-- The state after one of two assignments to the same variable. -/
theorem ite_setVar_setVar (c : Prop) [Decidable c] (s : Store) (x : ℕ) (v w : ℤ) :
    (if c then s.setVar x v else s.setVar x w) = s.setVar x (if c then v else w) := by
  split_ifs <;> rfl

/-- The value of a constant. -/
theorem eval_const (s : Store) (c : ℤ) : (Atom.const c).eval s = c := rfl

/-- The value of a variable. -/
theorem eval_var (s : Store) (v : ℕ) : (Atom.var v).eval s = s.var v := rfl

/-- The array `r` of the state `s` holds the table of the function `f` from the place `o` on. -/
def HoldsTable (s : Store) (r o : ℕ) (f : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, s.arr r (o + i) = ((f i : ℕ) : ℤ)

/-- An array outside a frame holds the same tables before and after. -/
theorem HoldsTable.of_frame {vs rs : List ℕ} {s s' : Store} {r o : ℕ} {f : Fin n → Fin n}
    (h : HoldsTable s r o f) (hf : Frame vs rs s s') (hr : r ∉ rs) : HoldsTable s' r o f :=
  fun i => by rw [hf.2 r hr, h i]

/-- The rule for `forStrands`: the property `Inv i` of the state before the round `i` is handed on
by the body, which has no loops and changes neither the counter nor the number `n`. -/
theorem runs_forStrands {cap : ℕ → ℕ} {body : Stmt} {s : Store} (hn : s.var 0 = n) (hB : n ≤ B)
    (Inv : ℕ → Store → Prop) (h0 : Inv 0 (s.setVar 12 0))
    (hbody : ∀ (i : Fin n) (s' : Store), s'.var 0 = n → s'.var 12 = ((i : ℕ) : ℤ) → Inv i s' →
      body.ok B cap s' ∧ (body.post s').var 0 = n ∧ (body.post s').var 12 = ((i : ℕ) : ℤ) ∧
        Inv (i + 1) ((body.post s').setVar 12 ((i : ℕ) + 1))) :
    Runs B cap (forStrands body) s (n * (body.maxCost + 3) + 2) (Inv n) := by
  unfold forStrands
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 12 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (n * (body.maxCost + 1 + 2) + 1)) (by ring_nf; omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine (Runs.loop (fun i s' => s'.var 0 = n ∧ s'.var 12 = i ∧ Inv i s') n (body.maxCost + 1)
    ?_ ?_ ?_).weaken le_rfl fun s' h => h.2.2
  · rintro i hi s' ⟨hn', h12, hInv⟩
    obtain ⟨hok, h0', h12', hInv'⟩ := hbody ⟨i, hi⟩ s' hn' h12 hInv
    refine ⟨by simp [Cmp.eval, Atom.eval, h12, hn', hi], ?_⟩
    refine Runs.seq (Q := fun s₁ => s₁ = body.post s') (Runs.of_ok _ hok rfl) ?_
    rintro s₁ rfl
    refine Runs.of_ok _ ?_ ?_
    · simp only [Stmt.ok, Op.defined, Op.eval, Atom.eval, h12']
      exact ⟨trivial, by omega⟩
    · simp only [Stmt.post, Op.eval, Atom.eval, h12']
      exact ⟨by simpa using h0', by simp, hInv'⟩
  · rintro s' ⟨hn', h12, -⟩
    simp [Cmp.eval, Atom.eval, h12, hn']
  · exact ⟨by simpa using hn, by simp, h0⟩

/-- `complementTable` writes the table of `f ∘ c` to the array `6`, for the table `f` in the array
`2` and the cyclic predecessor `c`, within `11 * n + 2` instructions. -/
theorem complementTable_spec (hK : n ≤ K) (hB : n ≤ B) {s : Store} {f c : Fin n → Fin n}
    (hn : s.var 0 = n) (h2 : HoldsTable s 2 0 f)
    (hc : ∀ i, (c i : ℕ) = if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1) :
    Runs B (fun _ => K) complementTable s (11 * n + 2) fun s' =>
      HoldsTable s' 6 0 (f ∘ c) ∧ Frame [12, 13, 14] [6] s s' := by
  refine (runs_forStrands hn hB (fun i s' => (∀ j : Fin n, (j : ℕ) < i →
    s'.arr 6 j = ((f (c j) : ℕ) : ℤ)) ∧ Frame [12, 13, 14] [6] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨h6, hfr⟩
    have h2' : s'.arr 2 (c i) = ((f (c i) : ℕ) : ℤ) := by
      have := h2 (c i)
      rw [zero_add] at this
      rw [hfr.2 2 (by decide), this]
    have hf := (f (c i)).isLt
    have hi := i.isLt
    have hci := hc i
    have e : ((if ((i : ℕ) : ℤ) = 0 then (n : ℤ) else (i : ℕ)) - 1).toNat = c i := by
      split_ifs at hci ⊢ <;> omega
    have e' : (0 : ℤ) ≤ (if ((i : ℕ) : ℤ) = 0 then (n : ℤ) else (i : ℕ)) - 1 := by
      split_ifs at hci ⊢ <;> omega
    simp only [Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval,
      Cmp.eval, eval_const, eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr,
      Store.setArr_var, ite_setVar_setVar, Nat.reduceEqDiff, ↓reduceIte, h0, h12, h2', add_zero,
      decide_eq_true_eq, Int.toNat_natCast, e]
    refine ⟨?_, trivial, trivial, fun j hj => ?_, ?_⟩
    · and_intros
      · split_ifs <;> exact ⟨trivial, by omega⟩
      all_goals first | trivial | omega
    · by_cases hji : j = i
      · subst hji
        simp
      · have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        simp only [this, and_false, ↓reduceIte]
        exact h6 j (by omega)
    · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by decide) _ _)
  · change n * (8 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h6, hfr⟩
    exact ⟨fun i => by rw [zero_add, h6 i i.isLt]; rfl, hfr⟩

/-- `labelCycles r r' o` writes the least elements of the cycles of the permutation `π` to the array
`r'`, for the table of `π` that the array `r` holds from the place `base` on, within `12 * n + 2`
instructions. -/
theorem labelCycles_spec (hB : n ≤ B) {s : Store} {r r' base : ℕ} {o : Atom}
    {π : Equiv.Perm (Fin n)} {lab : Fin n → Fin n} (hn : s.var 0 = n) (hrr : r' ≠ r)
    (ho : ∀ s' : Store, s'.var 11 = s.var 11 → o.eval s' = base) (hr : HoldsTable s r base π)
    (hlab : ∀ i, lab i = if π i < i then lab (π i) else i) (hK : base + n ≤ K)
    (hBK : base + n ≤ B) :
    Runs B (fun _ => K) (labelCycles r r' o) s (12 * n + 2) fun s' =>
      HoldsTable s' r' 0 lab ∧ Frame [12, 13, 14] [r'] s s' := by
  refine (runs_forStrands hn hB (fun i s' => (∀ j : Fin n, (j : ℕ) < i →
    s'.arr r' j = ((lab j : ℕ) : ℤ)) ∧ Frame [12, 13, 14] [r'] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨h6, hfr⟩
    have hr2 : s'.arr r (base + i) = ((π i : ℕ) : ℤ) := by
      rw [hfr.2 r (by simpa using hrr.symm), hr i]
    have ho' : ∀ s'' : Store, s''.var 11 = s'.var 11 → o.eval s'' = base := fun s'' h =>
      ho s'' (h.trans (hfr.1 11 (by decide)))
    have hi := i.isLt
    have hli := (lab i).isLt
    have hπi := (π i).isLt
    have e : (((i : ℕ) : ℤ) + (base : ℤ)).toNat = base + i := by omega
    have hl := hlab i
    by_cases hlt : π i < i
    · rw [if_pos hlt] at hl
      have hlt' : (π i : ℕ) < i := hlt
      have h6' := h6 (π i) hlt
      rw [← hl] at h6'
      simp only [Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval,
        Cmp.eval, eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr,
        Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h0, h12, ho' s' rfl, e, hr2,
        decide_eq_true_eq, Int.toNat_natCast, Nat.cast_lt, hlt', h6']
      refine ⟨?_, trivial, trivial, fun j hj => ?_, ?_⟩
      · and_intros
        all_goals first | trivial | omega
      · by_cases hji : j = i
        · subst hji
          simp
        · have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
          simp only [this, and_false, ↓reduceIte]
          exact h6 j (by omega)
      · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
          refine Frame.setArr ?_ (by simp) _ _)
    · rw [if_neg hlt] at hl
      have hlt' : ¬ (π i : ℕ) < i := hlt
      simp only [Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval,
        eval_const, eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr,
        Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h0, h12, add_zero, ho' s' rfl, e, hr2,
        decide_eq_true_eq, Int.toNat_natCast, Nat.cast_lt, hlt']
      refine ⟨?_, trivial, trivial, fun j hj => ?_, ?_⟩
      · and_intros
        all_goals first | trivial | omega
      · by_cases hji : j = i
        · subst hji
          simp [hl]
        · have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
          simp only [this, and_false, ↓reduceIte]
          exact h6 j (by omega)
      · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
          refine Frame.setArr ?_ (by simp) _ _)
  · change n * (9 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h6, hfr⟩
    exact ⟨fun i => by rw [zero_add, h6 i i.isLt], hfr⟩

/-- `scatter r r' o` writes the table of `(ρ * π)⁻¹` to the array `r'`, for the table of `π` that
the array `r` holds from the place `base` on and the table of `ρ` in the array `5`, within
`10 * n + 2` instructions. -/
theorem scatter_spec (hB : n ≤ B) {s : Store} {r r' base : ℕ} {o : Atom}
    {π ρ : Equiv.Perm (Fin n)} (hn : s.var 0 = n) (hrr : r' ≠ r) (h5r : r' ≠ 5)
    (ho : ∀ s' : Store, s'.var 11 = s.var 11 → o.eval s' = base) (hr : HoldsTable s r base π)
    (h5 : HoldsTable s 5 0 ρ) (hK : base + n ≤ K) (hBK : base + n ≤ B) :
    Runs B (fun _ => K) (scatter r r' o) s (10 * n + 2) fun s' =>
      HoldsTable s' r' 0 ((ρ * π)⁻¹ : Equiv.Perm (Fin n)) ∧ Frame [12, 13, 14] [r'] s s' := by
  refine (runs_forStrands hn hB (fun i s' => (∀ j : Fin n, (j : ℕ) < i →
    s'.arr r' (ρ (π j)) = ((j : ℕ) : ℤ)) ∧ Frame [12, 13, 14] [r'] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨h6, hfr⟩
    have hr2 : s'.arr r (base + i) = ((π i : ℕ) : ℤ) := by
      rw [hfr.2 r (by simpa using hrr.symm), hr i]
    have h5' : s'.arr 5 (π i) = ((ρ (π i) : ℕ) : ℤ) := by
      have := h5 (π i)
      rw [zero_add] at this
      rw [hfr.2 5 (by simpa using h5r.symm), this]
    have ho' : ∀ s'' : Store, s''.var 11 = s'.var 11 → o.eval s'' = base := fun s'' h =>
      ho s'' (h.trans (hfr.1 11 (by decide)))
    have hi := i.isLt
    have hπi := (π i).isLt
    have hρi := (ρ (π i)).isLt
    have e : (((i : ℕ) : ℤ) + (base : ℤ)).toNat = base + i := by omega
    simp only [Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval,
      eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr,
      Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h0, h12, ho' s' rfl, e, hr2,
      Int.toNat_natCast, h5']
    refine ⟨?_, trivial, trivial, fun j hj => ?_, ?_⟩
    · and_intros
      all_goals first | trivial | omega
    · by_cases hji : j = i
      · subst hji
        simp
      · have h1 : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        have h2 : ((ρ (π j) : Fin n) : ℕ) ≠ ρ (π i) := fun h =>
          hji (π.injective (ρ.injective (Fin.ext h)))
        simp only [h2, and_false, ↓reduceIte]
        exact h6 j (by omega)
    · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by simp) _ _)
  · change n * (7 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h6, hfr⟩
    refine ⟨fun i => ?_, hfr⟩
    have e : ρ (π ((ρ * π)⁻¹ i)) = i := Equiv.apply_symm_apply (ρ * π) i
    have := h6 ((ρ * π)⁻¹ i) (Fin.isLt _)
    rwa [e, ← zero_add (i : ℕ)] at this

/-- `storeFactor` copies the table of `f` in the array `6` to the array `1` from the place `base`
in the variable `11` on, within `8 * n + 2` instructions. -/
theorem storeFactor_spec (hB : n ≤ B) {s : Store} {base : ℕ} {f : Fin n → Fin n}
    (hn : s.var 0 = n) (h11 : s.var 11 = base) (h6 : HoldsTable s 6 0 f) (hK : base + n ≤ K)
    (hBK : base + n ≤ B) :
    Runs B (fun _ => K) storeFactor s (8 * n + 2) fun s' =>
      HoldsTable s' 1 base f ∧ (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
        Frame [12, 13, 14] [1] s s' := by
  refine (runs_forStrands hn hB (fun i s' => (∀ j : Fin n, (j : ℕ) < i →
    s'.arr 1 (base + j) = ((f j : ℕ) : ℤ)) ∧
      (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
        Frame [12, 13, 14] [1] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl,
      (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨h1, hout, hfr⟩
    have h6' : s'.arr 6 i = ((f i : ℕ) : ℤ) := by
      have := h6 i
      rw [zero_add] at this
      rw [hfr.2 6 (by decide), this]
    have h11' : s'.var 11 = base := (hfr.1 11 (by decide)).trans h11
    have hi := i.isLt
    have hfi := (f i).isLt
    have e : ((base : ℤ) + ((i : ℕ) : ℤ)).toNat = base + i := by omega
    simp only [Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval,
      eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr,
      Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h0, h12, h11', e, h6', Int.toNat_natCast]
    refine ⟨?_, trivial, trivial, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · and_intros
      all_goals first | trivial | omega
    · by_cases hji : j = i
      · subst hji
        simp
      · have h2 : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        have h3 : base + (j : ℕ) ≠ base + i := by omega
        simp only [h3, and_false, ↓reduceIte]
        exact h1 j (by omega)
    · have h3 : j ≠ base + i := by omega
      simp only [h3, and_false, ↓reduceIte]
      exact hout j hj
    · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by simp) _ _)
  · change n * (5 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h1, hout, hfr⟩
    exact ⟨fun i => h1 i i.isLt, hout, hfr⟩

/-- `appendFactor` writes the table of `π⁻¹` to the array `1` from the place `base` in the variable
`11` on, for the table of `π` in the array `2`, within `8 * n + 2` instructions. -/
theorem appendFactor_spec (hB : n ≤ B) {s : Store} {base : ℕ} {π : Equiv.Perm (Fin n)}
    (hn : s.var 0 = n) (h11 : s.var 11 = base) (h2 : HoldsTable s 2 0 π) (hK : base + n ≤ K)
    (hBK : base + n ≤ B) :
    Runs B (fun _ => K) appendFactor s (8 * n + 2) fun s' =>
      HoldsTable s' 1 base (π⁻¹ : Equiv.Perm (Fin n)) ∧
        (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
          Frame [12, 13, 14] [1] s s' := by
  refine (runs_forStrands hn hB (fun i s' => (∀ j : Fin n, (j : ℕ) < i →
    s'.arr 1 (base + π j) = ((j : ℕ) : ℤ)) ∧
      (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
        Frame [12, 13, 14] [1] s s') ?_ ?_).weaken ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl,
      (Frame.refl _ _ s).setVar (by decide) _⟩
  · rintro i s' h0 h12 ⟨h1, hout, hfr⟩
    have h2' : s'.arr 2 i = ((π i : ℕ) : ℤ) := by
      have := h2 i
      rw [zero_add] at this
      rw [hfr.2 2 (by decide), this]
    have h11' : s'.var 11 = base := (hfr.1 11 (by decide)).trans h11
    have hi := i.isLt
    have hfi := (π i).isLt
    have e : ((base : ℤ) + ((π i : ℕ) : ℤ)).toNat = base + π i := by omega
    simp only [Stmt.block, Stmt.ok, Stmt.post, Op.defined, Op.eval,
      eval_var, Store.setVar_var_ite, Store.setArr_arr_ite, Store.setVar_arr,
      Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h0, h12, h11', e, h2', Int.toNat_natCast]
    refine ⟨?_, trivial, trivial, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · and_intros
      all_goals first | trivial | omega
    · by_cases hji : j = i
      · subst hji
        simp
      · have h2 : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        have h3 : ((π j : Fin n) : ℕ) ≠ π i := fun h => hji (π.injective (Fin.ext h))
        have h4 : base + (π j : ℕ) ≠ base + π i := by omega
        simp only [h4, and_false, ↓reduceIte]
        exact h1 j (by omega)
    · have h3 : j ≠ base + π i := by omega
      simp only [h3, and_false, ↓reduceIte]
      exact hout j hj
    · repeat (first | exact hfr | refine Frame.setVar ?_ (by decide) _ |
        refine Frame.setArr ?_ (by simp) _ _)
  · change n * (5 + 3) + 2 ≤ _
    omega
  · rintro s' ⟨h1, hout, hfr⟩
    refine ⟨fun i => ?_, hout, hfr⟩
    have e : π (π⁻¹ i) = i := Equiv.apply_symm_apply π i
    have := h1 (π⁻¹ i) (Fin.isLt _)
    rwa [e] at this

end FurtherTheorems.BandWordProblem
