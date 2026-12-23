import Canon.Lemmas.Subfactor.ADE.TableField

/-!
# Faster checks of tables

The checks of a table of values on closed walks, written with recursors, which the kernel
evaluates faster, and with sums over the neighbours of a vertex only. They imply the checks of the
table.

## Main results

* `FurtherTheorems.IndexFour.check_of_fastCheck`: a table that passes the faster checks passes the
  checks.
-/

open Subfactor.WalkTable

namespace FurtherTheorems.IndexFour

/-- The lookup in a tree, by the recursor. -/
noncomputable def fastFind (T : Tree) : ℕ → Option Coeffs :=
  Tree.rec (motive := fun _ => ℕ → Option Coeffs) (fun _ => none)
    (fun _ key val _ fl fr c =>
      bif Nat.beq c key then some val else bif Nat.blt c key then fl c else fr c) T

/-- The value of a code, by the recursor. -/
noncomputable def fastValue (n L : ℕ) (T : Tree) (sh : Coeffs → Coeffs) (s : ℕ) : ℕ → Coeffs :=
  Nat.rec (motive := fun _ => ℕ → Coeffs) (fun _ => 0)
    (fun s ih c => (fastFind T c).elim (ih (rotate n L c)) fun v => sh^[s + 1] v) s

/-- The three checks at the rotations of one key, by the recursor; the sums are over the neighbours
of a vertex. -/
noncomputable def fastCheck (n L : ℕ) (T : Tree) (sh : Coeffs → Coeffs) (adj : ℕ → ℕ → Bool)
    (s : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih c =>
      adj (c % n) (c / n % n) &&
      (fastValue n L T sh L (rotate n L c) == sh (fastValue n L T sh L c)) &&
      (c / n ^ (L - 1) % n != c / n % n ||
        (((List.range n).filter fun b => adj b (c / n % n)).map fun b =>
          fastValue n L T sh L (setFirst n c b)).sum == 0) &&
      ih (rotate n L c)) s

/-- The two lookups agree. -/
theorem find_eq (T : Tree) (c : ℕ) : T.find c = fastFind T c := by
  induction T with
  | nil => rfl
  | node l key val r hl hr =>
    change (if c = key then some val else if c < key then l.find c else r.find c) =
      bif Nat.beq c key then some val else bif Nat.blt c key then fastFind l c else fastFind r c
    rw [hl, hr]
    by_cases h : c = key
    · simp [h]
    · have h1 : Nat.beq c key = false :=
        Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
      rw [if_neg h, h1, cond_false]
      by_cases h2 : c < key
      · rw [if_pos h2, Nat.blt_eq.mpr h2, cond_true]
      · rw [if_neg h2, Bool.eq_false_iff.2 fun h' => h2 (Nat.blt_eq.mp h'), cond_false]

/-- The two values agree. -/
theorem value_eq (n L : ℕ) (T : Tree) (sh : Coeffs → Coeffs) (s c : ℕ) :
    value n L T sh s c = fastValue n L T sh s c := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    rw [value, find_eq]
    change _ = (fastFind T c).elim (fastValue n L T sh s (rotate n L c)) fun v => sh^[s + 1] v
    cases fastFind T c with
    | none => exact ih _
    | some v => rfl

variable {n L : ℕ} {T : Tree} {sh : Coeffs → Coeffs} {adj : ℕ → ℕ → Bool}

/-- A number with at most `L` digits is the code of a walk. -/
theorem exists_walk_of_lt (hn : 0 < n) : ∀ L c, c < n ^ L →
    ∃ w : List ℕ, w.length = L ∧ (∀ a ∈ w, a < n) ∧ code n w = c
  | 0, c, hc => ⟨[], rfl, by simp, by simpa [code, eq_comm] using hc⟩
  | L + 1, c, hc => by
    obtain ⟨w, hw, hwn, hcode⟩ := exists_walk_of_lt hn L (c / n)
      ((Nat.div_lt_iff_lt_mul hn).2 (by rwa [← pow_succ]))
    refine ⟨c % n :: w, by rw [List.length_cons, hw], fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact Nat.mod_lt _ hn
      · exact hwn a ha
    · rw [code, hcode, Nat.mod_add_div]

/-- Rotating a number with at most `L` digits `L` times gives it back. -/
theorem iterate_rotate_self [NeZero L] (hn : 0 < n) {c : ℕ} (hc : c < n ^ L) :
    (rotate n L)^[L] c = c := by
  obtain ⟨w, hw, hwn, rfl⟩ := exists_walk_of_lt hn L c hc
  let l : ZMod L → Fin n := fun j => ⟨w[j.val]'(by rw [hw]; exact ZMod.val_lt j),
    hwn _ (List.getElem_mem _)⟩
  have hl : digits l = w := by
    refine List.ext_getElem (by simp [digits, hw]) fun i h1 h2 => ?_
    have hi : i < L := hw ▸ h2
    simp [digits, l, Nat.mod_eq_of_lt hi]
  have h := code_iterate L l
  simp only [ZMod.natCast_self, add_zero] at h
  rwa [hl, eq_comm] at h

/-- The faster checks contain the one of the edges. -/
theorem adj_of_fastCheck : ∀ s c, fastCheck n L T sh adj s c = true → ∀ i < s,
    adj ((rotate n L)^[i] c % n) ((rotate n L)^[i] c / n % n) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | s + 1, c, h, i, hi => by
    change (adj (c % n) (c / n % n) && _ && _ && fastCheck n L T sh adj s (rotate n L c)) = true at h
    simp only [Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1.1.1
    · rw [Function.iterate_succ_apply]
      exact adj_of_fastCheck s _ h.2 i (by omega)

/-- A code with another first digit. -/
theorem setFirst_lt [NeZero L] {c b : ℕ} (hc : c < n ^ L) (hb : b < n) :
    setFirst n c b < n ^ L ∧ setFirst n c b % n = b ∧ setFirst n c b / n = c / n := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, (Nat.succ_pred (NeZero.ne L)).symm⟩
  have hn : 0 < n := by omega
  have h : c / n < n ^ M := (Nat.div_lt_iff_lt_mul hn).2 (by rwa [← pow_succ])
  refine ⟨?_, by rw [setFirst, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],
    by rw [setFirst, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, zero_add]⟩
  calc setFirst n c b < n + n * (c / n) := Nat.add_lt_add_right hb _
    _ = n * (c / n + 1) := by ring
    _ ≤ n * n ^ M := Nat.mul_le_mul_left _ h
    _ = n ^ (M + 1) := (pow_succ' n M).symm

/-- A rotated code. -/
theorem rotate_lt [NeZero L] (hn : 0 < n) {c : ℕ} (hc : c < n ^ L) : rotate n L c < n ^ L := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, (Nat.succ_pred (NeZero.ne L)).symm⟩
  have h : c / n < n ^ M := (Nat.div_lt_iff_lt_mul hn).2 (by rwa [← pow_succ])
  calc rotate n (M + 1) c < n ^ M + c % n * n ^ M := Nat.add_lt_add_right h _
    _ = (c % n + 1) * n ^ M := by ring
    _ ≤ n * n ^ M := Nat.mul_le_mul_right _ (Nat.mod_lt c hn)
    _ = n ^ (M + 1) := (pow_succ' n M).symm

/-- Terms that vanish may be left out of a sum over a list. -/
theorem sum_map_filter {f : ℕ → Coeffs} {p : ℕ → Bool} : ∀ l : List ℕ,
    (∀ b ∈ l, p b = false → f b = 0) → ((l.filter p).map f).sum = (l.map f).sum
  | [], _ => rfl
  | b :: l, h => by
    have ih := sum_map_filter l fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hb : p b with
    | false => rw [List.filter_cons_of_neg (by simp [hb]), ih, List.map_cons, List.sum_cons,
        h b (List.mem_cons_self ..) hb, zero_add]
    | true => rw [List.filter_cons_of_pos hb, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih]

/-- **The faster checks imply the checks.** -/
theorem check_of_fastCheck [NeZero L]
    (h : (T.keys.all fun c => Nat.blt c (n ^ L) && fastCheck n L T sh adj L c) = true) :
    ∀ c ∈ T.keys, check n L T sh adj L c = true := by
  have hkey : ∀ c ∈ T.keys, c < n ^ L ∧ fastCheck n L T sh adj L c = true := fun c hc => by
    have := List.all_eq_true.1 h c hc
    rwa [Bool.and_eq_true, Nat.blt_eq] at this
  -- a code with a value is a closed walk
  have hwalk : 0 < n → ∀ c < n ^ L, value n L T sh L c ≠ 0 → adj (c % n) (c / n % n) = true := by
    intro hn c hc hv
    obtain ⟨i, hi, hk⟩ := exists_of_value_ne_zero L c hv
    have h2 := adj_of_fastCheck L _ (hkey _ hk).2
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact h2 0 hi
    · have h3 := h2 (L - i) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, iterate_rotate_self hn hc] at h3
  have key : ∀ s c, c < n ^ L → fastCheck n L T sh adj s c = true →
      check n L T sh adj s c = true := by
    intro s
    induction s with
    | zero => exact fun _ _ _ => rfl
    | succ s ih =>
      intro c hc h
      change (adj (c % n) (c / n % n) &&
        (fastValue n L T sh L (rotate n L c) == sh (fastValue n L T sh L c)) &&
        (c / n ^ (L - 1) % n != c / n % n ||
          (((List.range n).filter fun b => adj b (c / n % n)).map fun b =>
            fastValue n L T sh L (setFirst n c b)).sum == 0) &&
        fastCheck n L T sh adj s (rotate n L c)) = true at h
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [zero_pow (NeZero.ne L)] at hc
          exact absurd hc (Nat.not_lt_zero c)
        · exact hn
      simp only [← value_eq] at h
      rw [sum_map_filter (List.range n) fun b hb hadj => by
        by_contra hv
        have hb' := List.mem_range.1 hb
        obtain ⟨h1, h2, h3⟩ := setFirst_lt hc hb'
        have h4 := hwalk hn _ h1 hv
        rw [h2, h3, hadj] at h4
        exact Bool.false_ne_true h4] at h
      rw [check]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ (rotate_lt hn hc) h.2⟩
  exact fun c hc => key L c (hkey c hc).1 (hkey c hc).2

end FurtherTheorems.IndexFour
