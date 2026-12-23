/-
A contraction of the knight-move part of the last stage of a scan.
-/
import Canon.Lemmas.FurtherTheory.LeeScanPages

/-!
# A contraction of the knight-move part of a last stage

The part of the differential of a last stage that raises the degree by `4` is an integer matrix.
A contraction of it away from a list of generators is checked on the rows of the stage; then every
position is spanned by the listed generators there on the pages of index above `4`, and no listed
generator is a boundary up to the index `8`.

* `FurtherTheory.contracts`: the check.
* `FurtherTheory.spannedBy_of_contracts`: what it gives at a position.
* `FurtherTheory.not_boundary_of_contracts`: a listed generator is no boundary.
-/

noncomputable section

namespace FurtherTheory

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle Diagram Finset

/-- The height, the degree and the numbers of the entries of a generator. -/
abbrev Row : Type := ℕ × ℤ × List (ℕ × ℤ)

/-- The rows of a stage. -/
def stageRows (T : Stage) : List Row :=
  (List.range T.size).map fun g =>
    ((T.gen g).height, (T.gen g).deg, (T.gen g).out.map fun e => (e.1, numberOf e.2))

/-- A row by number. -/
def rowAt (R : List Row) (g : ℕ) : Row := R.getD g (0, 0, [])

/-- The sum of the numbers at one index. -/
def pickSum (l : List (ℕ × ℤ)) (i : ℕ) : ℤ :=
  (l.map fun e => if e.1 = i then e.2 else 0).sum

/-- The entries of a generator that raise the degree by `4`. -/
def fourOut (R : List Row) (g : ℕ) : List (ℕ × ℤ) :=
  (rowAt R g).2.2.filter fun e => decide ((rowAt R e.1).2.1 = (rowAt R g).2.1 + 4)

/-- The check that entries raise the degree by `4`, into no listed generator, or by at least `8`,
and that `s` contracts the first part away from the listed generators, with the factor `C`. -/
def contracts (R : List Row) (s : List (List (ℕ × ℤ))) (lines : List ℕ) (C : ℤ) : Bool :=
  !(decide (C = 0)) && (List.range R.length).all fun g =>
    ((rowAt R g).2.2.all fun e => decide (e.2 = 0) || (decide (e.1 < R.length) &&
      ((decide ((rowAt R e.1).2.1 = (rowAt R g).2.1 + 4) && !lines.contains e.1) ||
        decide ((rowAt R g).2.1 + 8 ≤ (rowAt R e.1).2.1)))) &&
    ((s.getD g []).all fun e => decide (e.1 < R.length) &&
      decide ((rowAt R e.1).1 + 1 = (rowAt R g).1) &&
      decide ((rowAt R e.1).2.1 + 4 = (rowAt R g).2.1)) &&
    (List.range R.length).all fun i =>
      !(decide ((rowAt R i).1 = (rowAt R g).1) && decide ((rowAt R i).2.1 = (rowAt R g).2.1)) ||
        ((!(lines.contains g && lines.contains i) || decide (g = i)) &&
          decide (((fourOut R g).map fun e => e.2 * pickSum (s.getD e.1 []) i).sum +
              ((s.getD g []).map fun e => e.2 * pickSum (fourOut R e.1) i).sum =
            if g = i ∧ lines.contains g = false then C else 0))

/-- A sum against the sums at each index is a sum over the list. -/
theorem sum_pickSum_mul {n : ℕ} (f : ℕ → ℤ) : ∀ {l : List (ℕ × ℤ)},
    (∀ e ∈ l, e.2 ≠ 0 → e.1 < n) →
      ∑ j ∈ range n, pickSum l j * f j = (l.map fun e => e.2 * f e.1).sum := by
  intro l
  induction l with
  | nil => simp [pickSum]
  | cons e l ih =>
    intro hl
    rw [List.forall_mem_cons] at hl
    have h1 : ∀ j, pickSum (e :: l) j = (if e.1 = j then e.2 else 0) + pickSum l j := fun j => rfl
    simp only [h1, add_mul, sum_add_distrib, ih hl.2, List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single e.1 (fun j _ hne => by rw [if_neg (Ne.symm hne), zero_mul])
      fun hne => by
        by_contra h0
        rw [if_pos rfl, mul_eq_zero, not_or] at h0
        exact hne (Finset.mem_range.2 (hl.1 h0.1)), if_pos rfl]

/-- A nonzero sum at an index has a term. -/
theorem exists_of_pickSum_ne_zero {l : List (ℕ × ℤ)} {i : ℕ} (h : pickSum l i ≠ 0) :
    ∃ e ∈ l, e.1 = i ∧ e.2 ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  split_ifs at hx0 with hei
  · exact ⟨e, he, hei, hx0⟩
  · exact absurd rfl hx0

/-- The sum at an index of the entries of one degree. -/
theorem pickSum_filter (P : ℕ → Prop) [DecidablePred P] (l : List (ℕ × ℤ)) (i : ℕ) :
    pickSum (l.filter fun e => decide (P e.1)) i = if P i then pickSum l i else 0 := by
  induction l with
  | nil => simp [pickSum]
  | cons e l ih =>
    have h1 : ∀ l', pickSum (e :: l') i = (if e.1 = i then e.2 else 0) + pickSum l' i :=
      fun l' => rfl
    by_cases hP : P e.1
    · rw [List.filter_cons_of_pos (by simpa using hP), h1, ih, h1]
      by_cases hi : e.1 = i
      · subst hi
        simp [hP]
      · simp [hi]
    · rw [List.filter_cons_of_neg (by simpa using hP), ih, h1]
      by_cases hi : e.1 = i
      · subst hi
        simp [hP]
      · simp [hi]

variable {T : Stage} {s : List (List (ℕ × ℤ))} {lines : List ℕ} {C : ℤ}

/-- The rows carry height, degree and entries. -/
theorem rowAt_stageRows {g : ℕ} (hg : g < T.size) :
    rowAt (stageRows T) g =
      ((T.gen g).height, (T.gen g).deg, (T.gen g).out.map fun e => (e.1, numberOf e.2)) := by
  simp [rowAt, stageRows, hg]

/-- The number of rows is the number of generators. -/
theorem length_stageRows : (stageRows T).length = T.size := by simp [stageRows]

/-- The number of the entries to a generator, from a row. -/
theorem pickSum_row {g : ℕ} (hg : g < T.size) (j : ℕ) :
    pickSum (rowAt (stageRows T) g).2.2 j = T.entryNumber g j := by
  rw [rowAt_stageRows hg, Stage.entryNumber, pickSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  show (if e.1 = j then numberOf e.2 else 0) = _
  cases hb : Nat.beq e.1 j
  · rw [if_neg (Nat.ne_of_beq_eq_false hb)]
  · rw [if_pos (Nat.eq_of_beq_eq_true hb)]

/-- What the check says. -/
theorem of_contracts (hc : contracts (stageRows T) s lines C = true) :
    C ≠ 0 ∧
    (∀ g < T.size, ∀ j, T.entryNumber g j ≠ 0 → j < T.size ∧
      (((T.gen j).deg = (T.gen g).deg + 4 ∧ j ∉ lines) ∨ (T.gen g).deg + 8 ≤ (T.gen j).deg)) ∧
    (∀ g < T.size, ∀ e ∈ s.getD g [], e.1 < T.size ∧
      (T.gen e.1).height + 1 = (T.gen g).height ∧ (T.gen e.1).deg + 4 = (T.gen g).deg) ∧
    ∀ g < T.size, ∀ i < T.size, (T.gen i).height = (T.gen g).height →
      (T.gen i).deg = (T.gen g).deg → (g ∈ lines → i ∈ lines → g = i) ∧
      ((∑ j ∈ range T.size, (if (T.gen j).deg = (T.gen g).deg + 4 then T.entryNumber g j else 0) *
          pickSum (s.getD j []) i) +
        ∑ k ∈ range T.size, pickSum (s.getD g []) k *
          (if (T.gen i).deg = (T.gen k).deg + 4 then T.entryNumber k i else 0) =
        if g = i ∧ g ∉ lines then C else 0) := by
  simp only [contracts, length_stageRows, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, Bool.and_eq_false_iff] at hc
  obtain ⟨hC, hg'⟩ := hc
  have hout : ∀ g < T.size, ∀ j, T.entryNumber g j ≠ 0 → j < T.size ∧
      (((T.gen j).deg = (T.gen g).deg + 4 ∧ j ∉ lines) ∨
        (T.gen g).deg + 8 ≤ (T.gen j).deg) := by
    intro g hg j hj
    rw [← pickSum_row hg] at hj
    obtain ⟨e, he, rfl, he0⟩ := exists_of_pickSum_ne_zero hj
    obtain ⟨he1, hdeg⟩ := ((hg' g hg).1.1 e he).resolve_left he0
    rw [rowAt_stageRows hg, rowAt_stageRows he1] at hdeg
    exact ⟨he1, hdeg⟩
  have hs : ∀ g < T.size, ∀ e ∈ s.getD g [], e.1 < T.size ∧
      (T.gen e.1).height + 1 = (T.gen g).height ∧ (T.gen e.1).deg + 4 = (T.gen g).deg := by
    intro g hg e he
    obtain ⟨⟨he1, hh⟩, hd⟩ := (hg' g hg).1.2 e he
    rw [rowAt_stageRows hg, rowAt_stageRows he1] at hh hd
    exact ⟨he1, hh, hd⟩
  have hfour : ∀ g < T.size, ∀ j < T.size, pickSum (fourOut (stageRows T) g) j =
      if (T.gen j).deg = (T.gen g).deg + 4 then T.entryNumber g j else 0 := by
    intro g hg j hj
    rw [fourOut, pickSum_filter (fun t => (rowAt (stageRows T) t).2.1 =
      (rowAt (stageRows T) g).2.1 + 4), pickSum_row hg, rowAt_stageRows hg, rowAt_stageRows hj]
  refine ⟨hC, hout, hs, fun g hg i hi hh hd => ?_⟩
  have hgi := ((hg' g hg).2 i hi).resolve_left (by
    rw [rowAt_stageRows hg, rowAt_stageRows hi]
    simp [hh, hd])
  refine ⟨fun h1 h2 => hgi.1.resolve_left (by simp [h1, h2]), ?_⟩
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_)
    (hgi.2.trans (by simp only))
  · rw [← sum_pickSum_mul (n := T.size) (fun t => pickSum (s.getD t []) i) fun e he he0 => ?_]
    · exact sum_congr rfl fun j hj => by rw [hfour g hg j (Finset.mem_range.1 hj)]
    · exact ((hg' g hg).1.1 e (List.mem_of_mem_filter he)).resolve_left he0 |>.1
  · rw [← sum_pickSum_mul (n := T.size) (fun t => pickSum (fourOut (stageRows T) t) i)
      fun e he _ => (hs g hg e he).1]
    exact sum_congr rfl fun k hk => by rw [hfour k (Finset.mem_range.1 hk) i hi]

variable {N n : ℕ} [NeZero N] {π : (ℕ → Bool) → Equiv.Perm (Fin N)} {t₀ : List (ℕ × ℕ)}

omit [NeZero N] in
/-- The value at a generator of a sum of multiples of generators. -/
theorem valueAt_sum_smul_basisChain (c : ℕ → ℂ) (m i : ℕ) :
    valueAt (∑ k ∈ range m, c k • basisChain N k) i = if i < m then c i else 0 := by
  simp only [valueAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ k, basisChain N k i (fun _ => false) (allFalse N) = if i = k then 1 else 0 :=
    fun k => valueAt_basisChain k i
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]

/-- **A position is spanned by the listed generators there.** -/
theorem spannedBy_of_contracts (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    (hT : IsFiltered (T.diff (N := N) n) (T.complex n π))
    (hc : contracts (stageRows T) s lines C = true) {h p r : ℤ} (hr : 5 ≤ r) {v : Chain N}
    (hv : v ∈ T.complex n π h p)
    (hval : ∀ i < T.size, ((T.gen i).height : ℤ) = h → (T.gen i).deg = p →
      valueAt v i = if i ∈ lines then 1 else 0) :
    SpannedBy (T.diff (N := N) n) (T.complex n π) h p r v := by
  classical
  obtain ⟨hC, hout, hs, hid⟩ := of_contracts hc
  obtain ⟨-, hdelta, -, -, -⟩ := Stage.of_lastOK hπ hlast
  have hδ : (T.delta : ℂ) ≠ 0 := Int.cast_ne_zero.2 hdelta
  have hC' : (C : ℂ) ≠ 0 := Int.cast_ne_zero.2 hC
  intro z hz hdz
  have hsupp : ∀ g, valueAt z g ≠ 0 →
      g < T.size ∧ ((T.gen g).height : ℤ) = h ∧ p ≤ (T.gen g).deg := fun g hg => by
    obtain ⟨h1, -, -, h4, h5⟩ := (Stage.mem_complex_last hπ hlast).1 hz g _ _ hg
    exact ⟨h1, h4, h5⟩
  -- the values in the position
  set a : ℕ → ℂ := fun g =>
    if ((T.gen g).height : ℤ) = h ∧ (T.gen g).deg = p then valueAt z g else 0 with ha
  set E : ℕ → ℕ → ℤ := fun g j =>
    if (T.gen j).deg = (T.gen g).deg + 4 then T.entryNumber g j else 0 with hE
  have ha0 : ∀ g, a g ≠ 0 → ((T.gen g).height : ℤ) = h ∧ (T.gen g).deg = p := fun g hg => by
    by_contra hne
    exact hg (if_neg hne)
  have hcycle : ∀ j, ∑ g ∈ range T.size, (E g j : ℂ) * a g = 0 := by
    intro j
    by_cases hj : (T.gen j).deg = p + 4
    · have h0 := Stage.valueAt_eq_zero hπ hlast hdz (g := j) (by omega)
      rw [Stage.valueAt_diff hπ hlast, mul_eq_zero, inv_eq_zero] at h0
      refine Eq.trans (sum_congr rfl fun g hg => ?_) (h0.resolve_left hδ)
      by_cases hz0 : valueAt z g = 0
      · simp [ha, hz0]
      obtain ⟨-, h2, h3⟩ := hsupp g hz0
      by_cases he : T.entryNumber g j = 0
      · simp [hE, he]
      obtain ⟨-, hh⟩ := hout g (Finset.mem_range.1 hg) j he
      have hgp : (T.gen g).deg = p := by
        rcases hh with ⟨hh, -⟩ | hh <;> omega
      simp [hE, ha, h2, hgp, hj]
    · refine sum_eq_zero fun g _ => ?_
      by_cases hg : a g = 0
      · simp [hg]
      · have := (ha0 g hg).2
        simp [hE, this, hj]
  -- the chain that the contraction gives
  set S : ℕ → ℕ → ℤ := fun g k => pickSum (s.getD g []) k with hS
  set β : ℕ → ℂ := fun k =>
    (T.delta : ℂ) / C * ∑ g ∈ range T.size, a g * (S g k : ℂ) with hβ
  have hβ0 : ∀ k, β k ≠ 0 →
      k < T.size ∧ ((T.gen k).height : ℤ) = h - 1 ∧ (T.gen k).deg = p - 4 := by
    intro k hk
    obtain ⟨g, hg, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
    obtain ⟨e, he, rfl, -⟩ := exists_of_pickSum_ne_zero (l := s.getD g []) (i := k) fun h0 =>
      right_ne_zero_of_mul hne (by show ((pickSum _ k : ℤ) : ℂ) = 0; rw [h0, Int.cast_zero])
    obtain ⟨h1, h2, h3⟩ := hs g (Finset.mem_range.1 hg) e he
    obtain ⟨h4, h5⟩ := ha0 g (left_ne_zero_of_mul hne)
    exact ⟨h1, by omega, by omega⟩
  set b : Chain N := ∑ k ∈ range T.size, β k • basisChain N k with hb
  have hbmem : b ∈ T.complex n π (h - 1) (p - 4) := by
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : β k = 0
    · rw [hk, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨h1, h2, h3⟩ := hβ0 k hk
      refine Submodule.smul_mem _ _ ?_
      have := T.basisChain_mem hπ hlast h1
      rwa [h2, h3] at this
  have hdb : ∀ i < T.size, ((T.gen i).height : ℤ) = h → (T.gen i).deg = p →
      valueAt (T.diff n b) i = if i ∈ lines then 0 else a i := by
    intro i hi hih hip
    rw [Stage.valueAt_diff hπ hlast]
    have e1 : ∀ k ∈ range T.size, (T.entryNumber k i : ℂ) * valueAt b k =
        (T.delta : ℂ) / C * ∑ g ∈ range T.size, a g * ((S g k : ℂ) * (E k i : ℂ)) := by
      intro k hk
      rw [hb, valueAt_sum_smul_basisChain, if_pos (Finset.mem_range.1 hk)]
      by_cases hk0 : β k = 0
      · rw [hk0, mul_zero, mul_sum]
        symm
        have : (T.delta : ℂ) / C * (∑ g ∈ range T.size, a g * (S g k : ℂ)) * (E k i : ℂ) = 0 := by
          rw [show (T.delta : ℂ) / C * _ = β k from rfl, hk0, zero_mul]
        rw [← mul_sum]
        rw [mul_assoc, sum_mul] at this
        simpa [mul_assoc] using this
      · have := (hβ0 k hk0).2.2
        rw [show E k i = T.entryNumber k i from if_pos (by omega), hβ, mul_left_comm, mul_sum]
        exact congrArg _ (sum_congr rfl fun g _ => by ring)
    rw [sum_congr rfl e1, ← mul_sum, ← mul_assoc, Finset.sum_comm]
    have e2 : ∑ g ∈ range T.size, ∑ k ∈ range T.size, a g * ((S g k : ℂ) * (E k i : ℂ)) =
        if i ∈ lines then 0 else (C : ℂ) * a i := by
      have e3 : ∑ g ∈ range T.size, ∑ j ∈ range T.size, a g * ((E g j : ℂ) * (S j i : ℂ)) = 0 := by
        rw [Finset.sum_comm]
        refine sum_eq_zero fun j _ => ?_
        have := congrArg (· * (S j i : ℂ)) (hcycle j)
        simp only [zero_mul, sum_mul] at this
        exact Eq.trans (sum_congr rfl fun g _ => by ring) this
      have e4 : ∀ g ∈ range T.size,
          (∑ j ∈ range T.size, a g * ((E g j : ℂ) * (S j i : ℂ))) +
            ∑ k ∈ range T.size, a g * ((S g k : ℂ) * (E k i : ℂ)) =
          a g * (((if g = i ∧ g ∉ lines then C else 0 : ℤ)) : ℂ) := by
        intro g hg
        by_cases hg0 : a g = 0
        · simp [hg0]
        obtain ⟨h1, h2⟩ := ha0 g hg0
        rw [← (hid g (Finset.mem_range.1 hg) i hi (by omega) (by omega)).2, ← mul_sum, ← mul_sum,
          ← mul_add]
        simp only [hE, hS]
        push_cast
        rfl
      have e5 := sum_congr rfl e4
      rw [sum_add_distrib, e3, zero_add] at e5
      rw [e5, Finset.sum_eq_single i (fun g _ hne => by simp [hne])
        fun hne => absurd (Finset.mem_range.2 hi) hne]
      by_cases hil : i ∈ lines <;> simp [hil, mul_comm]
    rw [e2]
    by_cases hil : i ∈ lines
    · simp [hil]
    · rw [if_neg hil, if_neg hil]
      field_simp
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, ∀ i < T.size, ((T.gen i).height : ℤ) = h → (T.gen i).deg = p →
      i ∈ lines → a i = c := by
    by_cases hex : ∃ g < T.size, ((T.gen g).height : ℤ) = h ∧ (T.gen g).deg = p ∧ g ∈ lines
    · obtain ⟨g, hg, h1, h2, h3⟩ := hex
      exact ⟨a g, fun i hi hih hip hil => by
        rw [(hid g hg i hi (by omega) (by omega)).1 h3 hil]⟩
    · exact ⟨0, fun i hi hih hip hil => absurd ⟨i, hi, hih, hip, hil⟩ hex⟩
  have hb' : T.diff n b ∈ T.complex n π h (p - 4) := by
    simpa using hT.map_mem (h - 1) (p - 4) b hbmem
  refine ⟨c, b, hT.anti _ _ _ (by omega) hbmem, ?_⟩
  have hlow : z - c • v - T.diff n b ∈ T.complex n π h (p - 4) :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (hT.anti _ _ _ (by omega) hz)
      (Submodule.smul_mem _ _ (hT.anti _ _ _ (by omega) hv))) hb'
  rw [Stage.mem_complex_last hπ hlast]
  intro g st κ hne
  obtain ⟨hg, rfl, rfl, hgh, -⟩ := (Stage.mem_complex_last hπ hlast).1 hlow g st κ hne
  refine ⟨hg, rfl, rfl, hgh, ?_⟩
  by_contra hlt
  have hval' : valueAt z g - c * valueAt v g - valueAt (T.diff n b) g ≠ 0 := hne
  rcases lt_or_eq_of_le (show (T.gen g).deg ≤ p by omega) with hgp | hgp
  · refine hval' ?_
    rw [Stage.valueAt_eq_zero hπ hlast hz hgp, Stage.valueAt_eq_zero hπ hlast hv hgp,
      Stage.valueAt_diff hπ hlast, mul_zero, sub_zero, zero_sub, neg_eq_zero,
      sum_eq_zero, mul_zero]
    intro k hk
    rw [hb, valueAt_sum_smul_basisChain, if_pos (Finset.mem_range.1 hk)]
    by_cases hk0 : β k = 0
    · simp [hk0]
    by_cases he : T.entryNumber k g = 0
    · simp [he]
    obtain ⟨-, -, h3⟩ := hβ0 k hk0
    rcases (hout k (Finset.mem_range.1 hk) g he).2 with ⟨hh, -⟩ | hh <;> omega
  · refine hval' ?_
    have haz : a g = valueAt z g := if_pos ⟨hgh, hgp⟩
    rw [hdb g hg hgh hgp, hval g hg hgh hgp, ← haz]
    by_cases hgl : g ∈ lines
    · rw [if_pos hgl, if_pos hgl, hc' g hg hgh hgp hgl]
      ring
    · rw [if_neg hgl, if_neg hgl]
      ring

/-- **A listed generator is no boundary up to the index `8`.** -/
theorem not_boundary_of_contracts (hπ : IsSetting n t₀ π) (hlast : T.lastOK N n t₀ = true)
    (hc : contracts (stageRows T) s lines C = true) {h r : ℤ} (hr : r ≤ 8) {g : ℕ}
    (hl : g ∈ lines) {w : Chain N}
    (hw : w ∈ T.complex n π h ((T.gen g).deg - r + 1)) :
    basisChain N g - T.diff n w ∉ T.complex n π (h + 1) ((T.gen g).deg + 1) := by
  intro hmem
  obtain ⟨-, hout, -, -⟩ := of_contracts hc
  have h0 := Stage.valueAt_eq_zero hπ hlast hmem (g := g) (by omega)
  change valueAt (basisChain N g) g - valueAt (T.diff n w) g = 0 at h0
  rw [valueAt_basisChain, if_pos rfl, Stage.valueAt_diff hπ hlast, sum_eq_zero, mul_zero,
    sub_zero] at h0
  · exact one_ne_zero h0
  intro k hk
  by_cases hv : valueAt w k = 0
  · simp [hv]
  by_cases he : T.entryNumber k g = 0
  · simp [he]
  have hdk := ((Stage.mem_complex_last hπ hlast).1 hw k _ _ hv).2.2.2.2
  rcases (hout k (Finset.mem_range.1 hk) g he).2 with ⟨-, hh⟩ | hh
  · exact absurd hl hh
  · omega

end FurtherTheory

end
