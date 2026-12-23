/-
Two crossings at distant positions of a braid word may be exchanged by grid moves.
-/
import Canon.Lemmas.Grid.EventWordEq
import Canon.Lemmas.Grid.EventRank

/-!
# Commutation of distant crossings

If two successive jumps of a valid list of real events make single crossings at positions `i`
and `j` with `i + 2 ≤ j`, the second event may be split at a height next to the strand it jumps
over, and its first half then exchanged with the first event by a commutation of columns.
Hence two lists whose braid words differ by the exchange of two distant crossings are joined by
grid moves.
-/

namespace Grid

namespace Events

section Rank

variable {H : Type*} [LinearOrder H]

/-- If `k + 1` elements of a finite set lie below a height, the set has an element with exactly
`k` elements of the set below it. -/
private theorem exists_card_filter_lt_eq {T : Finset H} {w : H} {k : ℕ}
    (hk : (T.filter (· < w)).card = k + 1) : ∃ z ∈ T, (T.filter (· < z)).card = k := by
  have hne : (T.filter (· < w)).Nonempty := Finset.card_pos.1 (by omega)
  have hz := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  refine ⟨(T.filter (· < w)).max' hne, hz.1, ?_⟩
  have hset : T.filter (· < (T.filter (· < w)).max' hne) =
      (T.filter (· < w)).erase ((T.filter (· < w)).max' hne) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hlt⟩
      exact ⟨hlt.ne, hy, hlt.trans hz.2⟩
    · rintro ⟨hne', hy, hlt⟩
      exact ⟨hy, lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hy, hlt⟩)) hne'⟩
  rw [hset, Finset.card_erase_of_mem (Finset.max'_mem _ hne), hk]
  rfl

/-- A height `h` that no element of `S` separates from the element `z`, on the upper side of
`z` if `c` is `false` and on the lower side otherwise, has as many elements of a subset of `S`
below it as `z`, and `z` itself in the first case. -/
private theorem card_filter_lt_adj {T S : Finset H} (hTS : T ⊆ S) {z h : H} (hz : z ∈ T)
    {c : Bool} (hadj : ∀ y ∈ S, y < h ↔ y < z ∨ (c = false ∧ y = z)) :
    (T.filter (· < h)).card = (T.filter (· < z)).card + if c then 0 else 1 := by
  cases c
  · have hset : T.filter (· < h) = insert z (T.filter (· < z)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hyh⟩
        rcases (hadj y (hTS hy)).1 hyh with h1 | ⟨-, h1⟩
        · exact Or.inr ⟨hy, h1⟩
        · exact Or.inl h1
      · rintro (rfl | ⟨hy, hyz⟩)
        · exact ⟨hz, (hadj y (hTS hz)).2 (Or.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨hy, (hadj y (hTS hy)).2 (Or.inl hyz)⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
    simp
  · have hset : T.filter (· < h) = T.filter (· < z) := by
      apply Finset.filter_congr
      intro y hy
      rw [hadj y (hTS hy)]
      simp
    rw [hset]
    simp

/-- The jump of an event makes the single crossing `(i, b)` exactly if the ranks of its two
rows and its direction are those of that crossing. -/
private theorem sym_eq_unitJump_iff {A : Finset H} {e : H × H} {i : ℕ} {b : Bool} :
    sym A e = unitJump (i, b) ↔ (A.filter (· < e.1)).card = i + (if b then 1 else 0) ∧
      ((A.erase e.1).filter (· < e.2)).card = i + (if b then 0 else 1) ∧
      (e.1 < e.2 ↔ b = false) := by
  cases b <;> simp [sym, unitJump]

/-- A list of jumps with a first jump comes from a list of events with a first event. -/
private theorem exists_of_jw_eq_cons {A : Finset H} {E : List (H × H)} {s : ℕ × ℕ × Bool}
    {J : List (ℕ × ℕ × Bool)} (h : jw A E = s :: J) :
    ∃ e L, E = e :: L ∧ sym A e = s ∧ jw (step A e) L = J := by
  cases E with
  | nil => simp [jw] at h
  | cons e E =>
    simp only [jw, List.cons.injEq] at h
    exact ⟨e, E, rfl, h.1, h.2⟩

/-- After a jump that makes a single crossing at the position `i`, a row that carries a strand
and has at least `i + 2` such rows below it carried a strand before the jump and lies above the
two rows of the jump. -/
private theorem far_lt {A : Finset H} {x o y : H} {i : ℕ} (hx : x ∈ A) (ho : o ∉ A)
    (hy : y ∈ insert o (A.erase x)) (h1 : (A.filter (· < x)).card ≤ i + 1)
    (h2 : ((A.erase x).filter (· < o)).card ≤ i + 1)
    (h3 : i + 2 ≤ ((insert o (A.erase x)).filter (· < y)).card) :
    y ∈ A ∧ y ≠ x ∧ x < y ∧ o < y := by
  have hoA : o ∉ A.erase x := fun h => ho (Finset.mem_of_mem_erase h)
  have hoy : o < y := by
    by_contra hcon
    have hle := card_filter_lt_mono (insert o (A.erase x)) (not_lt.1 hcon)
    rw [card_filter_lt_insert hoA o] at hle
    simp only [lt_irrefl, if_false, add_zero] at hle
    omega
  have hyA : y ∈ A.erase x := by
    rcases Finset.mem_insert.1 hy with rfl | h
    · exact absurd hoy (lt_irrefl _)
    · exact h
  have hyx : y ≠ x := Finset.ne_of_mem_erase hyA
  have hyA' : y ∈ A := Finset.mem_of_mem_erase hyA
  refine ⟨hyA', hyx, ?_, hoy⟩
  by_contra hcon
  have hlt : y < x := lt_of_le_of_ne (not_lt.1 hcon) hyx
  have e1 := card_filter_lt_insert hoA y
  have e2 := card_filter_lt_erase hx y
  have e3 := card_filter_lt_strict hyA' hlt
  simp only [hoy, if_true, hcon, if_false] at e1 e2
  omega

/-- The row that a jump making the single crossing `(j, c)` jumps over. -/
private theorem exists_row_of_sym {B : Finset H} {f : H × H} {j : ℕ} {c : Bool} (hx' : f.1 ∈ B)
    (hf : sym B f = unitJump (j, c)) :
    ∃ z ∈ B.erase f.1, ((B.erase f.1).filter (· < z)).card = j := by
  obtain ⟨hf1, hf2, -⟩ := sym_eq_unitJump_iff.1 hf
  cases c
  · exact exists_card_filter_lt_eq (by simpa using hf2)
  · have h1 := card_filter_lt_erase hx' f.1
    simp only [lt_irrefl, if_false, add_zero] at h1
    exact exists_card_filter_lt_eq (w := f.1) (by rw [h1, hf1]; simp)

/-- **The local change.**  Let a jump `(x, o)` that makes a single crossing at the position `i`
be followed by a jump `(x', o')` that makes a single crossing at a position `j` with
`i + 2 ≤ j`, let `z` be the row that the second jump jumps over, and let `h` be a new height
next to `z`, on the side of `z` that the second jump reaches.  Then the first half `(x', h)` of
the second jump and the first jump are not interleaved; read in the order `(x', h)`, `(x, o)`,
`(h, o')`, the three events make the crossing `(j, c)`, the crossing `(i, b)` and no crossing,
and they lead to the same rows as the two jumps. -/
private theorem far_local {A S : Finset H} {x o x' o' z h : H} {i j : ℕ} {b c : Bool}
    (hij : i + 2 ≤ j) (hAS : A ⊆ S) (hoS : o ∈ S) (ho'S : o' ∈ S) (hhS : h ∉ S)
    (hx : x ∈ A) (ho : o ∉ A) (hx' : x' ∈ step A (x, o)) (ho' : o' ∉ step A (x, o))
    (he : sym A (x, o) = unitJump (i, b))
    (hf : sym (step A (x, o)) (x', o') = unitJump (j, c))
    (hz : z ∈ (step A (x, o)).erase x')
    (hzr : (((step A (x, o)).erase x').filter (· < z)).card = j)
    (hadj : ∀ y ∈ S, y < h ↔ y < z ∨ (c = false ∧ y = z)) :
    Apart (x, o) (x', h) ∧ sym A (x', h) = unitJump (j, c) ∧
      sym (step A (x', h)) (x, o) = unitJump (i, b) ∧
      (∃ q u, sym (step (step A (x', h)) (x, o)) (h, o') = (q, q, u)) ∧
      step (step (step A (x', h)) (x, o)) (h, o') = step (step A (x, o)) (x', o') ∧
      x' ∈ A ∧ h ∉ A ∧ x ∈ step A (x', h) ∧ o ∉ step A (x', h) ∧
      h ∈ step (step A (x', h)) (x, o) ∧ o' ∉ step (step A (x', h)) (x, o) := by
  obtain ⟨he1, he2, he3⟩ := sym_eq_unitJump_iff.1 he
  obtain ⟨hf1, hf2, -⟩ := sym_eq_unitJump_iff.1 hf
  simp only [step] at hx' ho' hf1 hf2 hz hzr
  dsimp only at he1 he2 he3 hf1 hf2
  have hoA : o ∉ A.erase x := fun h => ho (Finset.mem_of_mem_erase h)
  -- the row left by the second jump lies above the first jump
  obtain ⟨hx'A, hx'x, hxx', hox'⟩ := far_lt (i := i) hx ho hx' (by split_ifs at he1 <;> omega)
    (by split_ifs at he2 <;> omega) (by split_ifs at hf1 <;> omega)
  -- so does the row it jumps over
  have hzB : z ∈ insert o (A.erase x) := Finset.mem_of_mem_erase hz
  have hzx' : z ≠ x' := Finset.ne_of_mem_erase hz
  have ez := card_filter_lt_erase hx' z
  obtain ⟨hzA, -, hxz, hoz⟩ := far_lt (i := i) hx ho hzB (by split_ifs at he1 <;> omega)
    (by split_ifs at he2 <;> omega) (by omega)
  -- ranks before and after the first jump
  have e1 := card_filter_lt_insert hoA x'
  have e2 := card_filter_lt_erase hx x'
  have e3 := card_filter_lt_insert hoA z
  have e4 := card_filter_lt_erase hx z
  have ez' := card_filter_lt_erase hx'A z
  simp only [hox', hxx', hoz, hxz, if_true] at e1 e2 e3 e4
  have hzr' : ((A.erase x').filter (· < z)).card = j := by omega
  -- the row jumped over lies between the two rows of the second jump
  have hx'z : x' < z ↔ c = false := by
    have e5 := card_filter_lt_erase hx' x'
    simp only [lt_irrefl, if_false, add_zero] at e5
    cases c
    · simp only [iff_true]
      by_contra hcon
      have hlt : z < x' := lt_of_le_of_ne (not_lt.1 hcon) hzx'
      have := card_filter_lt_strict hz hlt
      simp only [Bool.false_eq_true, if_false, add_zero] at hf1
      omega
    · simp only [Bool.true_eq_false, iff_false]
      intro hcon
      have := card_filter_lt_mono ((insert o (A.erase x)).erase x') hcon.le
      simp only [if_true] at hf1
      omega
  -- the place of the new height
  have hxh : x < h := (hadj x (hAS hx)).2 (Or.inl hxz)
  have hoh : o < h := (hadj o hoS).2 (Or.inl hoz)
  have hx'h : x' < h ↔ c = false := by
    rw [hadj x' (hAS hx'A)]
    constructor
    · rintro (h1 | ⟨h1, -⟩)
      · exact hx'z.1 h1
      · exact h1
    · exact fun h1 => Or.inl (hx'z.2 h1)
  have hhA : h ∉ A := fun h1 => hhS (hAS h1)
  have hhx : h ≠ x := fun h1 => hhS (h1 ▸ hAS hx)
  have hho : h ≠ o := fun h1 => hhS (h1 ▸ hoS)
  have hho' : h ≠ o' := fun h1 => hhS (h1 ▸ ho'S)
  have hhA' : h ∉ A.erase x' := fun h1 => hhA (Finset.mem_of_mem_erase h1)
  have hxA' : x ∈ insert h (A.erase x') :=
    Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h1 => hx'x h1.symm, hx⟩)
  have hBS : (insert o (A.erase x)).erase x' ⊆ S := fun y hy => by
    rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase hy) with rfl | h1
    · exact hoS
    · exact hAS (Finset.mem_of_mem_erase h1)
  -- the rows after the three events, the new row removed
  have hCB : (insert o ((insert h (A.erase x')).erase x)).erase h =
      (insert o (A.erase x)).erase x' := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨h1, rfl | ⟨h2, rfl | ⟨h3, h4⟩⟩⟩
      · exact ⟨hox'.ne, Or.inl rfl⟩
      · exact absurd rfl h1
      · exact ⟨h3, Or.inr ⟨h2, h4⟩⟩
    · rintro ⟨h1, rfl | ⟨h2, h3⟩⟩
      · exact ⟨fun h4 => hho h4.symm, Or.inl rfl⟩
      · exact ⟨fun h4 => hhA (h4 ▸ h3), Or.inr ⟨h2, Or.inr ⟨h1, h3⟩⟩⟩
  have hhC : h ∈ insert o ((insert h (A.erase x')).erase x) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hhx, Finset.mem_insert_self _ _⟩)
  refine ⟨Or.inl (max_lt (lt_min hxx' hxh) (lt_min hox' hoh)), ?_, ?_, ?_, ?_, hx'A, hhA, hxA',
    ?_, hhC, ?_⟩
  · -- the first half of the second jump makes the crossing `(j, c)`
    refine sym_eq_unitJump_iff.2 ⟨by dsimp only; omega, ?_, hx'h⟩
    rw [card_filter_lt_adj (fun y hy => hAS (Finset.mem_of_mem_erase hy))
      (Finset.mem_erase.2 ⟨hzx', hzA⟩) hadj, hzr']
  · -- the first jump still makes the crossing `(i, b)`
    have e6 := card_filter_lt_insert hhA' x
    have e7 := card_filter_lt_erase hx'A x
    have e8 := card_filter_lt_erase hxA' o
    have e9 := card_filter_lt_insert hhA' o
    have e10 := card_filter_lt_erase hx'A o
    have e11 := card_filter_lt_erase hx o
    simp only [not_lt.2 hxh.le, not_lt.2 hxx'.le, not_lt.2 hoh.le, not_lt.2 hox'.le, if_false,
      add_zero] at e6 e7 e9 e10
    exact sym_eq_unitJump_iff.2 ⟨by simp only [step]; omega, by simp only [step]; omega, he3⟩
  · -- the second half of the second jump makes no crossing
    have e12 := card_filter_lt_erase hhC h
    simp only [lt_irrefl, if_false, add_zero] at e12
    rw [hCB, card_filter_lt_adj hBS hz hadj, hzr] at e12
    refine ⟨((insert o (A.erase x)).erase x').filter (· < o') |>.card, decide (h < o'), ?_⟩
    simp only [sym, step, hCB, ← e12, hf2]
  · simp only [step, hCB]
  · simp only [step, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun h1 => hho h1.symm, fun _ => ho⟩
  · simp only [step, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at ho'
    exact ⟨ho'.1, fun h1 => ⟨fun h2 => hho' h2.symm, fun _ => ho'.2 h1⟩⟩

end Rank

variable {l : ℕ} {χ : ℝ → Fin l}

/-- A finite set of real numbers does not separate some real number outside it, of any given
colour, from a given real number `z`, on the upper side of `z` if `c` is `false` and on the
lower side otherwise. -/
private theorem exists_adj (hc : DenseColours χ) (i₀ : Fin l) (S : Finset ℝ) (z : ℝ)
    (c : Bool) :
    ∃ h : ℝ, χ h = i₀ ∧ h ∉ S ∧ ∀ y ∈ S, y < h ↔ y < z ∨ (c = false ∧ y = z) := by
  cases c
  · have hne : (insert (z + 1) (S.filter (z < ·))).Nonempty := Finset.insert_nonempty _ _
    have hzm : z < (insert (z + 1) (S.filter (z < ·))).min' hne := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact lt_add_one z
      · exact (Finset.mem_filter.1 hy).2
    have hmle : ∀ y ∈ S, z < y → (insert (z + 1) (S.filter (z < ·))).min' hne ≤ y :=
      fun y hy hzy =>
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy, hzy⟩))
    obtain ⟨h, hzh, hhm, hχ⟩ := hc i₀ z _ hzm
    refine ⟨h, hχ, fun hmem => ?_, fun y hy => ⟨fun hlt => ?_, ?_⟩⟩
    · exact absurd hhm (not_lt.2 (hmle _ hmem hzh))
    · rcases lt_trichotomy y z with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, h1⟩
      · exact absurd hlt (not_lt.2 (hhm.le.trans (hmle y hy h1)))
    · rintro (h1 | ⟨-, h1⟩)
      · exact h1.trans hzh
      · rw [h1]
        exact hzh
  · have hne : (insert (z - 1) (S.filter (· < z))).Nonempty := Finset.insert_nonempty _ _
    have hmz : (insert (z - 1) (S.filter (· < z))).max' hne < z := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact sub_one_lt z
      · exact (Finset.mem_filter.1 hy).2
    have hlem : ∀ y ∈ S, y < z → y ≤ (insert (z - 1) (S.filter (· < z))).max' hne :=
      fun y hy hyz =>
        Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy, hyz⟩))
    obtain ⟨h, hmh, hhz, hχ⟩ := hc i₀ _ z hmz
    refine ⟨h, hχ, fun hmem => ?_, fun y hy => ⟨fun hlt => Or.inl (hlt.trans hhz), ?_⟩⟩
    · exact absurd hmh (not_lt.2 (hlem _ hmem hhz))
    · rintro (h1 | ⟨h1, -⟩)
      · exact lt_of_le_of_lt (hlem y hy h1) hmh
      · exact absurd h1 (by simp)

/-- Two successive jumps that make single crossings at distant positions may be exchanged; the
colours of the strands do not change. -/
theorem exists_swap_far (hc : DenseColours χ) {E : List (ℝ × ℝ)} (hv : Valid E)
    (hcol : Coloured χ E) {J₁ J₂ : List (ℕ × ℕ × Bool)}
    {i j : ℕ} {b c : Bool} (hij : i + 2 ≤ j)
    (hJ : jw (init E) E = J₁ ++ unitJump (i, b) :: unitJump (j, c) :: J₂) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      word E' = wordOf (J₁ ++ unitJump (j, c) :: unitJump (i, b) :: J₂) := by
  obtain ⟨L₁, L', rfl, hJ₁, hJ'⟩ := exists_of_jw_eq_append hJ
  obtain ⟨⟨x, o⟩, L'', rfl, he, hJ''⟩ := exists_of_jw_eq_cons hJ'
  obtain ⟨⟨x', o'⟩, L₂, rfl, hf, hJ₂⟩ := exists_of_jw_eq_cons hJ''
  -- the two events can be read from the rows before them
  have hruns := runs_append.1 hv.runs_init
  obtain ⟨hr₁, hr⟩ := hruns
  simp only [Runs] at hr
  obtain ⟨hxA, hoA, hx'B, ho'B, hr₂⟩ := hr
  -- all the rows in sight are heights of the list
  have hAS : after (init (L₁ ++ (x, o) :: (x', o') :: L₂)) L₁ ⊆
      ((L₁ ++ (x, o) :: (x', o') :: L₂).map Prod.fst).toFinset := fun y hy =>
    List.mem_toFinset.2 ((hv.mem_after_take_iff (t := L₁.length) (by simp) y).1
      (by simpa using hy)).1
  have hoS : o ∈ ((L₁ ++ (x, o) :: (x', o') :: L₂).map Prod.fst).toFinset :=
    List.mem_toFinset.2 ((hv.2.2.1 o).2 (by simp))
  have ho'S : o' ∈ ((L₁ ++ (x, o) :: (x', o') :: L₂).map Prod.fst).toFinset :=
    List.mem_toFinset.2 ((hv.2.2.1 o').2 (by simp))
  -- the row that the second event jumps over and a new height next to it
  obtain ⟨z, hz, hzr⟩ := exists_row_of_sym hx'B hf
  obtain ⟨h, hχh, hhS, hadj⟩ :=
    exists_adj hc (χ x') ((L₁ ++ (x, o) :: (x', o') :: L₂).map Prod.fst).toFinset z c
  obtain ⟨hap, h2, h3, ⟨q, u, h4⟩, h5, m1, m2, m3, m4, m5, m6⟩ :=
    far_local hij hAS hoS ho'S hhS hxA hoA hx'B ho'B he hf hz hzr hadj
  -- split the second event and exchange its first half with the first event
  have hv0 : Valid ((L₁ ++ [(x, o)]) ++ (x', o') :: L₂) := by simpa using hv
  have hh : h ∉ ((L₁ ++ [(x, o)]) ++ (x', o') :: L₂).map Prod.fst := fun hmem =>
    hhS (List.mem_toFinset.2 (by simpa using hmem))
  have hv1 : Valid (L₁ ++ (x, o) :: (x', h) :: (h, o') :: L₂) := by
    simpa using hv0.split_fwd hh
  have hcol0 : Coloured χ ((L₁ ++ [(x, o)]) ++ (x', o') :: L₂) := by simpa using hcol
  have hm1 : MoveEquiv χ (L₁ ++ (x, o) :: (x', o') :: L₂)
      (L₁ ++ (x, o) :: (x', h) :: (h, o') :: L₂) := by
    simpa using moveEquiv_split_fwd hv0 hcol0 hh hχh
  have hv2 : Valid (L₁ ++ (x', h) :: (x, o) :: (h, o') :: L₂) := hv1.swap
  have hm2 := moveEquiv_swap (χ := χ) hv1 hap
  have hcol2 : Coloured χ (L₁ ++ (x', h) :: (x, o) :: (h, o') :: L₂) := by
    simp only [coloured_cons, coloured_append] at hcol ⊢
    exact ⟨hcol.1, hχh.symm, hcol.2.1, hχh.trans hcol.2.2.1, hcol.2.2.2⟩
  -- the new list is read from the same rows
  have hinit : init (L₁ ++ (x', h) :: (x, o) :: (h, o') :: L₂) =
      init (L₁ ++ (x, o) :: (x', o') :: L₂) := by
    apply hv2.init_eq_of_runs
    · rw [runs_append]
      refine ⟨hr₁, ?_⟩
      simp only [Runs]
      exact ⟨m1, m2, m3, m4, m5, m6, by rw [h5]; exact hr₂⟩
    · intro y hy
      have hmem : y ∈ (L₁ ++ (x, o) :: (x', o') :: L₂).map Prod.fst :=
        List.mem_toFinset.1 (Finset.mem_filter.1 hy).1
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hmem ⊢
      tauto
  refine ⟨_, hv2, hm1.trans hv1 hm2, by simp only [strands, hinit], hcol2, by rw [hinit], ?_⟩
  unfold word
  rw [hinit, jw_append]
  simp only [jw]
  rw [hJ₁, h2, h3, h4, h5, hJ₂]
  simp [wordOf, letters]

/-- Coloured lists of events whose braid words differ by the exchange of two crossings at
distant positions, and whose strands have the same colours, are joined by labelled grid
moves. -/
theorem joined_far (hc : DenseColours χ) {s : ℕ} {u v : List (ℕ × Bool)} {i j : ℕ}
    (b c : Bool) (hij : i + 2 ≤ j)
    (hj : j + 1 < s) (hu : ∀ l ∈ u, l.1 + 1 < s) (hv : ∀ l ∈ v, l.1 + 1 < s)
    (L : List (Fin l)) :
    Joined χ (s, u ++ (i, b) :: (j, c) :: v) L (s, u ++ (j, c) :: (i, b) :: v) L := by
  refine Joined.of_forall fun hL hinv => ?_
  obtain ⟨E, hE, hs, hcol, hlE, hJ⟩ := exists_valid_jw hc s (u ++ (i, b) :: (j, c) :: v) (by
    intro l hl
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hl | rfl | rfl | hl
    · exact hu l hl
    · show i + 1 < s
      omega
    · exact hj
    · exact hv l hl) L hL hinv
  have hJ' : jw (init E) E = u.map unitJump ++ unitJump (i, b) :: unitJump (j, c) ::
      (v.map unitJump ++ closing s) := by
    rw [hJ]
    simp
  obtain ⟨E', hE', hm, hs', hcol', hl', hw'⟩ := exists_swap_far hc hE hcol hij hJ'
  refine joined_of_exists hc hE hE' hcol hcol' hs ?_ hlE (hs'.trans hs) ?_ (hl'.trans hlE) hm
  · show wordOf (jw (init E) E) = _
    rw [hJ]
    exact wordOf_map_unitJump_append_closing s _
  · show word E' = u ++ (j, c) :: (i, b) :: v
    rw [hw']
    have h1 := wordOf_map_unitJump_append_closing s (u ++ (j, c) :: (i, b) :: v)
    simpa using h1

end Events

end Grid
