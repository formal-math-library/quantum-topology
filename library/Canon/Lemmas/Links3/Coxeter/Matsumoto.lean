import Canon.Lemmas.Links3.Coxeter.DihedralOrder

/-!
# Matsumoto's theorem

Two reduced words of an element of a Coxeter group have the same value under every family of
elements of a monoid that satisfies the braid relations. Only the relations between the letters
that occur are needed.

* `Published3.Coxeter.exists_eraseIdx_of_isLeftDescent`: the exchange condition at a left descent.
* `Published3.Coxeter.exists_braidWord_append`: two left descents give a braid word as a prefix.
* `Published3.Coxeter.prod_map_eq_of_isReduced`: Matsumoto's theorem.
-/

namespace Published3.Coxeter

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The letters of an alternating word. -/
theorem eq_or_eq_of_mem_alternatingWord {i j x : B} {k : ℕ} (h : x ∈ alternatingWord i j k) :
    x = i ∨ x = j := by
  induction k with
  | zero => simp [alternatingWord] at h
  | succ k ih =>
    rw [alternatingWord_succ', List.mem_cons] at h
    rcases h with rfl | h
    · split_ifs <;> simp
    · exact ih h

/-- At a left descent of the value of a word a letter of the word can be exchanged. -/
theorem exists_eraseIdx_of_isLeftDescent {ω : List B} {i : B}
    (hd : cs.IsLeftDescent (cs.wordProd ω) i) :
    ∃ j < ω.length, cs.simple i * cs.wordProd ω = cs.wordProd (ω.eraseIdx j) := by
  have ht : cs.IsRightInversion (cs.wordProd ω)
      ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω) :=
    ⟨⟨(cs.wordProd ω)⁻¹, i, by simp⟩, by simpa [mul_assoc, CoxeterSystem.IsLeftDescent] using hd⟩
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 (cs.mem_rightInvSeq_of_isRightInversion ht)
  refine ⟨j, by simpa using hj, ?_⟩
  have h := cs.wordProd_mul_getD_rightInvSeq ω j
  rw [List.getD_eq_getElem _ 1 hj, he] at h
  rw [← h]
  group

variable {T : Set B}

/-- Two left descents `i` and `j` of the value of a reduced word in `T` have a finite bond, and the
value has a reduced word in `T` that begins with the braid word of `i` and `j`. -/
theorem exists_braidWord_append {ω : List B} (hω : cs.IsReduced ω) (hT : ∀ x ∈ ω, x ∈ T) {i j : B}
    (hi : cs.IsLeftDescent (cs.wordProd ω) i) (hj : cs.IsLeftDescent (cs.wordProd ω) j) :
    M i j ≠ 0 ∧ ∃ ω', (∀ x ∈ ω', x ∈ T) ∧ cs.IsReduced (braidWord M i j ++ ω') ∧
      cs.wordProd (braidWord M i j ++ ω') = cs.wordProd ω := by
  classical
  let P : ℕ → Prop := fun k => ∃ ω', (∀ x ∈ ω', x ∈ T) ∧
    cs.IsReduced (alternatingWord i j k ++ ω') ∧
      cs.wordProd (alternatingWord i j k ++ ω') = cs.wordProd ω
  have h0 : P 0 := ⟨ω, hT, by simpa [alternatingWord] using hω, by simp [alternatingWord]⟩
  have hle : ∀ k, P k → k ≤ ω.length := fun k ⟨ω', _, hr, he⟩ => by
    have h1 := hr.eq
    rw [he, hω.eq, List.length_append, length_alternatingWord] at h1
    omega
  set k := Nat.findGreatest P ω.length with hk
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hmax : ¬P (k + 1) := fun h => by
    have := Nat.le_findGreatest (hle _ h) h
    omega
  obtain ⟨ω', hT', hr, he⟩ := hPk
  have hred : cs.IsReduced (alternatingWord i j k) := by
    have := hr.take k
    rwa [List.take_left' (length_alternatingWord i j k)] at this
  set q := if Even k then j else i with hq
  have hword : alternatingWord i j (k + 1) = q :: alternatingWord i j k :=
    alternatingWord_succ' i j k
  have hqd : cs.IsLeftDescent (cs.wordProd (alternatingWord i j k ++ ω')) q := by
    rw [he, hq]
    split_ifs
    exacts [hj, hi]
  obtain ⟨l, hl, hle'⟩ := exists_eraseIdx_of_isLeftDescent cs hqd
  have hlen := length_alternatingWord i j k
  have hnot : ¬(M i j = 0 ∨ k + 1 ≤ M i j) := fun hM => by
    by_cases hlk : l < k
    · rw [List.eraseIdx_append_of_lt_length (by omega), wordProd_append, wordProd_append,
        ← mul_assoc, mul_left_inj, ← wordProd_cons, ← hword] at hle'
      have h1 := (isReduced_alternatingWord cs hM).eq
      have h2 := cs.length_wordProd_le ((alternatingWord i j k).eraseIdx l)
      rw [← hle', h1, length_alternatingWord, List.length_eraseIdx_of_lt (by omega), hlen] at h2
      omega
    · rw [List.eraseIdx_append_of_length_le (by omega), hlen] at hle'
      have he2 : cs.wordProd (alternatingWord i j (k + 1) ++ ω'.eraseIdx (l - k)) =
          cs.wordProd ω := by
        rw [hword, List.cons_append, wordProd_cons, ← hle', ← he, ← mul_assoc,
          cs.simple_mul_simple_self, one_mul]
      refine hmax ⟨ω'.eraseIdx (l - k), fun x hx => hT' x (List.mem_of_mem_eraseIdx hx), ?_, he2⟩
      have h1 := hr.eq
      rw [List.length_append, hlen] at h1 hl
      rw [CoxeterSystem.IsReduced, he2, ← he, h1, List.length_append, length_alternatingWord,
        List.length_eraseIdx_of_lt (by omega)]
      omega
  have hM0 : M i j ≠ 0 := fun h => hnot (.inl h)
  have hkM : k = M i j := by
    have h1 : ¬k > M i j := fun h => cs.not_isReduced_alternatingWord i j hM0 h hred
    omega
  rw [hkM] at hr he
  exact ⟨hM0, ω', hT', hr, he⟩

/-- **Matsumoto's theorem**: if a family `f` of elements of a monoid satisfies the braid relations
between the indices in `T`, two reduced words in `T` of the same element have the same value. -/
theorem prod_map_eq_of_isReduced {G : Type*} [Monoid G] {f : B → G}
    (hf : ∀ i ∈ T, ∀ j ∈ T, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    {ω ω' : List B} (hω : cs.IsReduced ω) (hω' : cs.IsReduced ω') (hT : ∀ x ∈ ω, x ∈ T)
    (hT' : ∀ x ∈ ω', x ∈ T) (h : cs.wordProd ω = cs.wordProd ω') :
    (ω.map f).prod = (ω'.map f).prod := by
  induction hn : ω.length using Nat.strong_induction_on generalizing ω ω' with
  | _ n ih =>
    have hlen : ω'.length = n := by rw [← hω'.eq, ← h, hω.eq, hn]
    have step : ∀ {i : B} {u v : List B}, cs.IsReduced (i :: u) → cs.IsReduced (i :: v) →
        (∀ x ∈ i :: u, x ∈ T) → (∀ x ∈ i :: v, x ∈ T) → (i :: u).length = n →
        cs.wordProd (i :: u) = cs.wordProd (i :: v) →
        ((i :: u).map f).prod = ((i :: v).map f).prod := fun {i u v} hu hv hTu hTv hl he => by
      rw [wordProd_cons, wordProd_cons, mul_right_inj] at he
      have h1 := ih u.length (by simp at hl; omega) (ω := u) (ω' := v) (hu.drop 1) (hv.drop 1)
        (fun x hx => hTu x (List.mem_cons_of_mem _ hx))
        (fun x hx => hTv x (List.mem_cons_of_mem _ hx)) he rfl
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, h1]
    match ω, ω' with
    | [], [] => rfl
    | [], j :: v => simp at hn hlen; omega
    | i :: u, [] => simp at hn hlen; omega
    | i :: u, j :: v =>
      have hdesc : ∀ {x : B} {w : List B}, cs.IsReduced (x :: w) →
          cs.IsLeftDescent (cs.wordProd (x :: w)) x := fun {x w} hw => by
        have h1 : cs.length (cs.wordProd w) = w.length := (hw.drop 1).eq
        rw [CoxeterSystem.IsLeftDescent, hw.eq, wordProd_cons, ← mul_assoc,
          cs.simple_mul_simple_self, one_mul, h1, List.length_cons]
        omega
      have hiT := hT i List.mem_cons_self
      have hjT := hT' j List.mem_cons_self
      obtain ⟨hM0, z, hTz, hr, he⟩ := exists_braidWord_append cs hω hT (hdesc hω) (h ▸ hdesc hω')
      have he' : cs.wordProd (braidWord M j i ++ z) = cs.wordProd (i :: u) := by
        rw [← he, wordProd_append, wordProd_append, cs.wordProd_braidWord_eq]
      have hr' : cs.IsReduced (braidWord M j i ++ z) := by
        rw [CoxeterSystem.IsReduced, he', ← he, hr.eq, List.length_append, List.length_append,
          braidWord, braidWord, length_alternatingWord, length_alternatingWord, M.symmetric j i]
      have hmem : ∀ (a b : B) (k : ℕ), a ∈ T → b ∈ T → ∀ x ∈ alternatingWord a b k ++ z, x ∈ T :=
        fun a b k ha hb x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · rcases eq_or_eq_of_mem_alternatingWord hx with rfl | rfl
            exacts [ha, hb]
          · exact hTz x hx
      have hz : ((braidWord M i j ++ z).map f).prod = ((braidWord M j i ++ z).map f).prod := by
        rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hf i hiT j hjT]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hM0
      have hmi := hmem i j (k + 1) hiT hjT
      have hmj := hmem j i (k + 1) hjT hiT
      rw [braidWord, hk, Nat.succ_eq_add_one] at hr he hz
      rw [braidWord, M.symmetric j i, hk, Nat.succ_eq_add_one] at hr' he' hz
      rw [alternatingWord_succ', List.cons_append] at hr he hz hr' he' hmi hmj
      rw [alternatingWord_succ', List.cons_append] at hz
      by_cases hev : Even k
      · simp only [if_pos hev] at hr he hz hr' he' hmi hmj
        rw [step hω hr' hT hmj hn he'.symm, step hω' hr hT' hmi hlen (h ▸ he.symm), hz]
      · simp only [if_neg hev] at hr he hz hr' he' hmi hmj
        rw [step hω hr hT hmi hn he.symm, step hω' hr' hT' hmj hlen (h ▸ he'.symm), hz]

end Published3.Coxeter
