import Canon.Lemmas.GarsideBaxter.Retraction.Words

/-!
# The matching of the words outside the dual Salvetti complex

A word is inner when its left complement is near, that is, above an atom of the window. Outside, a
full word without a letter of index at most zero loses its last letter, one with such a letter
whose head is not near loses its head, and one whose head is near merges or splits at the first
place where the descending chain of atoms at its beginning ends.

* `GarsideBaxter.Retraction.Frame.IsInner`: the words of the dual Salvetti complex.
* `GarsideBaxter.Retraction.Frame.spelling`: the concatenated increasing factorisations.
* `GarsideBaxter.Retraction.Frame.Split`: a word and its merge at the end of the descending chain.
* `GarsideBaxter.Retraction.Frame.Matched`: the matching.
* `GarsideBaxter.Retraction.Frame.exists_matched`: it covers the words that are not inner.
* `GarsideBaxter.Retraction.Frame.Matched.right_unique`,
  `GarsideBaxter.Retraction.Frame.Matched.left_unique`: each once.
-/

namespace GarsideBaxter.Retraction.Frame

variable {W : Type*} [Group W] (F : Frame W)

/-- The top is not trivial. -/
theorem w_ne_one : F.w ≠ 1 := fun h => by
  obtain ⟨r, hr, -⟩ := F.exists_index [] ⟨by simp [h], by simp, by simp [h, F.len_one]⟩
  simp at hr

/-- A word is inner when its left complement is above an atom of the window. -/
def IsInner (l : List W) : Prop := F.Near (F.w * l.prod⁻¹)

/-- A full word is not inner. -/
theorem IsFull.not_isInner {F : Frame W} {l : List W} (h : F.IsFull l) : ¬F.IsInner l := by
  simpa [IsInner, h.2] using F.not_near_one

/-- The increasing factorisations of the letters, one after another. -/
noncomputable def spelling (l : List W) : List W := l.flatMap F.factors

/-- An element is late exactly when a key of its increasing factorisation is in the last class. -/
theorem late_iff {x : W} (hx : F.Le x F.w) :
    F.Late x ↔ ∃ g ∈ F.factors x, 2 ≤ (ofLex (F.key g)).1 := by
  constructor
  · rintro ⟨n, ⟨r, hr, hle, hn⟩, h0⟩
    obtain ⟨g, hg, hle'⟩ := F.exists_key_le hx hr hle
    exact ⟨g, hg, (F.two_le_key_iff.2 ⟨n, hn, h0⟩).trans (F.class_mono hle')⟩
  · rintro ⟨g, hg, hc⟩
    obtain ⟨n, hn, h0⟩ := F.two_le_key_iff.1 hc
    obtain ⟨⟨hp, ha, -⟩, -⟩ := F.factors_spec hx
    refine ⟨n, ⟨g, ha g hg, ?_, hn⟩, h0⟩
    exact hp ▸ (F.isWord_of_isFactorisation hx (F.factors_spec hx).1).le_prod hg

/-- A word has a late letter exactly when its spelling has a key in the last class. -/
theorem hasLateLetter_iff {l : List W} (h : F.IsWord l) :
    F.HasLateLetter l ↔ ∃ g ∈ F.spelling l, 2 ≤ (ofLex (F.key g)).1 := by
  simp only [HasLateLetter, spelling, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hl⟩
    obtain ⟨g, hg, hc⟩ := (F.late_iff (h.le_w hx)).1 hl
    exact ⟨g, ⟨x, hx, hg⟩, hc⟩
  · rintro ⟨g, ⟨x, hx, hg⟩, hc⟩
    exact ⟨x, hx, (F.late_iff (h.le_w hx)).2 ⟨g, hg, hc⟩⟩

/-- An atom followed by a larger increasing factorisation is an increasing factorisation. -/
theorem factors_mul {h z : W} (hw : F.IsWord [h, z]) (hh : F.len h = 1)
    (hk : F.key h < F.key (F.first z)) : F.factors (h * z) = h :: F.factors z := by
  have hz : F.Le z F.w := hw.le_w (by simp)
  obtain ⟨⟨hp, ha, hlen⟩, hs⟩ := F.factors_spec hz
  obtain ⟨l, he⟩ := F.factors_eq_cons hz (hw.1 z (by simp))
  have he' : F.len (h * z) = F.len h + F.len z := by simpa [Exact] using hw.2.1
  refine F.factors_eq (by simpa using hw.2.2) ⟨by simp [hp], ?_, by simp [hlen, he', hh, add_comm]⟩
    (List.pairwise_cons.2 ⟨fun b hb => ?_, hs⟩)
  · simpa [hh] using ha
  · rw [he] at hb hs
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [hk, hk.trans ((List.pairwise_cons.1 hs).1 b hb)]

/-- A word and its merge at the end of the descending chain of atoms at its beginning. -/
inductive Split : List W → List W → Prop
  | here {h z : W} {l : List W} : F.len h = 1 → F.key h < F.key (F.first z) →
      Split (h :: z :: l) (h * z :: l)
  | cons {p x y : W} {l m : List W} : F.len p = 1 → F.key (F.first x) ≤ F.key p →
      Split (x :: l) (y :: m) → Split (p :: x :: l) (p :: y :: m)

/-- A split keeps the product, the spelling and the first atom, and gives a word. -/
theorem Split.spec {F : Frame W} {l m : List W} (h : F.Split l m) (hl : F.IsWord l) :
    F.IsWord m ∧ m.prod = l.prod ∧ F.spelling m = F.spelling l ∧
      F.first (m.headD 1) = F.first (l.headD 1) := by
  induction h with
  | @here h z l hh hk =>
    have hf := F.factors_mul (hl.of_isInfix ⟨[], l, rfl⟩).1 hh hk
    refine ⟨IsWord.merge (a := []) hl, by simp [mul_assoc], ?_, ?_⟩
    · simp [spelling, hf, F.factors_atom (hl.le_w List.mem_cons_self) hh]
    · simp [first, hf, F.factors_atom (hl.le_w List.mem_cons_self) hh]
  | @cons p x y l m hp hk h ih =>
    obtain ⟨hm, hprod, hspell, -⟩ := ih (hl.of_isInfix (List.infix_cons (List.infix_refl _))).1
    refine ⟨⟨fun a ha => ?_, ?_, ?_⟩, by rw [List.prod_cons, hprod, ← List.prod_cons], ?_, rfl⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      exacts [hl.1 _ List.mem_cons_self, hm.1 a ha]
    · have hxl := (hl.of_isInfix (List.infix_cons (List.infix_refl _))).1.2.1
      have h1 := hl.2.1
      have h2 := hm.2.1
      rw [Exact, hprod] at h2
      rw [Exact, List.prod_cons] at h1
      rw [Exact] at hxl
      rw [Exact, List.prod_cons, hprod]
      simp only [List.map_cons, List.sum_cons] at h1 h2 hxl ⊢
      omega
    · rw [List.prod_cons, hprod, ← List.prod_cons]
      exact hl.2.2
    · simp only [spelling, List.flatMap_cons] at hspell ⊢
      rw [hspell]

/-- The head of a merge has the key of the first atom of the head of the word. -/
theorem Split.first_head {F : Frame W} {x y : W} {l m : List W} (h : F.Split (x :: l) (y :: m))
    (hl : F.IsWord (x :: l)) : F.first y = F.first x := by
  simpa using (h.spec hl).2.2.2

/-- A merge is not the word of a split. -/
theorem Split.not_split {F : Frame W} {l m k : List W} (h : F.Split l m) (hl : F.IsWord l) :
    ¬F.Split m k := by
  induction h generalizing k with
  | @here h z l hh hk =>
    intro h'
    have he : F.len (h * z) = F.len h + F.len z := by
      simpa [Exact] using (hl.of_isInfix (a := [h, z]) ⟨[], l, rfl⟩).1.2.1
    have hz := F.len_pos (hl.1 z (by simp))
    cases h' with
    | here h1 _ => omega
    | cons h1 _ _ => omega
  | @cons p x y l m hp hk h ih =>
    intro h'
    have hl' := (hl.of_isInfix (List.infix_cons (List.infix_refl _))).1
    cases h' with
    | here h1 h2 => exact h2.not_ge (by rwa [h.first_head hl'])
    | cons h1 h2 h3 => exact ih hl' h3

/-- A word splits to one merge. -/
theorem Split.right_unique {F : Frame W} {l m m' : List W} (h : F.Split l m)
    (h' : F.Split l m') : m = m' := by
  induction h generalizing m' with
  | here hh hk =>
    cases h' with
    | here => rfl
    | cons _ h2 _ => exact absurd h2 hk.not_ge
  | cons hp hk h ih =>
    cases h' with
    | here _ h2 => exact absurd hk h2.not_ge
    | cons _ _ h3 => rw [ih h3]

/-- A merge comes from one word. -/
theorem Split.left_unique {F : Frame W} {l l' m : List W} (h : F.Split l m) (h' : F.Split l' m)
    (hl : F.IsWord l) (hl' : F.IsWord l') : l = l' := by
  induction h generalizing l' with
  | @here h z l hh hk =>
    have hf := F.factors_mul (hl.of_isInfix ⟨[], l, rfl⟩).1 hh hk
    have he : F.len (h * z) = F.len h + F.len z := by
      simpa [Exact] using (hl.of_isInfix (a := [h, z]) ⟨[], l, rfl⟩).1.2.1
    have hz := F.len_pos (hl.1 z (by simp))
    generalize hg : h * z = g at h' hf he
    cases h' with
    | @here h' z' l h1 h2 =>
      have hf' := F.factors_mul (hl'.of_isInfix ⟨[], l, rfl⟩).1 h1 h2
      rw [hf] at hf'
      obtain ⟨rfl, -⟩ := List.cons.inj hf'
      simpa using hg
    | cons h1 _ _ => omega
  | @cons p x y l m hp hk h ih =>
    cases h' with
    | @here h' z' l' h1 h2 =>
      have he : F.len (h' * z') = F.len h' + F.len z' := by
        simpa [Exact] using (hl'.of_isInfix (a := [h', z']) ⟨[], _, rfl⟩).1.2.1
      have hz := F.len_pos (hl'.1 z' (by simp))
      omega
    | cons h1 h2 h3 =>
      rw [ih h3 (hl.of_isInfix (List.infix_cons (List.infix_refl _))).1
        (hl'.of_isInfix (List.infix_cons (List.infix_refl _))).1]

/-- A word is the word of a split, or its merge, or a descending chain of atoms. -/
theorem exists_split {x : W} {l : List W} (h : F.IsWord (x :: l)) :
    (∃ m, F.Split (x :: l) m) ∨ (∃ k, F.IsWord k ∧ k.prod = (x :: l).prod ∧ F.Split k (x :: l)) ∨
      ∀ a ∈ x :: l, F.len a = 1 ∧ F.key a ≤ F.key x := by
  induction l generalizing x with
  | nil =>
    by_cases hx : F.len x = 1
    · exact Or.inr (Or.inr fun a ha => by rw [List.mem_singleton.1 ha]; exact ⟨hx, le_rfl⟩)
    · exact Or.inr (Or.inl (exists_splitting h hx))
  | cons y l ih =>
    by_cases hx : F.len x = 1
    swap
    · exact Or.inr (Or.inl (exists_splitting h hx))
    by_cases hk : F.key x < F.key (F.first y)
    · exact Or.inl ⟨_, .here hx hk⟩
    rw [not_lt] at hk
    have hyl := (h.of_isInfix (List.infix_cons (List.infix_refl _))).1
    rcases ih hyl with ⟨m, hm⟩ | ⟨k, hk', hkp, hks⟩ | hdesc
    · refine Or.inl ?_
      cases hm with
      | here h1 h2 => exact ⟨_, .cons hx hk (.here h1 h2)⟩
      | cons h1 h2 h3 => exact ⟨_, .cons hx hk (.cons h1 h2 h3)⟩
    · refine Or.inr (Or.inl ?_)
      cases k with
      | nil => cases hks
      | cons z k =>
        refine ⟨x :: z :: k, ⟨fun a ha => ?_, ?_, by
          rw [List.prod_cons, hkp, ← List.prod_cons]; exact h.2.2⟩,
          by rw [List.prod_cons, hkp, ← List.prod_cons],
          .cons hx (by rwa [← hks.first_head hk']) hks⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          exacts [h.1 _ List.mem_cons_self, hk'.1 a ha]
        · have h1 := h.2.1
          have h2 := hk'.2.1
          have h3 := hyl.2.1
          rw [Exact, hkp] at h2
          rw [Exact, List.prod_cons] at h1
          rw [Exact] at h3
          rw [Exact, List.prod_cons, hkp]
          simp only [List.map_cons, List.sum_cons] at h1 h2 h3 ⊢
          omega
    · refine Or.inr (Or.inr fun a ha => ?_)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨hx, le_rfl⟩
      · refine ⟨(hdesc a ha).1, (hdesc a ha).2.trans (le_trans (le_of_eq ?_) hk)⟩
        rw [first, F.factors_atom (h.le_w (by simp)) (hdesc y List.mem_cons_self).1,
          List.headD_cons]
where
  /-- A word whose head is no atom splits it into its first atom and the rest. -/
  exists_splitting {x : W} {l : List W} (h : F.IsWord (x :: l)) (hx : ¬F.len x = 1) :
      ∃ k, F.IsWord k ∧ k.prod = (x :: l).prod ∧ F.Split k (x :: l) := by
    have hxw := h.le_w List.mem_cons_self
    have hx1 := h.1 x List.mem_cons_self
    obtain ⟨t, he⟩ := F.factors_eq_cons hxw hx1
    obtain ⟨h1, h2⟩ := F.first_spec hxw hx1
    have hpos := F.len_pos hx1
    have hz1 : (F.first x)⁻¹ * x ≠ 1 := fun h' => by
      unfold Le at h2
      rw [h', F.len_one] at h2
      omega
    have hk : F.IsWord (F.first x :: (F.first x)⁻¹ * x :: l) :=
      IsWord.subst (a := []) (b := [x]) (b' := [F.first x, (F.first x)⁻¹ * x]) h (by simp)
        (by simpa [Le] using h2) (by simpa [hz1] using F.ne_one_of_len_pos (h1 ▸ one_pos))
    refine ⟨_, hk, by simp [← mul_assoc], ?_⟩
    have hzw : F.Le ((F.first x)⁻¹ * x) F.w := hk.le_w (by simp)
    obtain ⟨⟨hp, ha, hn⟩, hs⟩ := he ▸ F.factors_spec hxw
    have hn' : t.length = F.len ((F.first x)⁻¹ * x) := by
      unfold Le at h2
      simp only [List.length_cons] at hn
      omega
    have hz : F.factors ((F.first x)⁻¹ * x) = t :=
      F.factors_eq hzw ⟨by rw [eq_inv_mul_iff_mul_eq, ← List.prod_cons]; exact hp,
        fun r hr => ha r (List.mem_cons_of_mem _ hr), hn'⟩ (List.pairwise_cons.1 hs).2
    obtain ⟨t', ht⟩ := F.factors_eq_cons hzw hz1
    have := Split.here (F := F) (l := l) h1 (z := (F.first x)⁻¹ * x) <| by
      exact (List.pairwise_cons.1 hs).1 _ (by rw [← hz, ht]; simp)
    rwa [mul_inv_cancel_left] at this

/-- Turning a full word without a late letter whose head is not near gives one without. -/
theorem not_hasLateLetter_turn {x : W} {l : List W} (h : F.IsFull (x :: l))
    (hl : ¬F.HasLateLetter (x :: l)) (hx : ¬F.Near x) : ¬F.HasLateLetter (F.turn (x :: l)) := by
  rintro ⟨y, hy, hyl⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact hl ⟨y, List.mem_cons_of_mem _ hy, hyl⟩
  rw [List.mem_singleton.1 hy] at hyl
  obtain ⟨n, hn, h0⟩ := hyl
  rw [hasIndex_shift F (h.1.le_w List.mem_cons_self)] at hn
  by_cases hp : 0 < n + F.window
  · exact hx ⟨_, hn, hp, by omega⟩
  · exact hl ⟨x, List.mem_cons_self, _, hn, by omega⟩

/-- In a full word without a late letter, the inverse shift of the last letter is neither near nor
late. -/
theorem shift_symm_last {x : W} {l : List W} (h : F.IsFull (l ++ [x]))
    (hl : ¬F.HasLateLetter (l ++ [x])) :
    ¬F.Near (F.shift.symm x) ∧ ¬F.HasLateLetter (F.shift.symm x :: l) := by
  have hxw : F.Le x F.w := h.1.le_w (by simp)
  have hn : ∀ n, F.HasIndex (F.shift.symm x) n → (F.window : ℤ) < n := fun n hn => by
    by_contra hle
    exact hl ⟨x, by simp, _, (F.hasIndex_shift_symm hxw).1 hn, by omega⟩
  refine ⟨fun ⟨n, h1, _, h3⟩ => by have := hn n h1; omega, ?_⟩
  rintro ⟨y, hy, hyl⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · obtain ⟨n, h1, h2⟩ := hyl
    have := hn n h1
    omega
  · exact hl ⟨y, by simp [hy], hyl⟩

/-- The matching: the larger word, the smaller one and what is dropped on the left. -/
inductive Matched : List W → List W → W → Prop
  | dropLast {x : W} {l : List W} : F.IsFull (l ++ [x]) → ¬F.HasLateLetter (l ++ [x]) →
      Matched (l ++ [x]) l 1
  | tail {x : W} {l : List W} : F.IsFull (x :: l) → F.HasLateLetter (x :: l) → ¬F.Near x →
      Matched (x :: l) l x
  | merge {x : W} {l m : List W} : F.IsFull (x :: l) → F.HasLateLetter (x :: l) → F.Near x →
      F.Split (x :: l) m → Matched (x :: l) m 1

/-- The larger word of a matched pair is full. -/
theorem Matched.isFull {F : Frame W} {l m : List W} {a : W} (h : F.Matched l m a) :
    F.IsFull l := by
  cases h <;> assumption

/-- The smaller word of a merge is full, with late letters and a near head. -/
theorem Split.matched_data {F : Frame W} {x : W} {l m : List W} (h : F.Split (x :: l) m)
    (hl : F.IsFull (x :: l)) (hlate : F.HasLateLetter (x :: l)) (hx : F.Near x) :
    ∃ y k, m = y :: k ∧ F.IsFull m ∧ F.HasLateLetter m ∧ F.Near y := by
  obtain ⟨hm, hp, hs, hf⟩ := h.spec hl.1
  obtain ⟨y, k, rfl⟩ := List.exists_cons_of_ne_nil (IsFull.ne_nil F.w_ne_one ⟨hm, hp.trans hl.2⟩)
  refine ⟨y, k, rfl, ⟨hm, hp.trans hl.2⟩, ?_, ?_⟩
  · rw [F.hasLateLetter_iff hm, hs, ← F.hasLateLetter_iff hl.1]
    exact hlate
  · rw [F.near_iff (hm.le_w List.mem_cons_self) (hm.1 y List.mem_cons_self),
      show F.first y = F.first x from hf,
      ← F.near_iff (hl.1.le_w List.mem_cons_self) (hl.1.1 x List.mem_cons_self)]
    exact hx

/-- The smaller word of a matched pair is a word that is not inner. -/
theorem Matched.right_spec {F : Frame W} {l m : List W} {a : W} (h : F.Matched l m a) :
    F.IsWord m ∧ ¬F.IsInner m := by
  cases h with
  | dropLast h hl =>
    obtain ⟨h1, -, h3⟩ := h.dropLast
    exact ⟨h1, by rw [IsInner, h3]; exact (F.shift_symm_last h hl).1⟩
  | tail h hl hx =>
    obtain ⟨h1, -, h3⟩ := h.tail
    exact ⟨h1, by rwa [IsInner, h3]⟩
  | merge h hl hx hs =>
    obtain ⟨y, k, -, hf, -, -⟩ := hs.matched_data h hl hx
    exact ⟨hf.1, hf.not_isInner⟩

/-- The larger word determines the smaller one. -/
theorem Matched.right_unique {F : Frame W} {l m m' : List W} {a a' : W} (h : F.Matched l m a)
    (h' : F.Matched l m' a') : m = m' ∧ a = a' := by
  generalize hl' : l = l' at h'
  cases h with
  | dropLast hf hl =>
    cases h' with
    | dropLast _ _ => exact ⟨(List.append_inj' hl' rfl).1, rfl⟩
    | tail _ h2 _ => exact absurd (hl' ▸ h2) hl
    | merge _ h2 _ _ => exact absurd (hl' ▸ h2) hl
  | tail hf hl hx =>
    cases h' with
    | dropLast _ h2 => exact absurd (hl' ▸ hl) h2
    | tail _ _ _ => exact ⟨(List.cons.inj hl').2, (List.cons.inj hl').1⟩
    | merge _ _ h3 _ => exact absurd ((List.cons.inj hl').1 ▸ h3) hx
  | merge hf hl hx hs =>
    cases h' with
    | dropLast _ h2 => exact absurd (hl' ▸ hl) h2
    | tail _ _ h3 => exact absurd ((List.cons.inj hl').1 ▸ hx) h3
    | merge _ _ _ h4 => exact ⟨(hl' ▸ hs).right_unique h4, rfl⟩

/-- The smaller word determines the larger one. -/
theorem Matched.left_unique {F : Frame W} {l l' m : List W} {a a' : W} (h : F.Matched l m a)
    (h' : F.Matched l' m a') : l = l' ∧ a = a' := by
  cases h with
  | @dropLast x _ hf hl =>
    obtain ⟨-, hne, h3⟩ := hf.dropLast
    cases h' with
    | dropLast hf' _ => rw [F.shift.symm.injective (h3.symm.trans hf'.dropLast.2.2)]; simp
    | tail hf' hl' _ =>
      rw [hf'.tail.2.2] at h3
      exact absurd (h3 ▸ hl') (F.shift_symm_last hf hl).2
    | merge hf' _ _ hs => exact absurd ((hs.spec hf'.1).2.1.trans hf'.2) hne
  | @tail x _ hf hl hx =>
    obtain ⟨-, hne, h3⟩ := hf.tail
    cases h' with
    | dropLast hf' hl' =>
      rw [hf'.dropLast.2.2] at h3
      exact absurd (h3 ▸ hl) (F.shift_symm_last hf' hl').2
    | tail hf' _ _ =>
      obtain rfl := h3.symm.trans hf'.tail.2.2
      exact ⟨rfl, rfl⟩
    | merge hf' _ _ hs => exact absurd ((hs.spec hf'.1).2.1.trans hf'.2) hne
  | merge hf hl hx hs =>
    cases h' with
    | dropLast hf' _ => exact absurd ((hs.spec hf.1).2.1.trans hf.2) hf'.dropLast.2.1
    | tail hf' _ _ => exact absurd ((hs.spec hf.1).2.1.trans hf.2) hf'.tail.2.1
    | merge hf' _ _ hs' => exact ⟨hs.left_unique hs' hf.1 hf'.1, rfl⟩

/-- The smaller word of a pair is not the larger word of one. -/
theorem Matched.not_matched {F : Frame W} {l m k : List W} {a b : W} (h : F.Matched l m a) :
    ¬F.Matched m k b := fun h' => by
  cases h with
  | dropLast hf _ => exact hf.dropLast.2.1 h'.isFull.2
  | tail hf _ _ => exact hf.tail.2.1 h'.isFull.2
  | merge hf hl hx hs =>
    obtain ⟨y, t, rfl, -, hl', hy'⟩ := hs.matched_data hf hl hx
    generalize ht : y :: t = t' at h' hs
    cases h' with
    | dropLast _ h2 => exact h2 (ht ▸ hl')
    | tail _ _ h3 => exact h3 ((List.cons.inj ht).1 ▸ hy')
    | merge _ _ _ h4 => exact hs.not_split hf.1 h4

/-- Every word that is not inner is matched. -/
theorem exists_matched {l : List W} (h : F.IsWord l) (hi : ¬F.IsInner l) :
    (∃ m a, F.Matched l m a) ∨ ∃ k a, F.Matched k l a := by
  by_cases hp : l.prod = F.w
  · have hf : F.IsFull l := ⟨h, hp⟩
    by_cases hl : F.HasLateLetter l
    swap
    · obtain ⟨k, x, rfl⟩ : ∃ k x, l = k ++ [x] :=
        ⟨_, _, (List.dropLast_concat_getLast (hf.ne_nil F.w_ne_one)).symm⟩
      exact Or.inl ⟨k, 1, .dropLast hf hl⟩
    obtain ⟨x, k, rfl⟩ := List.exists_cons_of_ne_nil (hf.ne_nil F.w_ne_one)
    by_cases hx : F.Near x
    swap
    · exact Or.inl ⟨k, x, .tail hf hl hx⟩
    rcases F.exists_split h with ⟨m, hm⟩ | ⟨j, hj, hjp, hjs⟩ | hdesc
    · exact Or.inl ⟨m, 1, .merge hf hl hx hm⟩
    · rcases j with _ | ⟨z, j⟩
      · cases hjs
      have hfz : F.IsFull (z :: j) := ⟨hj, hjp.trans hp⟩
      refine Or.inr ⟨z :: j, 1, .merge hfz ?_ ?_ hjs⟩
      · rw [F.hasLateLetter_iff hj, ← (hjs.spec hj).2.2.1, ← F.hasLateLetter_iff h]
        exact hl
      · rw [F.near_iff (hj.le_w List.mem_cons_self) (hj.1 z List.mem_cons_self),
          ← hjs.first_head hj,
          ← F.near_iff (h.le_w List.mem_cons_self) (h.1 x List.mem_cons_self)]
        exact hx
    · exfalso
      obtain ⟨g, hg, hc⟩ := (F.hasLateLetter_iff h).1 hl
      obtain ⟨a, ha, hga⟩ := List.mem_flatMap.1 hg
      rw [F.factors_atom (h.le_w ha) (hdesc a ha).1, List.mem_singleton] at hga
      subst hga
      have h1 := hc.trans (F.class_mono (hdesc g ha).2)
      have h2 := (F.near_iff (h.le_w List.mem_cons_self) (h.1 x List.mem_cons_self)).1 hx
      rw [first, F.factors_atom (h.le_w List.mem_cons_self) (hdesc x List.mem_cons_self).1,
        List.headD_cons, Prod.Lex.le_iff] at h2
      simp only [ofLex_toLex] at h2
      omega
  · have hf := h.complete hp
    by_cases hl : F.HasLateLetter (F.w * l.prod⁻¹ :: l)
    · exact Or.inr ⟨_, _, .tail hf hl hi⟩
    · exact Or.inr ⟨_, _, .dropLast hf.turn (F.not_hasLateLetter_turn hf hl hi)⟩

end GarsideBaxter.Retraction.Frame
