import Canon.Lemmas.GarsideBaxter.Retraction.Scan
import Canon.Lemmas.GarsideBaxter.Retraction.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The matching has no infinite descent

Along an alternating step, that is, from the larger word of a pair to another of its faces that is
the smaller word of a pair and up to the larger word of that pair, a rank in natural numbers
decreases: the words without late letters come above those with one; the former go down by the
number of turns until a late letter appears, the latter by the distance of the largest index at
most zero from zero, the distance of its last place from the end, and the places of the descending
chain at the beginning.

* `GarsideBaxter.Retraction.Frame.Face`: the faces of a word, with what they drop on the left.
* `GarsideBaxter.Retraction.Frame.rank`: the rank.
* `GarsideBaxter.Retraction.Frame.rank_lt`: it decreases along alternating steps.
-/

namespace GarsideBaxter.Retraction.Frame

variable {W : Type*} [Group W] (F : Frame W)

/-- The faces of a word, with what they drop on the left. -/
inductive Face : List W → List W → W → Prop
  | dropFirst {x : W} {l : List W} : Face (x :: l) l x
  | dropLast {x : W} {l : List W} : Face (l ++ [x]) l 1
  | merge {a c : List W} {x y : W} : Face (a ++ x :: y :: c) (a ++ (x * y) :: c) 1

/-- The keys of the spelling of a word. -/
noncomputable def keys (l : List W) : List (ℤ ×ₗ ℤ) := (F.spelling l).map F.key

/-- The spelling of a list in the interval factorises its product in the sum of the lengths. -/
theorem spelling_spec {k : List W} (hk : ∀ x ∈ k, F.Le x F.w) : (F.spelling k).prod = k.prod ∧
    (∀ r ∈ F.spelling k, F.len r = 1) ∧ (F.spelling k).length = (k.map F.len).sum := by
  induction k with
  | nil => exact ⟨rfl, by simp [spelling], rfl⟩
  | cons x k ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun y hy => hk y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨hp, ha, hn⟩, -⟩ := F.factors_spec (hk x List.mem_cons_self)
    simp only [spelling, List.flatMap_cons] at h1 h2 h3 ⊢
    refine ⟨by rw [List.prod_append, hp, h1, List.prod_cons], fun r hr => ?_, by simp [hn, h3]⟩
    exact (List.mem_append.1 hr).elim (ha r) (h2 r)

/-- The spelling of a full word factorises the top. -/
theorem IsFull.spelling_spec {F : Frame W} {l : List W} (hl : F.IsFull l) :
    IsFactorisation F.len F.w (F.spelling l) := by
  obtain ⟨h1, h2, h3⟩ := F.spelling_spec fun x hx => hl.1.le_w hx
  exact ⟨h1.trans hl.2, h2, h3.trans (by rw [← hl.2]; exact hl.1.2.1.symm)⟩

open Classical in
/-- The turns until a late letter appears. -/
noncomputable def steps (l : List W) : ℕ :=
  if h : ∃ k, F.HasLateLetter (F.turn^[k] l) then Nat.find h else 0

/-- The distances of the largest key from the bound and of its last place from the end, and the
places along the descending chain. -/
noncomputable def lateRank (l : List W) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex ((F.keys l).maximum.recBotCoe 0 fun k => (-(ofLex k).2).toNat,
    toLex (F.len F.w - (F.keys l).maximum.recBotCoe 0 fun k => lastPos k (F.keys l),
      F.scan (F.len F.w) l))

open Classical in
/-- The rank of a full word. -/
noncomputable def rank (l : List W) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (if F.HasLateLetter l then (0, F.lateRank l) else (1, toLex (F.steps l, toLex (0, 0))))

/-- The largest key of a late word. -/
theorem exists_top {l : List W} (hl : F.IsWord l) (hlate : F.HasLateLetter l) :
    ∃ n : ℤ, n ≤ 0 ∧ (F.keys l).maximum = ↑(toLex ((2 : ℤ), n)) := by
  obtain ⟨g, hg, hc⟩ := (F.hasLateLetter_iff hl).1 hlate
  have hle := List.le_maximum_of_mem' (List.mem_map_of_mem (f := F.key) hg)
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1
    (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot) hle)
  rw [← hk, WithBot.coe_le_coe] at hle
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.maximum_mem hk.symm)
  obtain ⟨n, hn, h0⟩ := F.two_le_key_iff.1 (hc.trans (F.class_mono hle))
  exact ⟨n, h0, by rw [keys, ← hk, F.key_of_index hn, if_neg (not_lt.2 h0)]⟩

/-- A better score, or as good a score and a smaller scan, gives a smaller rank. -/
theorem rank_lt_of_score {l l' : List W} (hl : F.IsFull l) (hl' : F.IsFull l')
    (h : F.HasLateLetter l) (h' : F.HasLateLetter l')
    (hs : score (F.keys l') < score (F.keys l) ∨ score (F.keys l') ≤ score (F.keys l) ∧
      F.scan (F.len F.w) l' < F.scan (F.len F.w) l) : F.rank l' < F.rank l := by
  obtain ⟨n, h0, hn⟩ := F.exists_top hl.1 h
  obtain ⟨n', h0', hn'⟩ := F.exists_top hl'.1 h'
  have hlast := lastPos_lt (List.maximum_mem hn')
  rw [show (F.keys l').length = F.len F.w by simp [keys, hl'.spelling_spec.2.2]] at hlast
  simp only [score, hn, hn', Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex,
    WithBot.recBotCoe_coe, OrderDual.toDual_lt_toDual, OrderDual.toDual_le_toDual,
    WithBot.coe_lt_coe, WithBot.coe_inj, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, true_and, lt_self_iff_false, false_or] at hs
  rw [rank, rank, if_pos h, if_pos h', Prod.Lex.toLex_lt_toLex]
  refine Or.inr ⟨rfl, ?_⟩
  simp only [lateRank, hn, hn', WithBot.recBotCoe_coe, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  rcases hs with (hs | ⟨rfl, hs⟩) | ⟨hs | ⟨rfl, hs⟩, hk⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
  · exact Or.inl (by omega)
  · rcases hs.lt_or_eq with hs | hs
    · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨by rw [hs], hk⟩⟩

/-- Iterated turns shift every letter by periods. -/
theorem iterate_turn_mul (l : List W) (j : ℕ) :
    F.turn^[l.length * j] l = l.map (F.shift : W → W)^[j] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := F.iterate_turn_append (l.map (F.shift : W → W)^[j]) []
    simp only [List.append_nil, List.nil_append, List.length_map, List.map_map] at h
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, h,
      ← Function.iterate_succ']

/-- Iterated shifts lower the indices by multiples of the window. -/
theorem hasIndex_iterate_shift {x : W} (hx : F.Le x F.w) {n : ℤ} (h : F.HasIndex x n) (j : ℕ) :
    F.Le ((F.shift : W → W)^[j] x) F.w ∧
      F.HasIndex ((F.shift : W → W)^[j] x) (n - j * F.window) := by
  induction j with
  | zero => simpa using ⟨hx, h⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨F.shift_le_w_iff.2 ih.1, (F.hasIndex_shift ih.1).2 ?_⟩
    convert ih.2 using 1
    push_cast
    ring

/-- Some turn of a full word has a late letter. -/
theorem exists_turn_late {l : List W} (hl : F.IsFull l) :
    ∃ k, F.HasLateLetter (F.turn^[k] l) := by
  have hfac := hl.spelling_spec
  obtain ⟨g, hg, hsome⟩ := F.exists_index _ hfac
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨x, hx, hgx⟩ := List.mem_flatMap.1 hg
  have hxw := hl.1.le_w hx
  obtain ⟨hf, -⟩ := F.factors_spec hxw
  have hgle : F.Le g x := hf.1 ▸ (F.isWord_of_isFactorisation hxw hf).le_prod hgx
  obtain ⟨-, hj⟩ := F.hasIndex_iterate_shift hxw ⟨g, hf.2.1 g hgx, hgle, hn⟩ n.toNat
  refine ⟨l.length * n.toNat, (F.shift : W → W)^[n.toNat] x, ?_, _, hj, ?_⟩
  · rw [iterate_turn_mul]
    exact List.mem_map_of_mem hx
  · have := Int.self_le_toNat n
    have := F.window_pos
    nlinarith

/-- Turning a word without a late letter to another one lowers the steps. -/
theorem steps_turn_lt {l : List W} (hl : F.IsFull l) (h : ¬F.HasLateLetter l) :
    F.steps (F.turn l) < F.steps l := by
  classical
  rw [steps, steps, dif_pos (F.exists_turn_late hl.turn), dif_pos (F.exists_turn_late hl)]
  have hs := Nat.find_spec (F.exists_turn_late hl)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find (F.exists_turn_late hl) = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => h ?_
    rwa [h0] at hs
  rw [hk, Nat.lt_succ_iff]
  refine Nat.find_min' _ ?_
  rwa [hk, Function.iterate_succ_apply] at hs

/-- Merging two neighbours does not make the score worse. -/
theorem score_merge_le {a c : List W} {x y : W} (hw : F.IsWord (a ++ x :: y :: c)) :
    score (F.keys (a ++ (x * y) :: c)) ≤ score (F.keys (a ++ x :: y :: c)) := by
  obtain ⟨hxy, hlen, hle⟩ := hw.pair
  obtain ⟨hspec, hsort⟩ := F.factors_spec hle
  obtain ⟨hp, ha, hn⟩ := F.spelling_spec (k := [x, y]) fun z hz => hxy.le_w hz
  have hfac : IsFactorisation F.len (x * y) (F.factors x ++ F.factors y) :=
    ⟨by simpa [spelling] using hp, by simpa [spelling] using ha,
      by simpa [spelling, hlen] using hn⟩
  have hne' : x * y ≠ 1 := F.ne_one_of_len_pos (by
    have := F.len_pos (hxy.1 x (by simp))
    omega)
  obtain ⟨t, g, he⟩ : ∃ t g, F.factors (x * y) = t ++ [g] :=
    ⟨_, _, (List.dropLast_concat_getLast (F.factors_ne_nil hle hne')).symm⟩
  simp only [keys, spelling, List.flatMap_append, List.flatMap_cons, List.map_append, he,
    List.map_cons, List.map_nil]
  rw [he] at hsort
  simp only [← List.append_assoc]
  rw [List.append_assoc (List.map _ _) _ [F.key g],
    List.append_assoc (List.map _ _) (List.map _ (F.factors x)) (List.map _ (F.factors y))]
  refine score_segment_le ?_ ?_
  · have h1 := hspec.2.2
    have h2 := hfac.2.2
    rw [he] at h1
    simp at h1 h2 ⊢
    omega
  · intro k hk
    rw [← List.map_append] at hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hk
    have hrle : F.Le r (x * y) :=
      hfac.1 ▸ (F.isWord_of_isFactorisation hle hfac).le_prod hr
    exact F.le_last _ g t r hle (he ▸ hspec) hsort (hfac.2.1 r hr) hrle

/-- Moving, unshifted, the last letter of a late full word to the front gives a late word with
better score, unless the moved letter is near. -/
theorem score_turn_back_lt {x : W} {l : List W} (hf : F.IsFull (l ++ [x]))
    (hl : F.HasLateLetter (l ++ [x])) (hn : ¬F.Near (F.shift.symm x)) :
    F.HasLateLetter (F.shift.symm x :: l) ∧
      score (F.keys (F.shift.symm x :: l)) < score (F.keys (l ++ [x])) := by
  have hxw : F.Le x F.w := hf.1.le_w (by simp)
  have hx1 : x ≠ 1 := hf.1.1 x (by simp)
  have hsx := F.shift_symm_le_w hxw
  -- an index at most zero below `x` stays one below the shifted letter
  have hstay : ∀ n ≤ 0, F.HasIndex x n →
      F.HasIndex (F.shift.symm x) (n + F.window) ∧ n + F.window ≤ 0 := fun n h0 hn' => by
    have h1 : F.HasIndex (F.shift.symm x) (n + F.window) :=
      (F.hasIndex_shift_symm hxw).2 (by simpa using hn')
    exact ⟨h1, not_lt.1 fun hp => hn ⟨_, h1, hp, by omega⟩⟩
  obtain ⟨v, hv, hvl⟩ := hl
  have hlate : F.HasLateLetter (F.shift.symm x :: l) := by
    rcases List.mem_append.1 hv with hv | hv
    · exact ⟨v, List.mem_cons_of_mem _ hv, hvl⟩
    · rw [List.mem_singleton.1 hv] at hvl
      obtain ⟨n, hn', h0⟩ := hvl
      exact ⟨_, List.mem_cons_self, _, (hstay n h0 hn').1, (hstay n h0 hn').2⟩
  refine ⟨hlate, ?_⟩
  obtain ⟨g, hg, hc⟩ := (F.hasLateLetter_iff hf.1).1 ⟨v, hv, hvl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ ×ₗ ℤ, (F.keys (l ++ [x])).maximum = ↑r := by
    refine ⟨_, (WithBot.coe_unbot _ fun h => ?_).symm⟩
    have := List.le_maximum_of_mem' (List.mem_map_of_mem (f := F.key) hg)
    rw [show F.keys (l ++ [x]) = List.map F.key (F.spelling (l ++ [x])) from rfl] at h
    rw [h] at this
    exact absurd this (by simp)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.maximum_mem hr)
  have hcq : 2 ≤ (ofLex (F.key q)).1 := by
    have := List.le_maximum_of_mem' (List.mem_map_of_mem (f := F.key) hg)
    rw [show (List.map F.key (F.spelling (l ++ [x]))).maximum = _ from hr, WithBot.coe_le_coe]
      at this
    exact hc.trans (F.class_mono this)
  have hspell : F.spelling (l ++ [x]) = F.spelling l ++ F.factors x := by simp [spelling]
  have hspell' : F.spelling (F.shift.symm x :: l) = F.factors (F.shift.symm x) ++ F.spelling l := by
    simp [spelling]
  refine score_lt_of_top hr ?_
  by_cases hin : F.key q ∈ (F.factors x).map F.key
  · obtain ⟨p, hp, hpq⟩ := List.mem_map.1 hin
    obtain ⟨n, hn', h0⟩ := F.two_le_key_iff.1 (hpq ▸ hcq)
    obtain ⟨hfx, -⟩ := F.factors_spec hxw
    obtain ⟨⟨r, hr1, hr2, hr3⟩, h1⟩ := hstay n h0 ⟨p, hfx.2.1 p hp,
      hfx.1 ▸ (F.isWord_of_isFactorisation hxw hfx).le_prod hp, hn'⟩
    obtain ⟨q', hq', hle⟩ := F.exists_key_le hsx hr1 hr2
    refine Or.inl ⟨F.key q', List.mem_map_of_mem (hspell' ▸ List.mem_append_left _ hq'),
      lt_of_lt_of_le ?_ hle⟩
    rw [← hpq, F.key_of_index hn', F.key_of_index hr3, if_neg (by omega), if_neg (by omega)]
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by have := F.window_pos; omega⟩)
  · have hql : F.key q ∈ (F.spelling l).map F.key := by
      rw [hspell, List.mem_append] at hq
      rcases hq with hq | hq
      exacts [List.mem_map_of_mem hq, absurd (List.mem_map_of_mem hq) hin]
    refine Or.inr ⟨?_, ?_⟩
    · simp only [keys, hspell', List.map_append, List.mem_append]
      exact Or.inr hql
    · simp only [keys, hspell, hspell', List.map_append]
      rw [lastPos_append_mem _ hql, lastPos_append_notMem _ hin]
      have := List.length_pos_of_ne_nil (F.factors_ne_nil hsx
        (mt (map_eq_one_iff _ F.shift.symm.injective).1 hx1))
      rw [List.length_map]
      omega

/-- **The rank decreases along alternating steps.** -/
theorem rank_lt {l m l' m' : List W} {a a' b : W} (h : F.Matched l m a) (hface : Face l m' a')
    (h' : F.Matched l' m' b) (hne : ¬(m' = m ∧ a' = a)) : F.rank l' < F.rank l := by
  have hl := h.isFull
  obtain ⟨hm', hni⟩ := h'.right_spec
  cases hface with
  | dropFirst =>
    obtain ⟨-, -, hx⟩ := hl.tail
    have hnear : ¬F.Near a' := fun hn => hni (by rwa [IsInner, hx])
    by_cases hlate : F.HasLateLetter (a' :: m')
    · obtain ⟨rfl, rfl⟩ := h.right_unique (.tail hl hlate hnear)
      exact absurd ⟨rfl, rfl⟩ hne
    · obtain ⟨rfl, -⟩ := h'.left_unique
        (.dropLast (x := F.shift a') (l := m') hl.turn (F.not_hasLateLetter_turn hl hlate hnear))
      have hnl : ¬F.HasLateLetter (m' ++ [F.shift a']) := F.not_hasLateLetter_turn hl hlate hnear
      rw [rank, rank, if_neg hlate, if_neg hnl]
      exact Prod.Lex.toLex_lt_toLex.2
        (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl (F.steps_turn_lt hl hlate))⟩)
  | @dropLast x k =>
    obtain ⟨hk, hkw, hx⟩ := hl.dropLast
    have hnear : ¬F.Near (F.shift.symm x) := fun hn => hni (by rwa [IsInner, hx])
    by_cases hlate : F.HasLateLetter (m' ++ [x])
    · obtain ⟨hlate', hs⟩ := F.score_turn_back_lt hl hlate hnear
      have hfull : F.IsFull (F.shift.symm x :: m') := hx ▸ hk.complete hkw
      obtain ⟨rfl, -⟩ := h'.left_unique (.tail hfull hlate' hnear)
      exact F.rank_lt_of_score hl hfull hlate hlate' (Or.inl hs)
    · obtain ⟨rfl, rfl⟩ := h.right_unique (.dropLast hl hlate)
      exact absurd ⟨rfl, rfl⟩ hne
  | @merge p c x y =>
    have hprod : (p ++ (x * y) :: c).prod = F.w := by rw [← hl.2]; simp [mul_assoc]
    generalize hm'' : p ++ (x * y) :: c = n at h' hm' hni hne
    cases h' with
    | dropLast hf' _ => exact absurd (hm'' ▸ hprod) hf'.dropLast.2.1
    | tail hf' _ _ => exact absurd (hm'' ▸ hprod) hf'.tail.2.1
    | @merge z k n hf' hlate' hnear' hs' =>
      subst hm''
      by_cases hlate : F.HasLateLetter (p ++ x :: y :: c)
      swap
      · rw [rank, rank, if_neg hlate, if_pos hlate']
        exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (show (0 : ℕ) < 1 from one_pos))
      refine F.rank_lt_of_score hl hf' hlate hlate' (Or.inr ?_)
      have hkeys : F.keys (z :: k) = F.keys (p ++ (x * y) :: c) := by
        rw [keys, keys, (hs'.spec hf'.1).2.2.1]
      refine ⟨hkeys ▸ F.score_merge_le hl.1, ?_⟩
      rw [hs'.scan_eq hf'.1]
      obtain ⟨v, q, hvq, hfull, -, hv⟩ := hs'.matched_data hf' hlate' hnear'
      rw [F.near_iff (hfull.1.le_w (hvq ▸ List.mem_cons_self))
        (hfull.1.1 v (hvq ▸ List.mem_cons_self))] at hv
      generalize hsrc : p ++ x :: y :: c = src at h hl
      cases h with
      | dropLast _ h2 => exact absurd (hsrc ▸ hlate) h2
      | @tail v₀ q₀ hf₀ _ h3 =>
        rw [F.near_iff (hl.1.le_w List.mem_cons_self) (hl.1.1 _ List.mem_cons_self)] at h3
        have hpos : F.len F.w ≠ 0 := mt (F.eq_one_of_len _) F.w_ne_one
        obtain ⟨L, hL⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
        rw [hvq, hL]
        exact F.scan_lt_scan L (F.place_lt ((lt_of_not_ge h3).trans_le' hv) hv)
      | @merge v₀ q₀ _ _ _ h3 hs =>
        rw [F.near_iff (hl.1.le_w List.mem_cons_self) (hl.1.1 _ List.mem_cons_self)] at h3
        rw [← hsrc] at hl hs ⊢
        exact F.scan_merge_lt hl.1 hl.1.length_le hs (by simpa [hsrc] using h3) hf'.1 hs'
          fun he => hne ⟨he, rfl⟩

end GarsideBaxter.Retraction.Frame
