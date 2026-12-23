/-
The list of Jones' normal forms.
-/
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Published2.JonesNormalForm

/-!
# Jones' normal forms

The proof that the Temperley–Lieb algebra is presented by its generators lists the products of
descending runs of the generators (`TemperleyLiebB.JonesForm.words`).  They are the products along
the official words in Jones' normal form, and the list has each of these words once.
-/

namespace Published2.Links.TemperleyLieb

open JonesNormalForm TemperleyLiebB.JonesForm

/-- The word `m, m - 1, …, k`. -/
private abbrev run (m k : ℕ) : List ℕ := (List.range' k (m + 1 - k)).reverse

/-- The last letter of a run. -/
private theorem getLast?_append_run {m k : ℕ} (h : k ≤ m) (v : List ℕ) :
    (v ++ run m k).getLast? = some k := by
  obtain ⟨l, hl⟩ : ∃ l, m + 1 - k = l + 1 := ⟨m - k, by omega⟩
  simp [hl, List.range'_succ]

/-- The last indices of the runs of a normal form are below `k` as soon as its last index is. -/
private theorem forall_getLast?_iff {r : List (ℕ × ℕ)} {k : ℕ} (h1 : ∀ p ∈ r, p.2 ≤ p.1)
    (h2 : r.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2) :
    (∀ i ∈ (r.flatMap fun p => run p.1 p.2).getLast?, i < k) ↔ ∀ p ∈ r, p.2 < k := by
  rcases List.eq_nil_or_concat' r with rfl | ⟨r, p, rfl⟩
  · simp
  · have h3 := (List.pairwise_append.1 h2).2.2
    rw [List.flatMap_append, List.flatMap_singleton, getLast?_append_run (h1 p (by simp))]
    simp only [Option.mem_def, Option.some.injEq, forall_eq', List.mem_append, List.mem_singleton]
    exact ⟨fun h q hq => hq.elim (fun hq => (h3 q hq p (by simp)).2.trans h) fun hq => hq ▸ h,
      fun h => h p (.inr rfl)⟩

/-- A normal form in one more generator does not have the new generator, or has it once, as the
first letter of its last run. -/
private theorem isNormalForm_succ_iff {m : ℕ} {w : List ℕ} :
    IsNormalForm (m + 1) w ↔ IsNormalForm m w ∨
      ∃ k ≤ m, ∃ v, (IsNormalForm m v ∧ ∀ i ∈ v.getLast?, i < k) ∧ v ++ run m k = w := by
  constructor
  · rintro ⟨r, h1, h2, rfl⟩
    rcases List.eq_nil_or_concat' r with rfl | ⟨r, p, rfl⟩
    · exact .inl ⟨[], by simp, by simp, rfl⟩
    have h3 := (List.pairwise_append.1 h2).2.2
    have h4 := (List.pairwise_append.1 h2).1
    have hp := h1 p (by simp)
    have hr : ∀ q ∈ r, q.2 ≤ q.1 ∧ q.1 < p.1 := fun q hq =>
      ⟨(h1 q (by simp [hq])).1, (h3 q hq p (by simp)).1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp.2 with h | rfl
    · refine .inl ⟨_, fun q hq => ?_, h2, rfl⟩
      rcases List.mem_append.1 hq with hq | hq
      · exact ⟨(hr q hq).1, (hr q hq).2.trans h⟩
      · rw [List.mem_singleton.1 hq]
        exact ⟨hp.1, h⟩
    · refine .inr ⟨p.2, hp.1, _, ⟨⟨r, hr, h4, rfl⟩, ?_⟩, by
        rw [List.flatMap_append, List.flatMap_singleton]⟩
      exact (forall_getLast?_iff (fun q hq => (hr q hq).1) h4).2 fun q hq => (h3 q hq p (by simp)).2
  · rintro (⟨r, h1, h2, rfl⟩ | ⟨k, hk, _, ⟨⟨r, h1, h2, rfl⟩, h3⟩, rfl⟩)
    · exact ⟨r, fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.trans m.lt_succ_self⟩, h2, rfl⟩
    · have h4 := (forall_getLast?_iff (fun q hq => (h1 q hq).1) h2).1 h3
      refine ⟨r ++ [(m, k)], ?_, List.pairwise_append.2 ⟨h2, by simp, ?_⟩, by
        rw [List.flatMap_append, List.flatMap_singleton]⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact ⟨(h1 p hp).1, (h1 p hp).2.trans m.lt_succ_self⟩
        · rw [List.mem_singleton.1 hp]
          exact ⟨hk, m.lt_succ_self⟩
      · intro p hp q hq
        rw [List.mem_singleton.1 hq]
        exact ⟨(h1 p hp).2, h4 p hp⟩

/-- The letters of a normal form in `m` generators are below `m`. -/
private theorem lt_of_mem {m : ℕ} {w : List ℕ} (h : IsNormalForm m w) {i : ℕ} (hi : i ∈ w) :
    i < m := by
  obtain ⟨r, h1, -, rfl⟩ := h
  obtain ⟨p, hp, hi⟩ := List.mem_flatMap.1 hi
  have := h1 p hp
  have := List.mem_range'_1.1 (List.mem_reverse.1 hi)
  omega

/-- The descending product of the proofs is the product along a run. -/
private theorem desc_eq {A : Type*} [Semiring A] (a : ℕ → A) (k l : ℕ) :
    desc a k l = ((List.range' k l).reverse.map a).prod := by
  induction l with
  | zero => rfl
  | succ l ih => rw [desc_succ, ih, List.range'_concat]; simp

/-- **The words of the proofs are the official words in Jones' normal form.**  For all elements
`a i` of a semiring the list `TemperleyLiebB.JonesForm.words a m b` consists of the products along
the words in normal form in the first `m` generators whose last index is below `b`, and has each of
these words once.  For `b = m` this is no condition on the last index. -/
theorem exists_words_eq_map {A : Type*} [Semiring A] (a : ℕ → A) (m b : ℕ) :
    ∃ l : List (List ℕ), l.Nodup ∧ (∀ w, w ∈ l ↔ IsNormalForm m w ∧ ∀ i ∈ w.getLast?, i < b) ∧
      words a m b = l.map fun w => (w.map a).prod := by
  induction m generalizing b with
  | zero =>
    refine ⟨[[]], by simp, fun w => ?_, by simp [words_zero]⟩
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨[], by simp, by simp, rfl⟩, by simp⟩
    · rintro ⟨⟨r, h1, -, rfl⟩, -⟩
      rcases r with _ | ⟨p, r⟩
      · rfl
      · exact absurd (h1 p (by simp)).2 (by omega)
  | succ m ih =>
    choose l hl h using ih
    refine ⟨l b ++ (List.range (min b (m + 1))).flatMap fun k => (l k).map (· ++ run m k),
      ?_, fun w => ?_, ?_⟩
    · refine (hl b).append (List.nodup_flatMap.2 ⟨fun k _ =>
        (hl k).map fun v v' hv => List.append_cancel_right hv, ?_⟩) ?_
      · refine List.nodup_range.imp_of_mem fun {k k'} hk hk' hne w hw hw' => hne ?_
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
        obtain ⟨v', -, hv'⟩ := List.mem_map.1 hw'
        rw [List.mem_range] at hk hk'
        have h1 := getLast?_append_run (m := m) (k := k) (by omega) v
        rw [← hv', getLast?_append_run (by omega)] at h1
        exact (Option.some.inj h1).symm
      · intro w hw hw'
        obtain ⟨k, hk, hw'⟩ := List.mem_flatMap.1 hw'
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw'
        rw [List.mem_range] at hk
        exact lt_irrefl m (lt_of_mem (((h b).1 _).1 hw).1
          (List.mem_append_right v (List.mem_reverse.2 (List.mem_range'_1.2 (by omega)))))
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, (h _).1,
        isNormalForm_succ_iff, or_and_right]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨k, hk, v, hv, rfl⟩
        refine ⟨⟨k, by omega, v, hv, rfl⟩, fun i hi => ?_⟩
        rw [getLast?_append_run (by omega)] at hi
        obtain rfl := Option.some.inj hi
        omega
      · rintro ⟨⟨k, hk, v, hv, rfl⟩, hb⟩
        have := hb k (getLast?_append_run hk v)
        exact ⟨k, by omega, v, hv, rfl⟩
    · rw [words_succ, List.map_append, List.map_flatMap, (h b).2]
      refine congrArg _ (List.flatMap_congr fun k _ => ?_)
      rw [(h k).2, List.map_map, List.map_map, desc_eq]
      exact List.map_congr_left fun v _ => by simp

end Published2.Links.TemperleyLieb
