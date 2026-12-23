/-
Knuth–Bendix completion of string rewriting systems leads to a complete system, and finds every
finite one.
-/
import Canon.Lemmas.List.Shortlex
import Canon.Logic.Relation.Rewriting
import Canon.Published3.GroupTheory.StringRewriting

/-!
# Knuth–Bendix completion

A string rewriting system whose rules replace words by smaller ones terminates.  It is confluent if
the two words of each critical pair are joined.  Completion adds rules until this holds, so its
result is confluent.  The procedure stops as soon as there is some finite confluent system with the
same relations for the given ordering of the words, and its result is then the one such system
without superfluous rules.

## Main results

* `Published3.StringRewritingSystem.confluent_of_locallyConfluent`: Newman's lemma.
* `Published3.StringRewritingSystem.join_of_criticalPair`: the critical pair lemma.
* `Published3.StringRewritingSystem.isCompleteFor_of_mem_complete`: completion leads to a complete
  system.
* `Published3.StringRewritingSystem.IsCompleteFor.dom_complete`: it finds every finite one.
* `Published3.StringRewritingSystem.IsCompleteFor.exists_mem_complete`: its result is determined.
-/

namespace Published3.StringRewritingSystem

open Relation StateTransition

/-- **Newman's lemma.** A terminating relation that is locally confluent is confluent. -/
theorem confluent_of_locallyConfluent {β : Type*} {r : β → β → Prop} (ht : Terminating r)
    (hl : LocallyConfluent r) : Confluent r := by
  have key : ∀ a b c, ReflTransGen r a b → ReflTransGen r a c → Join (ReflTransGen r) b c := by
    intro a
    induction a using ht.induction with
    | h a ih =>
      intro b c hb hc
      rcases hb.cases_head with rfl | ⟨a₁, h₁, hb⟩
      · exact ⟨c, hc, .refl⟩
      rcases hc.cases_head with rfl | ⟨a₂, h₂, hc⟩
      · exact ⟨b, .refl, .head h₁ hb⟩
      obtain ⟨d, hd₁, hd₂⟩ := hl a a₁ a₂ h₁ h₂
      obtain ⟨e, he, hde⟩ := ih a₁ h₁ b d hb hd₁
      obtain ⟨f, hf, hef⟩ := ih a₂ h₂ c e hc (hd₂.trans hde)
      exact ⟨f, he.trans hef, hf⟩
  exact fun a b h => (equivalence_join key).eqvGen_iff.1
    (h.mono fun x y h => ⟨y, .single h, .refl⟩)

variable {α : Type*} {R S S' T : StringRewritingSystem α} {u v w : List α}

/-! ### Reductions -/

/-- Reductions may be done inside a longer word. -/
theorem Step.append (h : R.Step u v) (x y : List α) : R.Step (x ++ u ++ y) (x ++ v ++ y) := by
  obtain ⟨s, hs, a, b, rfl, rfl⟩ := h
  exact ⟨s, hs, x ++ a, b ++ y, by simp, by simp⟩

/-- Each rule reduces its left side to its right side. -/
theorem Step.of_mem {s : List α × List α} (h : s ∈ R) : R.Step s.1 s.2 :=
  ⟨s, h, [], [], by simp, by simp⟩

/-- A reduction in a system is one in every larger system. -/
theorem Step.mono (h : R ⊆ S) (huv : R.Step u v) : S.Step u v := by
  obtain ⟨s, hs, h'⟩ := huv
  exact ⟨s, h hs, h'⟩

/-- Equivalent words are equivalent inside a longer word. -/
theorem eqvGen_context (h : EqvGen R.Step u v) (x y : List α) :
    EqvGen R.Step (x ++ u ++ y) (x ++ v ++ y) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.append x y)
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

/-! ### Leftmost rewriting -/

section Leftmost

variable [DecidableEq α]

/-- A leftmost step is a reduction, and no rule applies further left. -/
theorem exists_of_leftmostStep (h : R.leftmostStep w = some v) :
    ∃ s ∈ R, ∃ x y, w = x ++ s.1 ++ y ∧ v = x ++ s.2 ++ y ∧
      ∀ t ∈ R, ∀ x' y', w = x' ++ t.1 ++ y' → x.length ≤ x'.length := by
  obtain ⟨l₁, i, l₂, hl, hi, hn⟩ := List.findSome?_eq_some_iff.1 h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hi
  have hp : s.1 <+: w.drop i := by simpa using List.find?_some hs
  have hi : i ≤ w.length := by
    have : i ∈ List.range (w.length + 1) := hl ▸ by simp
    simpa [Nat.lt_succ_iff] using this
  obtain ⟨y, hy⟩ := hp
  refine ⟨s, List.mem_of_find?_eq_some hs, w.take i, y, ?_, ?_, fun t ht x' y' hw => ?_⟩
  · rw [List.append_assoc, hy, List.take_append_drop]
  · rw [← List.drop_drop, ← hy, List.drop_left]
  · rw [List.length_take, min_eq_left hi]
    by_contra! hx
    have hm : x'.length ∈ List.range (w.length + 1) := by simp; omega
    have hs := List.pairwise_lt_range (n := w.length + 1)
    rw [hl] at hm hs
    have hx' : x'.length ∈ l₁ := by
      rcases List.mem_append.1 hm with h | h
      · exact h
      · rcases List.mem_cons.1 h with h | h
        · omega
        · have := (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 _ h
          omega
    have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (hn _ hx')) t ht
    rw [hw, List.append_assoc, List.drop_left] at this
    simp at this

/-- A leftmost step is a reduction. -/
theorem step_of_leftmostStep (h : R.leftmostStep w = some v) : R.Step w v := by
  obtain ⟨s, hs, x, y, h₁, h₂, -⟩ := exists_of_leftmostStep h
  exact ⟨s, hs, x, y, h₁, h₂⟩

/-- There is no leftmost step exactly when no rule applies. -/
theorem leftmostStep_eq_none_iff : R.leftmostStep w = none ↔ ∀ v, ¬ R.Step w v := by
  refine ⟨fun h v ⟨s, hs, x, y, hw, _⟩ => ?_, fun h => ?_⟩
  · have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h x.length
      (by rw [hw]; simp; omega))) s hs
    rw [hw, List.append_assoc, List.drop_left] at this
    simp at this
  · cases hv : R.leftmostStep w with
    | none => rfl
    | some v => exact (h v (step_of_leftmostStep hv)).elim

/-- The word that bounded leftmost rewriting reaches is reached by reductions. -/
theorem reflTransGen_reduce (n : ℕ) (w : List α) : ReflTransGen R.Step w (R.reduce n w) := by
  induction n generalizing w with
  | zero => exact .refl
  | succ n ih =>
    unfold reduce
    cases h : R.leftmostStep w with
    | none => exact .refl
    | some v => exact .head (step_of_leftmostStep h) (ih v)

end Leftmost

/-! ### Reduction orderings -/

namespace ReductionOrder

variable (o : ReductionOrder α)

/-- No word is smaller than itself. -/
theorem irrefl (u : List α) : ¬ o.lt u u :=
  fun h => o.wellFounded.asymmetric u u h h

/-- All rules of the system replace a word by a smaller one. -/
def Directs (R : StringRewritingSystem α) : Prop :=
  ∀ s ∈ R, o.lt s.2 s.1

variable {o}

/-- The rules of a directed system make every word smaller. -/
theorem Directs.lt (h : o.Directs R) (huv : R.Step u v) : o.lt v u := by
  obtain ⟨s, hs, x, y, rfl, rfl⟩ := huv
  exact o.append x y (h s hs)

/-- Several reductions in a directed system make a word smaller, unless there are none. -/
theorem Directs.eq_or_lt (h : o.Directs R) (huv : ReflTransGen R.Step u v) : u = v ∨ o.lt v u := by
  induction huv with
  | refl => exact .inl rfl
  | tail _ h' ih =>
    rcases ih with rfl | ih
    · exact .inr (h.lt h')
    · exact .inr (o.trans (h.lt h') ih)

/-- A directed system terminates. -/
theorem Directs.terminating (h : o.Directs R) : Terminating R.Step :=
  o.wellFounded.mono fun _ _ h' => h.lt h'

/-- **The length-lexicographic ordering** of the words, for a well-ordering of the letters. -/
def shortlex (r : α → α → Prop) [IsWellOrder α r] : ReductionOrder α where
  lt := List.Shortlex r
  trans h h' := trans_of (List.Shortlex r) h h'
  wellFounded := IsWellFounded.wf
  append x y h := h.append_append x y

instance (r : α → α → Prop) [IsWellOrder α r] : Std.Trichotomous (shortlex r).lt :=
  inferInstanceAs (Std.Trichotomous (List.Shortlex r))

section Rule

variable [DecidableEq α]

/-- The rule for an equation between two words replaces the larger of them by the smaller one. -/
theorem rule_spec (h : o.rule u v = some T) :
    u = v ∧ T = [] ∨ o.lt v u ∧ T = [(u, v)] ∨ o.lt u v ∧ T = [(v, u)] := by
  unfold rule at h
  split_ifs at h with h₁ h₂ h₃
  exacts [.inl ⟨h₁, (Option.some.inj h).symm⟩, .inr (.inl ⟨h₂, (Option.some.inj h).symm⟩),
    .inr (.inr ⟨h₃, (Option.some.inj h).symm⟩)]

/-- There is no rule for an equation exactly when its two words are equal. -/
theorem rule_eq_nil_iff : o.rule u v = some [] ↔ u = v := by
  unfold rule
  split_ifs <;> simp_all

/-- An equation cannot be directed when its words differ and neither of them is smaller. -/
theorem rule_eq_none_iff : o.rule u v = none ↔ u ≠ v ∧ ¬ o.lt v u ∧ ¬ o.lt u v := by
  unfold rule
  split_ifs <;> simp_all

/-- The rules for an equation are directed. -/
theorem directs_rule (h : o.rule u v = some T) : o.Directs T := by
  rcases rule_spec h with ⟨-, rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
  exacts [by simp [Directs], by simpa [Directs] using h', by simpa [Directs] using h']

/-- The rules for an equation follow from it. -/
theorem eqvGen_of_mem_rule (h : o.rule u v = some T) (huv : EqvGen R.Step u v) :
    ∀ s ∈ T, EqvGen R.Step s.1 s.2 := by
  rcases rule_spec h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [by simp, by simpa using huv, by simpa using huv.symm]

/-- The rules for an equation join its two words. -/
theorem join_of_rule (h : o.rule u v = some T) (hT : T ⊆ S) : Join (ReflTransGen S.Step) u v := by
  rcases rule_spec h with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨u, .refl, .refl⟩
  · exact ⟨v, .single (Step.of_mem (s := (u, v)) (hT (List.mem_singleton_self _))), .refl⟩
  · exact ⟨u, .refl, .single (Step.of_mem (s := (v, u)) (hT (List.mem_singleton_self _)))⟩

end Rule

end ReductionOrder

open ReductionOrder

/-! ### Normal forms -/

section NormalForm

variable [DecidableEq α]

/-- Leftmost rewriting in a directed system stops. -/
theorem normalForm_mem {o : ReductionOrder α} (h : o.Directs R) (w : List α) :
    R.normalForm w ∈ eval R.leftmostStep w := by
  have hd : ∀ w, (eval R.leftmostStep w).Dom := by
    intro w
    induction w using o.wellFounded.induction with
    | _ w ih =>
      cases hw : R.leftmostStep w with
      | none => exact Part.dom_iff_mem.2 ⟨w, mem_eval.2 ⟨.refl, hw⟩⟩
      | some v =>
        obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 (ih v (h.lt (step_of_leftmostStep hw)))
        obtain ⟨h₁, h₂⟩ := mem_eval.1 hb
        exact Part.dom_iff_mem.2 ⟨b, mem_eval.2 ⟨.head hw h₁, h₂⟩⟩
  rw [normalForm, Part.getOrElse, dif_pos (hd w)]
  exact Part.get_mem _

/-- A word reduces to its normal form. -/
theorem reflTransGen_normalForm {o : ReductionOrder α} (h : o.Directs R) (w : List α) :
    ReflTransGen R.Step w (R.normalForm w) :=
  ReflTransGen.mono (fun _ _ h => step_of_leftmostStep h) _ _ (mem_eval.1 (normalForm_mem h w)).1

/-- No rule applies to the normal form. -/
theorem isNormalForm_normalForm {o : ReductionOrder α} (h : o.Directs R) (w : List α) :
    IsNormalForm R.Step (R.normalForm w) :=
  leftmostStep_eq_none_iff.1 (mem_eval.1 (normalForm_mem h w)).2

/-- If bounded leftmost rewriting stops, then it stops at the normal form. -/
theorem normalForm_eq_reduce {n : ℕ} (h : R.leftmostStep (R.reduce n w) = none) :
    R.normalForm w = R.reduce n w := by
  have hr : ∀ n w, Reaches R.leftmostStep w (R.reduce n w) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro w
      unfold reduce
      cases h : R.leftmostStep w with
      | none => exact .refl
      | some v => exact .head h (ih v)
  have hm : R.reduce n w ∈ eval R.leftmostStep w := mem_eval.2 ⟨hr n w, h⟩
  rw [normalForm, Part.getOrElse, dif_pos (Part.dom_iff_mem.2 ⟨_, hm⟩)]
  exact Part.get_eq_of_mem hm _

end NormalForm

/-! ### Critical pairs -/

section CriticalPair

variable [DecidableEq α]

/-- The two words of a critical pair are reached in one step from the word that the two left sides
cover. -/
theorem exists_step_of_criticalPair {s t p : List α × List α} {i : ℕ} (hs : s ∈ R) (ht : t ∈ R)
    (h : criticalPair s t i = some p) : ∃ w, R.Step w p.1 ∧ R.Step w p.2 := by
  unfold criticalPair at h
  split_ifs at h with hi
  obtain rfl := Option.some.inj h
  obtain ⟨hi, ⟨z, hz⟩ | ⟨z, hz⟩⟩ := hi
  · refine ⟨s.1 ++ z, ⟨s, hs, [], z, by simp, ?_⟩, ⟨t, ht, s.1.take i, [], ?_, ?_⟩⟩
    · rw [← hz, List.drop_append_of_le_length (by simp), ← List.length_drop, List.drop_length]
      simp
    · rw [← hz, List.append_nil, ← List.append_assoc, List.take_append_drop]
    · have : s.1.drop (i + t.1.length) = [] := by
        rw [List.drop_eq_nil_iff, ← hz, List.length_append, List.length_drop]
        omega
      rw [this]
  · have hl := congrArg List.length hz
    rw [List.length_append, List.length_drop] at hl
    have : t.1.drop (s.1.length - i) = [] := by
      rw [List.drop_eq_nil_iff]
      omega
    refine ⟨s.1, ⟨s, hs, [], [], by simp, by simp [this]⟩, ⟨t, ht, s.1.take i, z, ?_, ?_⟩⟩
    · rw [List.append_assoc, hz, List.take_append_drop]
    · rw [← List.drop_drop, ← hz, List.drop_left]

/-- If one rule applies to a word and another one to the right of it or at the same place, then the
results are joined, as soon as all critical pairs are. -/
theorem join_of_length_le {r : List α → List α → Prop}
    (hr : ∀ u v, r u v → ∀ x y, r (x ++ u ++ y) (x ++ v ++ y)) {s t : List α × List α}
    (hs : r s.1 s.2) (ht : r t.1 t.2)
    (hc : ∀ i p, criticalPair s t i = some p → Join (ReflTransGen r) p.1 p.2)
    {x y x' y' : List α} (h : x ++ s.1 ++ y = x' ++ t.1 ++ y') (hx : x.length ≤ x'.length) :
    Join (ReflTransGen r) (x ++ s.2 ++ y) (x' ++ t.2 ++ y') := by
  have hctx : ∀ {u v} (x y : List α), Join (ReflTransGen r) u v →
      Join (ReflTransGen r) (x ++ u ++ y) (x ++ v ++ y) := by
    rintro u v x y ⟨w, hu, hv⟩
    exact ⟨x ++ w ++ y, ReflTransGen.lift (fun u => x ++ u ++ y) (fun u v h => hr u v h x y) _ _ hu,
      ReflTransGen.lift (fun u => x ++ u ++ y) (fun u v h => hr u v h x y) _ _ hv⟩
  obtain ⟨z, rfl⟩ : x <+: x' := List.prefix_of_prefix_length_le
    ⟨s.1 ++ y, by rw [← List.append_assoc, h]⟩ ⟨t.1 ++ y', by rw [← List.append_assoc]⟩ hx
  have h : s.1 ++ y = z ++ (t.1 ++ y') := by simpa using h
  rcases le_or_gt s.1.length z.length with hz | hz
  · obtain ⟨a, rfl⟩ : s.1 <+: z := List.prefix_of_prefix_length_le ⟨y, h⟩ ⟨t.1 ++ y', rfl⟩ hz
    obtain rfl : y = a ++ (t.1 ++ y') := by simpa using h
    refine ⟨x ++ s.2 ++ a ++ t.2 ++ y', .single ?_, .single ?_⟩
    · simpa using hr _ _ ht (x ++ s.2 ++ a) y'
    · simpa using hr _ _ hs x (a ++ t.2 ++ y')
  · obtain ⟨b, hb⟩ : z <+: s.1 := List.prefix_of_prefix_length_le ⟨t.1 ++ y', h.symm⟩ ⟨y, rfl⟩ hz.le
    have hdrop : s.1.drop z.length = b := by rw [← hb, List.drop_left]
    have htake : s.1.take z.length = z := by rw [← hb, List.take_left]
    have hby : b ++ y = t.1 ++ y' := by
      rw [← hb, List.append_assoc] at h
      exact List.append_cancel_left h
    have hlen : s.1.length - z.length = b.length := by simp [← hb]
    rcases List.prefix_or_prefix_of_prefix ⟨y, hby⟩ ⟨y', rfl⟩ with ⟨c, hc'⟩ | ⟨c, hc'⟩
    · have hp := hc z.length (s.2 ++ c, z ++ t.2) (by
        rw [criticalPair, if_pos ⟨hz, .inl (hdrop ▸ ⟨c, hc'⟩)⟩, hlen, htake, ← List.drop_drop,
          hdrop, ← hc', List.drop_left]
        simp)
      obtain rfl : y = c ++ y' := by
        rw [← hc', List.append_assoc] at hby
        exact List.append_cancel_left hby
      simpa using hctx x y' hp
    · have hp := hc z.length (s.2, z ++ t.2 ++ c) (by
        rw [criticalPair, if_pos ⟨hz, .inr (hdrop ▸ ⟨c, hc'⟩)⟩, hlen, htake, ← List.drop_drop,
          hdrop, ← hc', List.drop_left]
        simp)
      obtain rfl : y' = c ++ y := by
        rw [← hc', List.append_assoc] at hby
        exact (List.append_cancel_left hby).symm
      simpa using hctx x y hp

/-- **The critical pair lemma.** If the two words of every critical pair are joined, then any two
words to which one word is reduced in one step are joined. -/
theorem join_of_criticalPair {r : List α → List α → Prop}
    (hr : ∀ u v, r u v → ∀ x y, r (x ++ u ++ y) (x ++ v ++ y)) (hR : R.Step ≤ r)
    (hc : ∀ s ∈ R, ∀ t ∈ R, ∀ i p, criticalPair s t i = some p → Join (ReflTransGen r) p.1 p.2)
    (hu : R.Step w u) (hv : R.Step w v) : Join (ReflTransGen r) u v := by
  obtain ⟨s, hs, x, y, rfl, rfl⟩ := hu
  obtain ⟨t, ht, x', y', h, rfl⟩ := hv
  have hs' := hR _ _ (Step.of_mem hs)
  have ht' := hR _ _ (Step.of_mem ht)
  rcases le_total x.length x'.length with hx | hx
  · exact join_of_length_le hr hs' ht' (hc s hs t ht) h hx
  · obtain ⟨z, h₁, h₂⟩ := join_of_length_le hr ht' hs' (hc t ht s hs) h.symm hx
    exact ⟨z, h₂, h₁⟩

end CriticalPair

variable {o : ReductionOrder α}

/-! ### Systems with unique normal forms -/

/-- A word is equivalent to the words to which it is reduced. -/
theorem eqvGen_of_reflTransGen (h : ReflTransGen R.Step u v) : EqvGen R.Step u v :=
  EqvGen.reflTransGen_le_eqvGen _ _ _ h

/-- If the rules of one system hold in another one, then so do all their consequences. -/
theorem eqvGen_of_forall (h : ∀ s ∈ S, EqvGen R.Step s.1 s.2) (huv : EqvGen S.Step u v) :
    EqvGen R.Step u v := by
  induction huv with
  | rel _ _ h' =>
    obtain ⟨s, hs, x, y, rfl, rfl⟩ := h'
    exact eqvGen_context (h s hs) x y
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

/-- A directed confluent system has one normal form for each class of words. -/
theorem eq_of_confluent (hc : Confluent R.Step) (h : EqvGen R.Step u v)
    (hu : IsNormalForm R.Step u) (hv : IsNormalForm R.Step v) : u = v := by
  obtain ⟨w, hw, hw'⟩ := hc u v h
  rcases hw.cases_head with rfl | ⟨a, ha, -⟩
  · rcases hw'.cases_head with rfl | ⟨a, ha, -⟩
    · rfl
    · exact (hv a ha).elim
  · exact (hu a ha).elim

/-- A word to which no rule of a directed confluent system applies is smaller than all other words
of its class. -/
theorem lt_of_isNormalForm (ho : o.Directs R) (hc : Confluent R.Step) (h : EqvGen R.Step u v)
    (hu : IsNormalForm R.Step u) (hne : u ≠ v) : o.lt u v := by
  obtain ⟨w, hw, hw'⟩ := hc u v h
  rcases hw.cases_head with rfl | ⟨a, ha, -⟩
  · exact (ho.eq_or_lt hw').resolve_left hne.symm
  · exact (hu a ha).elim

section Transfer

variable [DecidableEq α]

/-- **A directed system that reduces as many words as a confluent one** with the same or a smaller
monoid relation is confluent as well, and the two relations are the same. -/
theorem confluent_of_reducible (hS : Confluent S.Step) (ho : o.Directs T)
    (hTS : ∀ t ∈ T, EqvGen S.Step t.1 t.2) (h : ∀ s ∈ S, ∃ t ∈ T, t.1 <:+: s.1) :
    Confluent T.Step ∧ ∀ u v, EqvGen T.Step u v ↔ EqvGen S.Step u v := by
  have hnf : ∀ w, IsNormalForm S.Step (T.normalForm w) := by
    rintro w v ⟨s, hs, x, y, hw, -⟩
    obtain ⟨t, ht, x', y', hst⟩ := h s hs
    refine isNormalForm_normalForm ho w (x ++ x' ++ t.2 ++ (y' ++ y)) ⟨t, ht, _, _, ?_, rfl⟩
    rw [hw, ← hst]
    simp
  have key : ∀ u v, EqvGen S.Step u v → T.normalForm u = T.normalForm v := by
    intro u v huv
    refine eq_of_confluent hS ?_ (hnf u) (hnf v)
    have h (w) : EqvGen S.Step w (T.normalForm w) :=
      eqvGen_of_forall hTS (eqvGen_of_reflTransGen (reflTransGen_normalForm ho w))
    exact (h u).symm.trans _ _ _ (huv.trans _ _ _ (h v))
  refine ⟨fun u v huv => ⟨_, reflTransGen_normalForm ho u, ?_⟩,
    fun u v => ⟨eqvGen_of_forall hTS, ?_⟩⟩
  · rw [key u v (eqvGen_of_forall hTS huv)]
    exact reflTransGen_normalForm ho v
  · intro huv
    have h := eqvGen_of_reflTransGen (reflTransGen_normalForm ho u)
    rw [key u v huv] at h
    exact h.trans _ _ _ (eqvGen_of_reflTransGen (reflTransGen_normalForm ho v)).symm

end Transfer

section Round

variable [DecidableEq α]

/-! ### Rounds of completion -/

/-- The critical pairs of a system are those of its rules. -/
theorem mem_criticalPairs {p : List α × List α} :
    p ∈ R.criticalPairs ↔ ∃ s ∈ R, ∃ t ∈ R, ∃ i, criticalPair s t i = some p := by
  simp only [criticalPairs, List.mem_flatMap, List.mem_filterMap, List.mem_range, Prod.exists,
    List.mem_product]
  constructor
  · rintro ⟨a, b, c, d, ⟨hs, ht⟩, i, -, h⟩
    exact ⟨a, b, hs, c, d, ht, i, h⟩
  · rintro ⟨a, b, hs, c, d, ht, i, h⟩
    refine ⟨a, b, c, d, ⟨hs, ht⟩, i, ?_, h⟩
    unfold criticalPair at h
    split_ifs at h with hi
    exact hi.1

/-- The system after the critical pair `p` has been treated. -/
noncomputable def addPair (o : ReductionOrder α) (S : StringRewritingSystem α)
    (p : List α × List α) : Option (StringRewritingSystem α) :=
  (o.rule (S.normalForm p.1) (S.normalForm p.2)).map (S ++ ·)

/-- A round of completion treats all critical pairs. -/
theorem addCriticalPairs_eq (o : ReductionOrder α) (R : StringRewritingSystem α) :
    R.addCriticalPairs o = R.criticalPairs.foldlM (addPair o) R :=
  rfl

/-- If several critical pairs can be treated, then so can the first of them and then the others. -/
theorem exists_of_foldlM_cons {p : List α × List α} {P : List (List α × List α)}
    (h : (p :: P).foldlM (addPair o) S = some T) :
    ∃ T', o.rule (S.normalForm p.1) (S.normalForm p.2) = some T' ∧
      P.foldlM (addPair o) (S ++ T') = some T := by
  rw [List.foldlM_cons] at h
  obtain ⟨U, hU, hT⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T', hT', rfl⟩ := Option.map_eq_some_iff.1 hU
  exact ⟨T', hT', hT⟩

/-- New rules are added at the end of the list. -/
theorem prefix_of_foldlM (P : List (List α × List α)) (h : P.foldlM (addPair o) S = some T) :
    S <+: T := by
  induction P generalizing S with
  | nil => exact Option.some.inj h ▸ List.prefix_rfl
  | cons p P ih =>
    obtain ⟨T', -, h⟩ := exists_of_foldlM_cons h
    exact (List.prefix_append _ _).trans (ih h)

/-- After a round the rules are still directed, no relation has been added, and the two words of
each pair that was treated are joined. -/
theorem foldlM_addPair (P : List (List α × List α)) (hS : o.Directs S)
    (hP : ∀ p ∈ P, EqvGen S.Step p.1 p.2) (hT : P.foldlM (addPair o) S = some T) :
    o.Directs T ∧ (∀ u v, EqvGen T.Step u v ↔ EqvGen S.Step u v) ∧
      ∀ p ∈ P, Join (ReflTransGen T.Step) p.1 p.2 := by
  induction P generalizing S with
  | nil =>
    obtain rfl := Option.some.inj hT
    simp [hS]
  | cons p P ih =>
    obtain ⟨T', hT', hT⟩ := exists_of_foldlM_cons hT
    have h₁ := reflTransGen_normalForm hS p.1
    have h₂ := reflTransGen_normalForm hS p.2
    have hS' : o.Directs (S ++ T') := fun s hs =>
      (List.mem_append.1 hs).elim (hS s) (directs_rule hT' s)
    have heq : ∀ u v, EqvGen (Step (S ++ T')) u v ↔ EqvGen S.Step u v := by
      refine fun u v => ⟨eqvGen_of_forall fun s hs => (List.mem_append.1 hs).elim
        (fun hs => .rel _ _ (Step.of_mem hs)) (eqvGen_of_mem_rule hT' ?_ s),
        EqvGen.mono (fun _ _ h => h.mono (List.subset_append_left _ _)) _ _⟩
      exact (eqvGen_of_reflTransGen h₁).symm.trans _ _ _ ((hP p List.mem_cons_self).trans _ _ _
        (eqvGen_of_reflTransGen h₂))
    obtain ⟨h, h', h''⟩ := ih hS' (fun q hq => (heq _ _).2 (hP q (List.mem_cons_of_mem _ hq))) hT
    refine ⟨h, fun u v => (h' u v).trans (heq u v), List.forall_mem_cons.2 ⟨?_, h''⟩⟩
    have hsub : S ++ T' ⊆ T := (prefix_of_foldlM P hT).subset
    have hle : S.Step ≤ Step T := fun _ _ h =>
      h.mono (List.Subset.trans (List.subset_append_left _ _) hsub)
    obtain ⟨w, hw, hw'⟩ := join_of_rule hT' (List.Subset.trans (List.subset_append_right _ _) hsub)
    exact ⟨w, (ReflTransGen.mono hle _ _ h₁).trans hw, (ReflTransGen.mono hle _ _ h₂).trans hw'⟩

/-- If no rule is added, then the two words of each pair have the same normal form. -/
theorem foldlM_addPair_eq_self_iff (P : List (List α × List α)) :
    P.foldlM (addPair o) S = some S ↔ ∀ p ∈ P, S.normalForm p.1 = S.normalForm p.2 := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.forall_mem_cons, ← rule_eq_nil_iff (o := o)]
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · obtain ⟨T', hT', h⟩ := exists_of_foldlM_cons h
      obtain rfl : T' = [] := by simpa using (prefix_of_foldlM P h).length_le
      exact ⟨hT', ih.1 (by simpa using h)⟩
    · rw [List.foldlM_cons, addPair, h]
      simpa using ih.2 h'

/-- The two words of a critical pair are equivalent. -/
theorem eqvGen_of_mem_criticalPairs {p : List α × List α} (hp : p ∈ R.criticalPairs) :
    EqvGen R.Step p.1 p.2 := by
  obtain ⟨s, hs, t, ht, i, h⟩ := mem_criticalPairs.1 hp
  obtain ⟨w, h₁, h₂⟩ := exists_step_of_criticalPair hs ht h
  exact (EqvGen.rel _ _ h₁).symm.trans _ _ _ (.rel _ _ h₂)

/-- A round keeps the rules directed and adds no relation. -/
theorem addCriticalPairs_spec (h : o.Directs S) (hT : S.addCriticalPairs o = some T) :
    o.Directs T ∧ ∀ u v, EqvGen T.Step u v ↔ EqvGen S.Step u v :=
  have := foldlM_addPair S.criticalPairs h (fun _ => eqvGen_of_mem_criticalPairs) hT
  ⟨this.1, this.2.1⟩

/-- **A round adds no rule exactly when the system is confluent.** -/
theorem addCriticalPairs_eq_self_iff (h : o.Directs S) :
    S.addCriticalPairs o = some S ↔ Confluent S.Step := by
  rw [addCriticalPairs_eq, foldlM_addPair_eq_self_iff]
  refine ⟨fun hc => confluent_of_locallyConfluent h.terminating fun a b c => join_of_criticalPair
    (fun _ _ h => h.append) le_rfl fun s hs t ht i p hp => ?_, fun hc p hp => ?_⟩
  · refine ⟨_, reflTransGen_normalForm h p.1, ?_⟩
    rw [hc p (mem_criticalPairs.2 ⟨s, hs, t, ht, i, hp⟩)]
    exact reflTransGen_normalForm h p.2
  · refine eq_of_confluent hc ?_ (isNormalForm_normalForm h _) (isNormalForm_normalForm h _)
    exact (eqvGen_of_reflTransGen (reflTransGen_normalForm h p.1)).symm.trans _ _ _
      ((eqvGen_of_mem_criticalPairs hp).trans _ _ _
        (eqvGen_of_reflTransGen (reflTransGen_normalForm h p.2)))

/-- If bounded rewriting takes two words to one word, they are equivalent. -/
theorem eqvGen_of_reduce_eq (n : ℕ) (h : S.reduce n u = S.reduce n v) : EqvGen S.Step u v :=
  (eqvGen_of_reflTransGen (reflTransGen_reduce n u)).trans _ _ _
    (h ▸ (eqvGen_of_reflTransGen (reflTransGen_reduce n v)).symm)

/-- A directed system is confluent if bounded rewriting takes the two words of each critical pair to
one word. -/
theorem confluent_of_reduce_eq (h : o.Directs S) (n : ℕ)
    (hc : ∀ p ∈ S.criticalPairs, S.reduce n p.1 = S.reduce n p.2) : Confluent S.Step :=
  confluent_of_locallyConfluent h.terminating fun _ _ _ => join_of_criticalPair
    (fun _ _ h => h.append) le_rfl fun s hs t ht i p hp =>
    ⟨_, reflTransGen_reduce n p.1,
      hc p (mem_criticalPairs.2 ⟨s, hs, t, ht, i, hp⟩) ▸ reflTransGen_reduce n p.2⟩

end Round

/-! ### Complete systems -/

/-- The system `S` is complete for the reduction ordering `o` and has the same relations as `R`: its
rules replace words by smaller ones, it is confluent, and two words are joined by reductions in `S`
and their inverses exactly when they are in `R`. -/
structure IsCompleteFor (o : ReductionOrder α) (R S : StringRewritingSystem α) : Prop where
  directs : o.Directs S
  confluent : Confluent S.Step
  eqvGen_iff : ∀ u v, EqvGen S.Step u v ↔ EqvGen R.Step u v

/-- No rule of the system can be simplified by another one: its left side contains no other left
side, and its right side is a normal form. -/
def IsInterreduced (S : StringRewritingSystem α) : Prop :=
  ∀ s ∈ S, (∀ t ∈ S, t.1 <:+: s.1 → t = s) ∧ IsNormalForm S.Step s.2

/-- A word that can be reduced contains a left side. -/
theorem exists_infix_of_step (h : R.Step u v) : ∃ s ∈ R, s.1 <:+: u := by
  obtain ⟨s, hs, x, y, rfl, -⟩ := h
  exact ⟨s, hs, x, y, rfl⟩

/-- A word that contains a left side can be reduced. -/
theorem not_isNormalForm_of_infix {s : List α × List α} (hs : s ∈ R) (h : s.1 <:+: u) :
    ¬ IsNormalForm R.Step u := by
  obtain ⟨x, y, rfl⟩ := h
  exact fun h => h _ ⟨s, hs, x, y, rfl, rfl⟩

/-- A word that is no normal form contains a left side. -/
theorem exists_infix_of_not_isNormalForm (h : ¬ IsNormalForm R.Step u) : ∃ s ∈ R, s.1 <:+: u := by
  simp only [IsNormalForm, not_forall, not_not] at h
  exact exists_infix_of_step h.choose_spec

/-- The normal forms of a complete system depend on its relations and the ordering only. -/
theorem IsCompleteFor.isNormalForm_iff (h : IsCompleteFor o R S) :
    IsNormalForm S.Step u ↔ ∀ v, EqvGen R.Step u v → u ≠ v → o.lt u v := by
  refine ⟨fun hu v huv hne => lt_of_isNormalForm h.directs h.confluent ((h.eqvGen_iff u v).2 huv) hu
    hne, fun hu v huv => ?_⟩
  have hlt := h.directs.lt huv
  refine o.irrefl u (o.trans (hu v ((h.eqvGen_iff u v).1 (.rel _ _ huv)) ?_) hlt)
  rintro rfl
  exact o.irrefl _ hlt

/-- **There is at most one complete system without superfluous rules** for given relations and a
given reduction ordering. -/
theorem IsCompleteFor.subset (h : IsCompleteFor o R S) (h' : IsCompleteFor o R S')
    (hS : IsInterreduced S) (hS' : IsInterreduced S') : S ⊆ S' := by
  have hn : ∀ u, IsNormalForm S.Step u ↔ IsNormalForm S'.Step u := fun u =>
    h.isNormalForm_iff.trans h'.isNormalForm_iff.symm
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_infix_of_not_isNormalForm (R := S') fun hs' =>
    not_isNormalForm_of_infix hs List.infix_rfl ((hn _).2 hs')
  obtain ⟨s', hs', hst⟩ := exists_infix_of_not_isNormalForm (R := S) fun ht' =>
    not_isNormalForm_of_infix ht List.infix_rfl ((hn _).1 ht')
  obtain rfl := (hS s hs).1 s' hs' (hst.trans hts)
  have h₁ : t.1 = s'.1 := hts.eq_of_length_le hst.length_le
  have h₂ : t.2 = s'.2 := by
    refine eq_of_confluent h'.confluent ?_ (hS' t ht).2 ((hn _).1 (hS s' hs).2)
    have h₃ : EqvGen S'.Step s'.1 s'.2 :=
      (h'.eqvGen_iff _ _).2 ((h.eqvGen_iff _ _).1 (.rel _ _ (Step.of_mem hs)))
    have h₄ : EqvGen S'.Step t.1 t.2 := .rel _ _ (Step.of_mem ht)
    exact h₄.symm.trans _ _ _ (h₁ ▸ h₃)
  exact (Prod.ext h₁ h₂ : t = s') ▸ ht

variable [DecidableEq α]

/-- The rules that interreduction leaves. -/
theorem mem_interreduce {s : List α × List α} : s ∈ S.interreduce ↔
    ∃ t ∈ S, (∀ t' ∈ S, t'.1 <:+: t.1 → t'.1 = t.1) ∧ (t.1, S.normalForm t.2) = s := by
  simp [interreduce, and_assoc]

/-- **Interreduction** turns a complete system into one without superfluous rules. -/
theorem IsCompleteFor.interreduce (h : IsCompleteFor o R S) :
    IsCompleteFor o R S.interreduce ∧ IsInterreduced S.interreduce := by
  have hd : o.Directs S.interreduce := by
    intro s hs
    obtain ⟨t, ht, -, rfl⟩ := mem_interreduce.1 hs
    rcases h.directs.eq_or_lt (reflTransGen_normalForm h.directs t.2) with he | hlt
    · exact he ▸ h.directs t ht
    · exact o.trans hlt (h.directs t ht)
  have he : ∀ t ∈ S.interreduce, EqvGen S.Step t.1 t.2 := by
    intro s hs
    obtain ⟨t, ht, -, rfl⟩ := mem_interreduce.1 hs
    exact (EqvGen.rel _ _ (Step.of_mem ht)).trans _ _ _
      (eqvGen_of_reflTransGen (reflTransGen_normalForm h.directs t.2))
  have hr : ∀ s ∈ S, ∃ t ∈ S.interreduce, t.1 <:+: s.1 := by
    intro s hs
    induction hn : s.1.length using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      by_cases hs' : ∀ t ∈ S, t.1 <:+: s.1 → t.1 = s.1
      · exact ⟨_, mem_interreduce.2 ⟨s, hs, hs', rfl⟩, List.infix_rfl⟩
      · push Not at hs'
        obtain ⟨t, ht, hts, hne⟩ := hs'
        have hlt : t.1.length < n := hn ▸ lt_of_le_of_ne hts.length_le fun he => hne
          (hts.eq_of_length he)
        obtain ⟨t', ht', h'⟩ := ih _ hlt t ht rfl
        exact ⟨t', ht', h'.trans hts⟩
  obtain ⟨hc, hi⟩ := confluent_of_reducible h.confluent hd he hr
  refine ⟨⟨hd, hc, fun u v => (hi u v).trans (h.eqvGen_iff u v)⟩, fun s hs => ?_⟩
  obtain ⟨t, ht, hmin, rfl⟩ := mem_interreduce.1 hs
  refine ⟨fun s' hs' hle => ?_, fun v hv => ?_⟩
  · obtain ⟨t', ht', -, rfl⟩ := mem_interreduce.1 hs'
    have h₁ : t'.1 = t.1 := hmin t' ht' hle
    refine Prod.ext h₁ (eq_of_confluent h.confluent ?_ (isNormalForm_normalForm h.directs _)
      (isNormalForm_normalForm h.directs _))
    have h₂ := he _ hs'
    rw [show (t'.1, S.normalForm t'.2).1 = t.1 from h₁] at h₂
    exact h₂.symm.trans _ _ _ (he _ hs)
  · obtain ⟨s', hs', hle⟩ := exists_infix_of_step hv
    obtain ⟨t', ht', -, rfl⟩ := mem_interreduce.1 hs'
    exact not_isNormalForm_of_infix ht' hle (isNormalForm_normalForm h.directs _)

/-! ### Completion -/

/-- The rules of `R`, directed by the ordering. -/
noncomputable def direct (o : ReductionOrder α) (R : StringRewritingSystem α) :
    Option (StringRewritingSystem α) :=
  (R.mapM fun s => o.rule s.1 s.2).map List.flatten

/-- Directing the rules does not change the relations. -/
theorem direct_spec (h : R.direct o = some S) :
    o.Directs S ∧ ∀ u v, EqvGen S.Step u v ↔ EqvGen R.Step u v := by
  induction R generalizing S with
  | nil =>
    obtain rfl : S = [] := by simpa [direct] using h.symm
    exact ⟨by simp [ReductionOrder.Directs], fun _ _ => .rfl⟩
  | cons s R ih =>
    obtain ⟨T, hT, S, hS, rfl⟩ : ∃ T, o.rule s.1 s.2 = some T ∧ ∃ S', direct o R = some S' ∧
        T ++ S' = S := by
      simpa [direct, Option.map_eq_some_iff, Option.bind_eq_some_iff] using h
    obtain ⟨h₁, h₂⟩ := ih hS
    refine ⟨fun t ht => (List.mem_append.1 ht).elim (directs_rule hT t) (h₁ t), fun u v =>
      ⟨eqvGen_of_forall fun t ht => (List.mem_append.1 ht).elim (eqvGen_of_mem_rule hT
        (.rel _ _ (Step.of_mem List.mem_cons_self)) t) fun ht => ?_,
      eqvGen_of_forall (List.forall_mem_cons.2 ⟨?_, fun t ht => ?_⟩)⟩⟩
    · exact EqvGen.mono (fun _ _ h => h.mono (List.subset_cons_self _ _)) _ _
        ((h₂ _ _).1 (.rel _ _ (Step.of_mem ht)))
    · obtain ⟨w, hw, hw'⟩ := join_of_rule hT (List.subset_append_left T S)
      exact (eqvGen_of_reflTransGen hw).trans _ _ _ (eqvGen_of_reflTransGen hw').symm
    · exact EqvGen.mono (fun _ _ h => h.mono (List.subset_append_right _ _)) _ _
        ((h₂ _ _).2 (.rel _ _ (Step.of_mem ht)))

/-- One round of completion as a step of a computation that stops when no rule is added. -/
noncomputable def roundStep (o : ReductionOrder α) (S : Option (StringRewritingSystem α)) :
    Option (Option (StringRewritingSystem α)) :=
  if S.bind (addCriticalPairs o) = S then none else some (S.bind (addCriticalPairs o))

/-- Completion repeats the rounds until no rule is added. -/
theorem complete_eq (o : ReductionOrder α) (R : StringRewritingSystem α) :
    R.complete o = (eval (roundStep o) (R.direct o)).map (Option.map interreduce) :=
  rfl

/-- **Knuth–Bendix completion leads to a complete system.** If the procedure stops and does not
fail, then the rules of the result replace words by smaller ones, the result is confluent and has
the relations of the given system, and no rule is superfluous. -/
theorem isCompleteFor_of_mem_complete (h : some S ∈ R.complete o) :
    IsCompleteFor o R S ∧ IsInterreduced S ∧ S.Nodup := by
  rw [complete_eq, Part.mem_map_iff] at h
  obtain ⟨X, h, hX⟩ := h
  obtain ⟨T, rfl, rfl⟩ := Option.map_eq_some_iff.1 hX
  obtain ⟨hT, hT'⟩ := mem_eval.1 h
  have key : ∀ X, Reaches (roundStep o) (R.direct o) X → ∀ T, X = some T →
      o.Directs T ∧ ∀ u v, EqvGen T.Step u v ↔ EqvGen R.Step u v := by
    intro X hX
    induction hX with
    | refl => exact fun T hT => direct_spec hT
    | tail _ h ih =>
      unfold roundStep at h
      split_ifs at h with h'
      · cases h
      · obtain rfl := Option.some.inj h
        intro T hT
        obtain ⟨T', rfl, hT⟩ := Option.bind_eq_some_iff.1 hT
        have h₁ := ih T' rfl
        have h₂ := addCriticalPairs_spec h₁.1 hT
        exact ⟨h₂.1, fun u v => (h₂.2 u v).trans (h₁.2 u v)⟩
  have key := key _ hT T rfl
  have hc : T.addCriticalPairs o = some T := by
    by_contra h
    rw [roundStep, if_neg (by simpa using h)] at hT'
    cases hT'
  have := (⟨key.1, (addCriticalPairs_eq_self_iff key.1).1 hc, key.2⟩ :
    IsCompleteFor o R T).interreduce
  exact ⟨this.1, this.2, List.nodup_dedup _⟩

/-- The rounds stop if some round changes nothing. -/
theorem exists_mem_eval_of_iterate_eq (n : ℕ) (S : Option (StringRewritingSystem α))
    (h : ((·.bind (addCriticalPairs o))^[n] S).bind (addCriticalPairs o) =
      (·.bind (addCriticalPairs o))^[n] S) : (eval (roundStep o) S).Dom := by
  induction n generalizing S with
  | zero =>
    exact Part.dom_iff_mem.2 ⟨S, mem_eval.2 ⟨.refl, if_pos h⟩⟩
  | succ n ih =>
    by_cases h' : S.bind (addCriticalPairs o) = S
    · exact Part.dom_iff_mem.2 ⟨S, mem_eval.2 ⟨.refl, if_pos h'⟩⟩
    · obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 (ih (S.bind (addCriticalPairs o)) h)
      obtain ⟨h₁, h₂⟩ := mem_eval.1 hb
      exact Part.dom_iff_mem.2 ⟨b, mem_eval.2 ⟨.head (if_neg h') h₁, h₂⟩⟩

/-- **Knuth–Bendix completion finds every finite complete system.** The procedure stops as soon as
there is some finite complete system with the relations of `R` for the given ordering. -/
theorem IsCompleteFor.dom_complete (h : IsCompleteFor o R T) : (R.complete o).Dom := by
  by_cases hf : ∃ n, (·.bind (addCriticalPairs o))^[n] (R.direct o) = none
  · obtain ⟨n, hn⟩ := hf
    exact exists_mem_eval_of_iterate_eq n (R.direct o) (by rw [hn]; rfl)
  push Not at hf
  choose Q hQ' using fun n => Option.ne_none_iff_exists'.1 (hf n)
  have hQ : ∀ n, (Q n).addCriticalPairs o = some (Q (n + 1)) := fun n => by
    rw [← hQ' (n + 1), Function.iterate_succ_apply', hQ' n]
    rfl
  have hspec : ∀ n, o.Directs (Q n) ∧ ∀ u v, EqvGen (Q n).Step u v ↔ EqvGen R.Step u v := by
    intro n
    induction n with
    | zero => exact direct_spec (hQ' 0)
    | succ n ih =>
      have := addCriticalPairs_spec ih.1 (hQ n)
      exact ⟨this.1, fun u v => (this.2 u v).trans (ih.2 u v)⟩
  have hmono : ∀ {m n}, m ≤ n → Q m ⊆ Q n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.Subset.refl _
    | step _ ih => exact List.Subset.trans ih (prefix_of_foldlM _ (hQ _)).subset
  let r : List α → List α → Prop := fun u v => ∃ n, (Q n).Step u v
  have hle : ∀ n, (Q n).Step ≤ r := fun n _ _ h => ⟨n, h⟩
  have hlt : ∀ {u v}, r u v → o.lt v u := fun ⟨n, h⟩ => (hspec n).1.lt h
  have hconf : Confluent r := by
    refine confluent_of_locallyConfluent (o.wellFounded.mono fun _ _ h => hlt h) ?_
    rintro a b c ⟨m, hb⟩ ⟨n, hc⟩
    have hb := hb.mono (hmono (le_max_left m n))
    have hc := hc.mono (hmono (le_max_right m n))
    refine join_of_criticalPair (fun u v ⟨n, h⟩ x y => ⟨n, h.append x y⟩) (hle _)
      (fun s hs t ht i p hp => ?_) hb hc
    obtain ⟨d, h₁, h₂⟩ := (foldlM_addPair (o := o) (Q (max m n)).criticalPairs (hspec _).1
      (fun _ => eqvGen_of_mem_criticalPairs) (hQ _)).2.2 p
      (mem_criticalPairs.2 ⟨s, hs, t, ht, i, hp⟩)
    exact ⟨d, ReflTransGen.mono (hle _) _ _ h₁, ReflTransGen.mono (hle _) _ _ h₂⟩
  have hred : ∀ t ∈ T, ∃ n, ∃ s ∈ Q n, s.1 <:+: t.1 := by
    intro t ht
    have h₁ : EqvGen r t.1 t.2 := EqvGen.mono (hle 0) _ _ (((hspec 0).2 _ _).2
      ((h.eqvGen_iff _ _).1 (.rel _ _ (Step.of_mem ht))))
    obtain ⟨d, hd, hd'⟩ := hconf _ _ h₁
    rcases hd.cases_head with rfl | ⟨a, ⟨n, ha⟩, -⟩
    · have hle : ∀ v, ReflTransGen r t.2 v → t.2 = v ∨ o.lt v t.2 := by
        intro v hv
        induction hv with
        | refl => exact .inl rfl
        | tail _ h' ih =>
          rcases ih with rfl | ih
          · exact .inr (hlt h')
          · exact .inr (o.trans (hlt h') ih)
      have hlt := h.directs t ht
      rcases hle _ hd' with he | hlt'
      · exact (o.irrefl _ (he ▸ hlt)).elim
      · exact (o.irrefl _ (o.trans hlt hlt')).elim
    · exact ⟨n, exists_infix_of_step ha⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ t ∈ T, ∃ s ∈ Q N, s.1 <:+: t.1 := by
    clear h
    induction T with
    | nil => exact ⟨0, by simp⟩
    | cons t T ih =>
      rw [List.forall_mem_cons] at hred
      obtain ⟨N, hN⟩ := ih hred.2
      obtain ⟨n, s, hs, hst⟩ := hred.1
      refine ⟨max n N, List.forall_mem_cons.2
        ⟨⟨s, hmono (le_max_left _ _) hs, hst⟩, fun t ht => ?_⟩⟩
      obtain ⟨s, hs, hst⟩ := hN t ht
      exact ⟨s, hmono (le_max_right _ _) hs, hst⟩
  have hc : Confluent (Q N).Step := (confluent_of_reducible h.confluent (hspec N).1 (fun s hs =>
    (h.eqvGen_iff _ _).2 (((hspec N).2 _ _).1 (.rel _ _ (Step.of_mem hs)))) hN).1
  refine exists_mem_eval_of_iterate_eq N (R.direct o) ?_
  rw [hQ' N]
  exact (addCriticalPairs_eq_self_iff (hspec N).1).2 hc

/-- **The result of completion is determined** by the ordering and the relations: unless the
procedure fails, it consists of the rules of each complete system without superfluous rules. -/
theorem IsCompleteFor.exists_mem_complete (h : IsCompleteFor o R T) (hT : IsInterreduced T)
    (hT' : T.Nodup) (hn : none ∉ R.complete o) : ∃ S, some S ∈ R.complete o ∧ S.Perm T := by
  obtain ⟨X, hX⟩ := Part.dom_iff_mem.1 h.dom_complete
  obtain ⟨S, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => hn (h ▸ hX)
  obtain ⟨h₁, h₂, h₃⟩ := isCompleteFor_of_mem_complete hX
  exact ⟨S, hX, (List.perm_ext_iff_of_nodup h₃ hT').2 fun s =>
    ⟨fun h' => h₁.subset h h₂ hT h', fun h' => h.subset h₁ hT h₂ h'⟩⟩

/-- **Completion for a total ordering does not fail.** -/
theorem none_notMem_complete [Std.Trichotomous o.lt] : none ∉ R.complete o := by
  have hr (u v) : ∃ T, o.rule u v = some T := Option.ne_none_iff_exists'.1 fun h => by
    have h := rule_eq_none_iff.1 h
    rcases trichotomous_of o.lt u v with h' | h' | h'
    exacts [h.2.2 h', h.1 h', h.2.1 h']
  have hd : R.direct o ≠ none := by
    induction R with
    | nil => simp [direct]
    | cons s R ih =>
      obtain ⟨T, hT⟩ := hr s.1 s.2
      simpa [direct, hT, ← Option.ne_none_iff_exists'] using ih
  have ha (P : List (List α × List α)) (S) : P.foldlM (addPair o) S ≠ none := by
    induction P generalizing S with
    | nil => simp
    | cons p P ih =>
      obtain ⟨T, hT⟩ := hr (S.normalForm p.1) (S.normalForm p.2)
      simpa [addPair, hT] using ih (S ++ T)
  intro h
  rw [complete_eq, Part.mem_map_iff] at h
  obtain ⟨X, h, hX⟩ := h
  obtain rfl := Option.map_eq_none_iff.1 hX
  have key : ∀ X, Reaches (roundStep o) (R.direct o) X → X ≠ none := by
    intro X hX
    induction hX with
    | refl => exact hd
    | tail _ h ih =>
      unfold roundStep at h
      split_ifs at h with h'
      · cases h
      · obtain rfl := Option.some.inj h
        obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 ih
        rw [hT]
        exact ha _ T
  exact key _ (mem_eval.1 h).1 rfl

end Published3.StringRewritingSystem
