/-
String rewriting in the proof that spherical triangle groups are finite is the official one.
-/
import Canon.Lemmas.Links3.GroupTheory.KnuthBendix
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalTriangle

/-!
# String rewriting in the proof that spherical triangle groups are finite

The proof completes the relations of a spherical triangle group to a rewriting system in two
letters. Its rules and its leftmost reduction are the official ones, as long as no left side is
empty. Its completion is told by a list which overlaps it has to treat, and how to turn the new
rules. So its result is a complete system only for suitable lists, and then the official completion
consists of the rules of the result, without the superfluous ones. The lists in the proof are
suitable, for the length-lexicographic ordering of the words.

## Main results

* `Published3.Links.StringRewriting.step_eq`, `reduce_eq`: leftmost reduction.
* `Published3.Links.StringRewriting.overlap_eq`: each step of the completion of the proof treats an
  official critical pair.
* `Published3.Links.StringRewriting.isCompleteFor_complete_iff`, `exists_mem_complete`: when the
  completion of the proof is complete, and how it gives the official one.
* `Published3.Links.StringRewriting.exists_mem_complete_triangleRules`: it is complete in the proof.
* `Published3.Links.StringRewriting.not_isCompleteFor_complete_nil`: it is not complete in general.
* `Published3.Links.StringRewriting.triangleRules_eq`: the relations of the triangle groups.
-/

namespace Published3.Links.StringRewriting

open NormalSurfaces.SeifertClass Relation StringRewritingSystem

/-- The systems of rules are the string rewriting systems in two letters. -/
theorem rules_eq : Rewriting.Rules = StringRewritingSystem Bool :=
  rfl

variable {R : StringRewritingSystem Bool}

/-- Leftmost rewriting looks for a rule at the first letter, and then further on. -/
theorem leftmostStep_cons (c : Bool) (w : List Bool) : R.leftmostStep (c :: w) =
    match R.find? fun s => s.1 <+: c :: w with
    | some s => some (s.2 ++ (c :: w).drop s.1.length)
    | none => (R.leftmostStep w).map (c :: ·) := by
  rw [leftmostStep, List.length_cons, List.range_succ_eq_map, List.findSome?_cons]
  simp only [List.drop_zero, List.take_zero, List.nil_append, Nat.zero_add]
  cases R.find? fun s => s.1 <+: c :: w with
  | some s => rfl
  | none =>
    simp only [Option.map_none, leftmostStep, List.findSome?_map, List.map_findSome?]
    congr 1
    funext i
    simp [Function.comp_def, Nat.add_right_comm i 1]

/-- One step of leftmost rewriting is the official one if no left side is empty. -/
theorem step_eq (h : ∀ s ∈ R, s.1 ≠ []) : ∀ w, Rewriting.step R w = R.leftmostStep w
  | [] => by simpa [Rewriting.step, leftmostStep] using h
  | c :: w => by
    have e : ∀ s : List Bool × List Bool, s.1.isPrefixOf (c :: w) = decide (s.1 <+: c :: w) :=
      fun s => by rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, decide_eq_true_iff]
    rw [leftmostStep_cons, Rewriting.step, step_eq h w]
    simp only [e]
    rfl

/-- Leftmost reduction is the official one if no left side is empty. -/
theorem reduce_eq (h : ∀ s ∈ R, s.1 ≠ []) : ∀ n w, Rewriting.reduce R n w = R.reduce n w
  | 0, _ => rfl
  | n + 1, w => by
    rw [Rewriting.reduce, step_eq h, StringRewritingSystem.reduce]
    cases R.leftmostStep w with
    | none => rfl
    | some v => exact reduce_eq h n v

/-- **A step of the completion of the proof** treats one official critical pair: along an overlap of
`k` letters of the rules `s` and `s'` it reduces the two words of their critical pair and adds the
rule between the results. -/
theorem overlap_eq (h : ∀ s ∈ R, s.1 ≠ []) {i j k : ℕ} (t : Bool) {s s' : List Bool × List Bool}
    (hi : R[i]? = some s) (hj : R[j]? = some s') (hk : 0 < k) (hs : k ≤ s.1.length)
    (hs' : k ≤ s'.1.length) :
    Rewriting.overlap R i j k t = (criticalPair s s' (s.1.length - k)).elim R fun p =>
      R ++ [if t then (R.reduce 24 p.2, R.reduce 24 p.1)
        else (R.reduce 24 p.1, R.reduce 24 p.2)] := by
  have hl : (s.1.drop (s.1.length - k)).length = k := by rw [List.length_drop]; omega
  have hiff : (s.1.length - k < s.1.length ∧ (s.1.drop (s.1.length - k) <+: s'.1 ∨
      s'.1 <+: s.1.drop (s.1.length - k))) ↔ s.1.drop (s.1.length - k) = s'.1.take k := by
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨by omega, .inl (h ▸ List.take_prefix _ _)⟩⟩
    rcases h with h | h
    · rw [List.prefix_iff_eq_take.1 h, hl]
    · have := h.length_le
      rw [hl] at this
      rw [← h.eq_of_length (by omega), List.take_of_length_le this]
  rw [criticalPair, Rewriting.overlap, hi, hj]
  by_cases hd : s.1.drop (s.1.length - k) = s'.1.take k
  · have h1 : s.1.length - (s.1.length - k) = k := by omega
    have h2 : s.1.drop (s.1.length - k + s'.1.length) = [] := List.drop_eq_nil_iff.2 (by omega)
    rw [if_pos (hiff.2 hd), Option.elim_some, h1, h2, List.append_nil, ← reduce_eq h, ← reduce_eq h]
    exact if_pos hd
  · rw [if_neg (mt hiff.1 hd)]
    exact if_neg hd

/-- Each step of rewriting in the proof is a reduction. -/
theorem step_of_step : ∀ {w v : List Bool}, Rewriting.step R w = some v → R.Step w v
  | [], _, h => by simp [Rewriting.step] at h
  | c :: w, v, h => by
    rw [Rewriting.step] at h
    split at h
    · rename_i s hs
      obtain ⟨d, hd⟩ := List.isPrefixOf_iff_prefix.1 (List.find?_some hs :)
      obtain rfl := Option.some.inj h
      exact ⟨s, List.mem_of_find?_eq_some hs, [], d, by simp [hd], by simp [← hd]⟩
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using (step_of_step hu).append [c] []

/-- The reduced word in the proof is equivalent to the given one. -/
theorem eqvGen_reduce : ∀ (n : ℕ) (w : List Bool), EqvGen R.Step w (Rewriting.reduce R n w)
  | 0, w => .refl w
  | n + 1, w => by
    rw [Rewriting.reduce]
    split
    · rename_i v hv
      exact .trans _ _ _ (.rel _ _ (step_of_step hv)) (eqvGen_reduce n v)
    · exact .refl w

/-- The rule of an overlap adds no relation. -/
theorem eqvGen_overlap_iff (R : StringRewritingSystem Bool) (i j k : ℕ) (t : Bool)
    (u v : List Bool) :
    EqvGen (StringRewritingSystem.Step (Rewriting.overlap R i j k t)) u v ↔ EqvGen R.Step u v := by
  rw [Rewriting.overlap]
  split
  · rename_i a p b q hi hj
    split
    · rename_i hk
      have hp : EqvGen R.Step (a ++ b.drop k) (p ++ b.drop k) := by
        simpa using eqvGen_context (.rel _ _ (Step.of_mem (List.mem_of_getElem? hi))) []
          (b.drop k)
      have hq : EqvGen R.Step (a.take (a.length - k) ++ b) (a.take (a.length - k) ++ q) := by
        simpa using eqvGen_context (.rel _ _ (Step.of_mem (List.mem_of_getElem? hj)))
          (a.take (a.length - k)) []
      have hab : a.take (a.length - k) ++ b = a ++ b.drop k := by
        conv_lhs => rw [← List.take_append_drop k b, ← hk, ← List.append_assoc,
          List.take_append_drop]
      have e := ((eqvGen_reduce 24 _).symm.trans _ _ _ (hp.symm.trans _ _ _ (hab ▸ hq))).trans _ _ _
        (eqvGen_reduce (R := R) 24 _)
      refine ⟨eqvGen_of_forall fun s hs => ?_, EqvGen.mono (fun _ _ h =>
        h.mono (List.subset_append_left _ _)) _ _⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact .rel _ _ (Step.of_mem hs)
      · obtain rfl := List.mem_singleton.1 hs
        cases t
        exacts [e, e.symm]
    · rfl
  · rfl

/-- Completion along a list of overlaps adds no relation. -/
theorem eqvGen_complete_iff : ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (R : StringRewritingSystem Bool)
    (u v : List Bool),
    EqvGen (StringRewritingSystem.Step (Rewriting.complete R l)) u v ↔ EqvGen R.Step u v
  | [], _, _, _ => .rfl
  | o :: l, R, u, v => (eqvGen_complete_iff l _ u v).trans
      (eqvGen_overlap_iff R o.1 o.2.1 o.2.2.1 o.2.2.2 u v)

/-- **When the completion of the proof is complete.**  The system that the proof obtains from `R`
along a list of overlaps always has the relations of `R`.  It is complete for a reduction ordering
exactly when its rules replace words by smaller ones and a round of the official completion adds no
rule to it. -/
theorem isCompleteFor_complete_iff (o : ReductionOrder Bool) (R : StringRewritingSystem Bool)
    (l : List (ℕ × ℕ × ℕ × Bool)) : IsCompleteFor o R (Rewriting.complete R l) ↔
      o.Directs (Rewriting.complete R l) ∧
        addCriticalPairs o (Rewriting.complete R l) = some (Rewriting.complete R l) :=
  ⟨fun h => ⟨h.directs, (addCriticalPairs_eq_self_iff h.directs).2 h.confluent⟩, fun h =>
    ⟨h.1, (addCriticalPairs_eq_self_iff h.1).1 h.2, eqvGen_complete_iff l R⟩⟩

/-- **The official completion from that of the proof.**  If the system that the proof obtains from
`R` is complete for a total ordering, then the official completion of `R` consists of its rules,
without the superfluous ones. -/
theorem exists_mem_complete {o : ReductionOrder Bool} [Std.Trichotomous o.lt]
    {l : List (ℕ × ℕ × ℕ × Bool)} (h : IsCompleteFor o R (Rewriting.complete R l)) :
    ∃ S, some S ∈ R.complete o ∧ S.Perm (interreduce (Rewriting.complete R l)) :=
  h.interreduce.1.exists_mem_complete h.interreduce.2 (List.nodup_dedup _) none_notMem_complete

/-! ### The triangle groups -/

/-- The relations of the triangle group `(2, 3, n)` are the official ones with the names of the
letters exchanged. -/
theorem triangleRules_eq (n : ℕ) : NormalSurfaces.SeifertClass.triangleRules n =
    (StringRewritingSystem.triangleRules 2 3 n).map fun s => (s.1.map not, s.2.map not) := by
  simp [NormalSurfaces.SeifertClass.triangleRules, StringRewritingSystem.triangleRules]

/-- The overlaps along which the proof completes the relations of the triangle groups `(2, 3, n)`,
for `n = 3, 4, 5`. -/
def overlaps : ℕ → List (ℕ × ℕ × ℕ × Bool)
  | 3 => [(2, 1, 1, true), (3, 0, 1, true), (0, 4, 1, true), (0, 3, 1, false), (1, 6, 1, true)]
  | 4 => [(2, 1, 1, true), (3, 0, 1, true), (0, 4, 1, false), (4, 1, 1, false), (5, 6, 1, true)]
  | 5 => [(2, 1, 1, true), (3, 0, 1, true), (4, 1, 1, true), (0, 5, 1, false), (5, 0, 1, false),
      (7, 6, 2, true), (4, 7, 1, true), (0, 9, 1, false), (7, 10, 2, true)]
  | _ => []

/-- The rules that are left of the completed systems of the proof for `n = 3, 4, 5` when the
superfluous ones are taken out. -/
def reducedRules : ℕ → StringRewritingSystem Bool
  | 3 => [([true, true], []), ([false, false, false], []),
      ([true, false, true, false], [false, false, true]),
      ([true, false, false, true], [false, true, false]),
      ([false, true, false, true], [true, false, false]),
      ([false, false, true, false, false], [true, false, true])]
  | 4 => [([true, true], []), ([false, false, false], []),
      ([false, true, false, true, false], [true, false, false, true]),
      ([false, false, true, false, false], [true, false, true, false, true]),
      ([false, true, false, false, true, false, true],
        [true, false, true, false, false, true, false])]
  | 5 => [([true, true], []), ([false, false, false], []),
      ([false, true, false, true, false, true], [true, false, false, true, false, false]),
      ([false, false, true, false, false, true], [true, false, true, false, true, false]),
      ([false, false, true, false, true, false, false, true, false, false],
        [true, false, true, false, true, false, false, true, false, true]),
      ([false, true, false, true, false, false, true, false, true, false],
        [true, false, false, true, false, true, false, false, true]),
      ([false, true, false, false, true, false, true, false, false, true, false, true],
        [true, false, true, false, false, true, false, true, false, false, true, false])]
  | _ => []

/-- The rules of a system replace words by smaller ones in the length-lexicographic ordering with
`true` before `false` if they pass a finite check. -/
theorem directs_iff : (ReductionOrder.shortlex (α := Bool) (· > ·)).Directs R ↔
    ∀ s ∈ R, s.2.length < s.1.length ∨ s.2.length = s.1.length ∧ List.Lex (· > ·) s.2 s.1 :=
  forall₂_congr fun _ _ => List.shortlex_def

/-- **The systems in the proof are complete.** For `n = 3, 4, 5` the proof completes the relations
of the triangle group `(2, 3, n)` to a system that is complete for the length-lexicographic ordering
of the words. -/
theorem isCompleteFor_triangleRules : ∀ n ∈ [3, 4, 5],
    IsCompleteFor (ReductionOrder.shortlex (α := Bool) (· > ·))
      (NormalSurfaces.SeifertClass.triangleRules n)
      (Rewriting.complete (NormalSurfaces.SeifertClass.triangleRules n) (overlaps n)) := by
  have h1 : ∀ n ∈ [3, 4, 5], ∀ s ∈ reducedRules n, s.1 ≠ [] ∧ (s.2.length < s.1.length ∨
      s.2.length = s.1.length ∧ List.Lex (· > ·) s.2 s.1) ∧
        ∃ t ∈ Rewriting.complete (NormalSurfaces.SeifertClass.triangleRules n) (overlaps n),
          t.1 = s.1 := by
    decide +kernel
  have h2 : ∀ n ∈ [3, 4, 5], ∀ p ∈ criticalPairs (reducedRules n),
      Rewriting.reduce (reducedRules n) 10 p.1 = Rewriting.reduce (reducedRules n) 10 p.2 := by
    decide +kernel
  have h3 : ∀ n ∈ [3, 4, 5], ∀ s ∈ Rewriting.complete
      (NormalSurfaces.SeifertClass.triangleRules n) (overlaps n), (s.2.length < s.1.length ∨
        s.2.length = s.1.length ∧ List.Lex (· > ·) s.2 s.1) ∧
          Rewriting.reduce (reducedRules n) 10 s.1 = Rewriting.reduce (reducedRules n) 10 s.2 := by
    decide +kernel
  intro n hn
  have hT := directs_iff.2 fun s hs => (h1 n hn s hs).2.1
  have hS := directs_iff.2 fun s hs => (h3 n hn s hs).1
  have hr := reduce_eq fun s hs => (h1 n hn s hs).1
  refine ⟨hS, (confluent_of_reducible (confluent_of_reduce_eq hT 10 fun p hp => ?_) hS
    (fun s hs => ?_) fun s hs => ?_).1, eqvGen_complete_iff _ _⟩
  · rw [← hr, ← hr, h2 n hn p hp]
  · exact (eqvGen_reduce 10 _).trans _ _ _ ((h3 n hn s hs).2 ▸ (eqvGen_reduce 10 _).symm)
  · obtain ⟨t, ht, hts⟩ := (h1 n hn s hs).2.2
    exact ⟨t, ht, hts ▸ List.infix_rfl⟩

/-- **The official completion of the triangle relations.** For `n = 3, 4, 5` Knuth–Bendix completion
for the length-lexicographic ordering of the words turns the relations of the triangle group
`(2, 3, n)` into the rules of the completed system in the proof, without the superfluous ones. -/
theorem exists_mem_complete_triangleRules (n : ℕ) (hn : n ∈ [3, 4, 5]) :
    ∃ S, some S ∈ StringRewritingSystem.complete (ReductionOrder.shortlex (· > ·))
        (NormalSurfaces.SeifertClass.triangleRules n) ∧ S.Perm (interreduce
        (Rewriting.complete (NormalSurfaces.SeifertClass.triangleRules n) (overlaps n))) :=
  exists_mem_complete (isCompleteFor_triangleRules n hn)

/-- **Without overlaps nothing is completed.** Along the empty list the completion of the proof
leaves the relations of the triangle group `(2, 3, 3)` as they are, and this is not a complete
system, for any ordering of the words: `x x y x y x y` reduces to `x` and to `y x y x y`. -/
theorem not_isCompleteFor_complete_nil (o : ReductionOrder Bool) :
    ¬ IsCompleteFor o (NormalSurfaces.SeifertClass.triangleRules 3)
      (Rewriting.complete (NormalSurfaces.SeifertClass.triangleRules 3) []) := by
  intro h
  have h1 : StringRewritingSystem.Step (NormalSurfaces.SeifertClass.triangleRules 3)
      [true, true, false, true, false, true, false] [true] :=
    ⟨([true, false, true, false, true, false], []), by decide, [true], [], rfl, rfl⟩
  have h2 : StringRewritingSystem.Step (NormalSurfaces.SeifertClass.triangleRules 3)
      [true, true, false, true, false, true, false] [false, true, false, true, false] :=
    ⟨([true, true], []), by decide, [], [false, true, false, true, false], rfl, rfl⟩
  have := eq_of_confluent h.confluent (.trans _ _ _ (.symm _ _ (.rel _ _ h1)) (.rel _ _ h2))
    (leftmostStep_eq_none_iff.1 (by decide)) (leftmostStep_eq_none_iff.1 (by decide))
  exact absurd this (by decide)

end Published3.Links.StringRewriting
