import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteShelling
import Canon.Published3.Coxeter.ReflectionOrder

/-!
# The order of the reflections of a finite Coxeter group

Some proofs order the reflections of a finite Coxeter group by keys: for a Coxeter element `c` with
the word `s₁ ⋯ sₙ` the key of the reflection in the positive root `c ^ k β_i`, where
`β_i = s₁ ⋯ s_(i-1) α_i`, is the pair `(k, i)` with the least `k`. This is the order in which the
reflections come up along the word when it is read again and again.

## Main result

* `Published3.Links.ReflectionOrder.comesBefore_iff`: the two orders agree.
-/

open GarsideBaxter List

namespace Published3.Links.ReflectionOrder

/-- The reflections along a product of two words. -/
theorem leftInvSeq_append {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ω ω' : List B) : cs.leftInvSeq (ω ++ ω') =
      cs.leftInvSeq ω ++ (cs.leftInvSeq ω').map (MulAut.conj (cs.wordProd ω)) := by
  induction ω with
  | nil => simp
  | cons s ω ih =>
    rw [cons_append, CoxeterSystem.leftInvSeq, ih, CoxeterSystem.leftInvSeq, map_append, map_map,
      cons_append, CoxeterSystem.wordProd_cons, map_mul]
    rfl

/-- An initial piece of a power of a word consists of full copies and an initial piece. -/
theorem exists_eq_append_take {B : Type*} {l u : List B} {m : ℕ}
    (h : u <+: (replicate m l).flatten) : ∃ k i, u = (replicate k l).flatten ++ l.take i := by
  induction m generalizing u with
  | zero => exact ⟨0, 0, by simpa using h⟩
  | succ m ih =>
    rw [replicate_succ, flatten_cons] at h
    rcases prefix_or_prefix_of_prefix h (prefix_append l _) with h' | ⟨v, rfl⟩
    · exact ⟨0, u.length, by simpa using prefix_iff_eq_take.1 h'⟩
    · obtain ⟨k, i, rfl⟩ := ih ((prefix_append_right_inj l).1 h)
      exact ⟨k + 1, i, by rw [replicate_succ, flatten_cons, append_assoc]⟩

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {l : List B}

/-- The reflections along an initial piece of a word without repetitions. -/
theorem mem_leftInvSeq_take (hl : l.Nodup) (hmem : ∀ b, b ∈ l) {i : ℕ} {b : M.Group} :
    b ∈ M.toCoxeterSystem.leftInvSeq (l.take i) ↔
      ∃ s, l.idxOf s < i ∧ reflectionOf M (projectiveRoot M l s) = b := by
  have h (s : B) : reflectionOf M (projectiveRoot M l s) =
      M.toCoxeterSystem.wordProd (l.take (l.idxOf s)) * M.toCoxeterSystem.simple s *
        (M.toCoxeterSystem.wordProd (l.take (l.idxOf s)))⁻¹ := by
    rw [projectiveRoot, reflectionOf_titsRepresentation (isRoot_single M s), reflectionOf_single,
      M.toCoxeterSystem_simple]
  rw [CoxeterSystem.leftInvSeq_take, mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < l.length := by simpa using (lt_min_iff.1 hj).2
    have hidx : l.idxOf l[j] = j := hl.idxOf_getElem j hj'
    exact ⟨l[j], hidx.trans_lt (lt_min_iff.1 hj).1, by
      rw [h, hidx, CoxeterSystem.getElem_leftInvSeq _ _ _ hj']⟩
  · rintro ⟨s, hs, rfl⟩
    have hs' : l.idxOf s < l.length := idxOf_lt_length_iff.2 (hmem s)
    exact ⟨l.idxOf s, lt_min hs (by simpa using hs'), by
      rw [h, CoxeterSystem.getElem_leftInvSeq _ _ _ hs', getElem_idxOf hs']⟩

variable [Finite M.Group] {t t' : M.Group}

/-- A reflection that comes up along the `k`-th copy of the word, but not later than its key says,
comes up exactly in the place of its key. -/
theorem mem_map_conj_iff (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (ht : M.toCoxeterSystem.IsReflection t)
    {k i : ℕ} (hk : k ≤ exitTime M l (positiveRoot M t)) :
    t ∈ (M.toCoxeterSystem.leftInvSeq (l.take i)).map
        (MulAut.conj (M.toCoxeterSystem.wordProd l ^ k)) ↔
      k = exitTime M l (positiveRoot M t) ∧
        (ofLex (rootKey M l (positiveRoot M t))).2 < i := by
  obtain ⟨h1, h2, h3⟩ := positiveRoot_spec ht
  obtain ⟨hpos, s, hs, hsα⟩ := rootKey_spec hl (fun x ↦ eq_zero_of_coxeter_eq_self M hl hmem) h1 h2
  set α := positiveRoot M t
  set c := M.toCoxeterSystem.wordProd l
  rw [mem_map]
  constructor
  · rintro ⟨b, hb, hbt⟩
    obtain ⟨s', hs', rfl⟩ := (mem_leftInvSeq_take hl hmem).1 hb
    have hroot : M.titsRepresentation (c⁻¹ ^ k) α = projectiveRoot M l s' := by
      refine eq_of_reflectionOf_eq (h1.apply _) (isRoot_projectiveRoot M l s') (hpos k hk)
        (projectiveRoot_nonneg M hl hmem s') ?_
      rw [reflectionOf_titsRepresentation h1, h3, ← hbt, MulAut.conj_apply]
      group
    have hle : exitTime M l α ≤ k := Nat.sInf_le (by
      change M.titsRepresentation (c⁻¹ ^ (k + 1)) α ≤ 0
      rw [pow_succ', map_mul, Module.End.mul_apply, hroot]
      exact coxeter_inv_projectiveRoot_nonpos M hl hmem s')
    obtain rfl := le_antisymm hk hle
    exact ⟨rfl, lt_of_le_of_lt (Nat.sInf_le (m := l.idxOf s') ⟨s', rfl, hroot⟩) hs'⟩
  · rintro ⟨rfl, hi⟩
    refine ⟨_, (mem_leftInvSeq_take hl hmem).2 ⟨s, hs ▸ hi, rfl⟩, ?_⟩
    rw [← hsα, reflectionOf_titsRepresentation h1, h3, MulAut.conj_apply]
    group

/-- The reflections along an initial piece of a power of the word are those with smaller keys. -/
theorem mem_leftInvSeq_iff (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
    (ht : M.toCoxeterSystem.IsReflection t) (k i : ℕ) :
    t ∈ M.toCoxeterSystem.leftInvSeq ((replicate k l).flatten ++ l.take i) ↔
      reflectionKey M l t < toLex (k, i) := by
  have hprod (k : ℕ) : M.toCoxeterSystem.wordProd (replicate k l).flatten =
      M.toCoxeterSystem.wordProd l ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [replicate_succ, flatten_cons, CoxeterSystem.wordProd_append, ih, pow_succ']
  have hlen : (ofLex (rootKey M l (positiveRoot M t))).2 < l.length := by
    obtain ⟨h1, h2, -⟩ := positiveRoot_spec ht
    obtain ⟨-, s, hs, -⟩ :=
      rootKey_spec hl (fun x ↦ eq_zero_of_coxeter_eq_self M hl hmem) h1 h2
    exact hs ▸ idxOf_lt_length_iff.2 (hmem s)
  have hfull (k : ℕ) : t ∈ M.toCoxeterSystem.leftInvSeq (replicate k l).flatten ↔
      exitTime M l (positiveRoot M t) < k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [replicate_succ', flatten_append, flatten_singleton, leftInvSeq_append, mem_append, ih,
        hprod]
      rcases lt_or_ge (exitTime M l (positiveRoot M t)) k with h | h
      · exact iff_of_true (.inl h) (by omega)
      · have := mem_map_conj_iff hl hmem ht (i := l.length) h
        rw [take_length] at this
        rw [this]
        omega
  rw [leftInvSeq_append, mem_append, hfull, hprod, Prod.Lex.lt_iff]
  rcases lt_or_ge (exitTime M l (positiveRoot M t)) k with h | h
  · exact iff_of_true (.inl h) (.inl h)
  · rw [mem_map_conj_iff hl hmem ht h]
    exact or_congr_right (and_congr_left' eq_comm)

/-- **The order of the reflections.** In a finite Coxeter group, with a word that has each simple
reflection once, one reflection comes before another along the word exactly if its key is
smaller. -/
theorem comesBefore_iff (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
    (ht : M.toCoxeterSystem.IsReflection t) (ht' : M.toCoxeterSystem.IsReflection t') :
    Published3.Coxeter.ComesBefore M.toCoxeterSystem l t t' ↔
      reflectionKey M l t < reflectionKey M l t' := by
  constructor
  · rintro ⟨m, u, hu, h, h'⟩
    obtain ⟨k, i, rfl⟩ := exists_eq_append_take hu
    rw [mem_leftInvSeq_iff hl hmem ht] at h
    rw [mem_leftInvSeq_iff hl hmem ht', not_lt] at h'
    exact h.trans_le h'
  · intro h
    set p := ofLex (reflectionKey M l t')
    refine ⟨p.1 + 1, (replicate p.1 l).flatten ++ l.take p.2, ?_,
      (mem_leftInvSeq_iff hl hmem ht _ _).2 h,
      fun h' => ((mem_leftInvSeq_iff hl hmem ht' _ _).1 h').false⟩
    rw [replicate_succ', flatten_append, flatten_singleton]
    exact (prefix_append_right_inj _).2 (take_prefix _ _)

end Published3.Links.ReflectionOrder
