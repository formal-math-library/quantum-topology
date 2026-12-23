/-
The edges along the loop of a plaquette of the half space.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Mathlib.Tactic.FinCases

/-!
# The edges along the loop of a plaquette

An edge of the resolved lattice and the sense in which an end leaves along it determine the end and
its node.  The loop of a plaquette leaves each visit by the edge by which it comes to the next one,
in the opposite sense.  So no other node has an end on an edge of the loop.

## Main results

* `HigherFusion.WalkerWang.endEdge_inj`: an edge has one end in each sense.
* `HigherFusion.WalkerWang.joins_visit`: consecutive visits.
* `HigherFusion.WalkerWang.eq_visit_of_endEdge_eq`: the ends on an edge of the loop.
-/

namespace HigherFusion.WalkerWang

open HalfSpaceLattice

/-- Whether an end points along its axis or along the segment. -/
def End.sense : End → Bool
  | Sum.inl d => d.2
  | Sum.inr s => s

variable {S : HalfSpaceLattice}

/-- An edge has at most one end in each sense. -/
theorem endEdge_inj {x y : Node} {e e' : End} (he : e ∈ S.ends x) (he' : e' ∈ S.ends y)
    (h : endEdge x e = endEdge y e') (hs : End.sense e = End.sense e') : x = y ∧ e = e' := by
  obtain ⟨⟨x₀, x₁, x₂⟩, k⟩ := x
  obtain ⟨⟨y₀, y₁, y₂⟩, l⟩ := y
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  rcases e with ⟨i, s⟩ | s <;> rcases e' with ⟨i', s'⟩ | s'
  · obtain rfl : s = s' := hs
    simp only [endEdge, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, rfl⟩ := h
    obtain ⟨hx, hk⟩ := he
    obtain ⟨hy, hl⟩ := he'
    obtain ⟨rfl, rfl, rfl⟩ : x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := by
      cases s
      · have hx' : i = 2 → x₂ ≠ 0 := fun h' h'' => hx ⟨by rw [h'], h''⟩
        have hy' : i = 2 → y₂ ≠ 0 := fun h' h'' => hy ⟨by rw [h'], h''⟩
        fin_cases i <;> simp at hp hx' hy' <;> omega
      · simpa using hp
    obtain rfl : k = l := hk.symm.trans hl
    exact ⟨rfl, rfl⟩
  · simp [endEdge] at h
  · simp [endEdge] at h
  · obtain rfl : s = s' := hs
    simp only [endEdge, Sum.inr.injEq] at h
    obtain ⟨hp, hk⟩ := Sigma.mk.inj_iff.1 h
    cases hp
    have hk := congrArg Fin.val (eq_of_heq hk)
    have := k.isLt
    have := l.isLt
    have := two_lt_nodeCount (x₀, x₁, x₂)
    obtain rfl : k = l := by
      cases s <;> simp only [IsEndAt] at he he' <;> simp at hk <;> exact Fin.ext (by omega)
    exact ⟨rfl, rfl⟩

/-- The edge out of `v` is the edge into `w`, in the opposite senses. -/
def Joins (v w : Visit) : Prop :=
  endEdge v.node v.forth = endEdge w.node w.back ∧ End.sense v.forth = !End.sense w.back

section Corner

variable (S) (p : Point) (u w : Fin 3 × Bool)

/-- The first visit of a corner comes by the first axis, at its node. -/
theorem cornerVisits_head :
    ∃ v, (S.cornerVisits p u w).head? = some v ∧ v.node = ⟨p, S.nodeOf p u⟩ ∧
      v.back = Sum.inl u := by
  have hu := (S.nodeOf p u).isLt
  refine ⟨_, by rw [HalfSpaceLattice.cornerVisits, List.range_succ_eq_map]; rfl, ?_, ?_⟩
  · refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp
    omega
  · simp

/-- The last visit of a corner goes by the second axis, at its node. -/
theorem cornerVisits_getLast :
    ∃ v, (S.cornerVisits p u w).getLast? = some v ∧ v.node = ⟨p, S.nodeOf p w⟩ ∧
      v.forth = Sum.inl w := by
  have hw := (S.nodeOf p w).isLt
  refine ⟨_, by rw [HalfSpaceLattice.cornerVisits, List.range_succ]; simp; rfl, ?_, ?_⟩
  · refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp only
    split_ifs <;> omega
  · simp only [Visit.forth]
    rw [if_pos]
    split_ifs <;> omega

/-- Consecutive visits of a corner join. -/
theorem cornerVisits_isChain : (S.cornerVisits p u w).IsChain Joins := by
  refine List.isChain_iff_getElem.2 fun t ht => ?_
  simp only [HalfSpaceLattice.cornerVisits, List.length_map, List.length_range] at ht
  simp only [HalfSpaceLattice.cornerVisits, List.getElem_map, List.getElem_range]
  have hu := (S.nodeOf p u).isLt
  have hw := (S.nodeOf p w).isLt
  by_cases hij : (S.nodeOf p u : ℕ) ≤ S.nodeOf p w
  · simp only [hij, if_true, decide_true, Bool.not_true]
    rw [if_neg (show ¬((S.nodeOf p u : ℕ) + t = S.nodeOf p w) by omega),
      if_neg (show ¬((S.nodeOf p u : ℕ) + (t + 1) = S.nodeOf p u) by omega)]
    refine ⟨congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))), rfl⟩
    simp
    omega
  · simp only [hij, if_false, decide_false, Bool.not_false]
    rw [if_neg (show ¬((S.nodeOf p u : ℕ) - t = S.nodeOf p w) by omega),
      if_neg (show ¬((S.nodeOf p u : ℕ) - (t + 1) = S.nodeOf p u) by omega)]
    refine ⟨congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))), rfl⟩
    simp
    omega

/-- The visits of a corner are at different nodes of its point. -/
theorem cornerVisits_nodup : ((S.cornerVisits p u w).map Visit.node).Nodup := by
  simp only [HalfSpaceLattice.cornerVisits, List.map_map]
  refine List.nodup_range.map_on fun a ha b hb h => ?_
  simp only [List.mem_range] at ha hb
  simp only [Function.comp, Visit.node] at h
  have h := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  have := (S.nodeOf p u).isLt
  have := (S.nodeOf p w).isLt
  simp only at h
  split_ifs at h <;> omega

/-- The nodes of a corner are nodes of its point. -/
theorem cornerVisits_fst {v : Visit} (hv : v ∈ S.cornerVisits p u w) : v.node.1 = p := by
  simp only [HalfSpaceLattice.cornerVisits, List.mem_map] at hv
  obtain ⟨t, -, rfl⟩ := hv
  rfl

/-- The two ends of a visit on the loop are ends at its node, and they differ. -/
theorem cornerVisits_mem_ends (hu : HasAxis p u) (hw : HasAxis p w) (huw : u ≠ w) {v : Visit}
    (hv : v ∈ S.cornerVisits p u w) :
    v.back ∈ S.ends v.node ∧ v.forth ∈ S.ends v.node ∧ v.back ≠ v.forth := by
  simp only [HalfSpaceLattice.cornerVisits, List.mem_map, List.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  have hi := (S.nodeOf p u).isLt
  have hj := (S.nodeOf p w).isLt
  simp only [Visit.back, Visit.forth, Visit.node, ends, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hij : (S.nodeOf p u : ℕ) ≤ S.nodeOf p w
  · simp only [hij, if_true, decide_true, Bool.not_true]
    by_cases h : (S.nodeOf p u : ℕ) + t = S.nodeOf p u <;>
      by_cases h' : (S.nodeOf p u : ℕ) + t = S.nodeOf p w
    · rw [if_pos h, if_pos h']
      exact ⟨⟨hu, Fin.ext (by simp; omega)⟩, ⟨hw, Fin.ext (by simp; omega)⟩, by simpa using huw⟩
    · rw [if_pos h, if_neg h']
      exact ⟨⟨hu, Fin.ext (by simp; omega)⟩, by simp [IsEndAt]; omega, by simp⟩
    · rw [if_neg h, if_pos h']
      exact ⟨by simp [IsEndAt]; omega, ⟨hw, Fin.ext (by simp; omega)⟩, by simp⟩
    · rw [if_neg h, if_neg h']
      exact ⟨by simp [IsEndAt]; omega, by simp [IsEndAt]; omega, by simp⟩
  · simp only [hij, if_false, decide_false, Bool.not_false]
    by_cases h : (S.nodeOf p u : ℕ) - t = S.nodeOf p u <;>
      by_cases h' : (S.nodeOf p u : ℕ) - t = S.nodeOf p w
    · omega
    · rw [if_pos h, if_neg h']
      exact ⟨⟨hu, Fin.ext (by simp; omega)⟩, by simp [IsEndAt]; omega, by simp⟩
    · rw [if_neg h, if_pos h']
      exact ⟨by simp [IsEndAt]; omega, ⟨hw, Fin.ext (by simp; omega)⟩, by simp⟩
    · rw [if_neg h, if_neg h']
      exact ⟨by simp [IsEndAt]; omega, by simp [IsEndAt]; omega, by simp⟩

end Corner

/-- An edge of an axis joins a corner to that at the next point. -/
theorem joins_step (p : Point) (i : Fin 3) {v w : Visit} (hv : v.node.1 = p)
    (hw : w.node.1 = step p i) :
    (v.forth = Sum.inl (i, true) → w.back = Sum.inl (i, false) → Joins v w) ∧
      (w.forth = Sum.inl (i, false) → v.back = Sum.inl (i, true) → Joins w v) := by
  have key : endEdge w.node (Sum.inl (i, false)) = endEdge v.node (Sum.inl (i, true)) := by
    obtain ⟨a, b, c⟩ := p
    simp only [endEdge, hv, hw]
    fin_cases i <;> simp [step]
  exact ⟨fun h h' => ⟨by rw [h, h', key], by rw [h, h']; rfl⟩,
    fun h h' => ⟨by rw [h, h', key], by rw [h, h']; rfl⟩⟩

/-- The visits of a loop: joined in a row and round, at different nodes, with two ends there. -/
theorem visits_spec (P : Plaquette) :
    (S.visits P).IsChain Joins ∧
      (∀ v ∈ (S.visits P).getLast?, ∀ w ∈ (S.visits P).head?, Joins v w) ∧
      ((S.visits P).map Visit.node).Nodup ∧
      ∀ v ∈ S.visits P, v.back ∈ S.ends v.node ∧ v.forth ∈ S.ends v.node ∧ v.back ≠ v.forth := by
  obtain ⟨p, n⟩ := P
  set i := n + 1
  set j := n + 2
  have hij : i ≠ j := by simp [i, j]
  set A := S.cornerVisits p (j, true) (i, true)
  set B := S.cornerVisits (step p i) (i, false) (j, true)
  set C := S.cornerVisits (step (step p i) j) (j, false) (i, false)
  set D := S.cornerVisits (step p j) (i, true) (j, false)
  obtain ⟨a, ha, ha₁, ha₂⟩ := cornerVisits_head S p (j, true) (i, true)
  obtain ⟨a', ha', ha₁', ha₂'⟩ := cornerVisits_getLast S p (j, true) (i, true)
  obtain ⟨b, hb, hb₁, hb₂⟩ := cornerVisits_head S (step p i) (i, false) (j, true)
  obtain ⟨b', hb', hb₁', hb₂'⟩ := cornerVisits_getLast S (step p i) (i, false) (j, true)
  obtain ⟨c, hc, hc₁, hc₂⟩ := cornerVisits_head S (step (step p i) j) (j, false) (i, false)
  obtain ⟨c', hc', hc₁', hc₂'⟩ := cornerVisits_getLast S (step (step p i) j) (j, false) (i, false)
  obtain ⟨d, hd, hd₁, hd₂⟩ := cornerVisits_head S (step p j) (i, true) (j, false)
  obtain ⟨d', hd', hd₁', hd₂'⟩ := cornerVisits_getLast S (step p j) (i, true) (j, false)
  have hcomm : step (step p i) j = step (step p j) i := by
    obtain ⟨x, y, z⟩ := p
    fin_cases n <;> simp [i, j, step]
  have j₁ : Joins a' b :=
    (joins_step p i (congrArg Sigma.fst ha₁') (congrArg Sigma.fst hb₁)).1 ha₂' hb₂
  have j₂ : Joins b' c :=
    (joins_step (step p i) j (congrArg Sigma.fst hb₁') (congrArg Sigma.fst hc₁)).1 hb₂' hc₂
  have j₃ : Joins c' d :=
    (joins_step (step p j) i (congrArg Sigma.fst hd₁)
      ((congrArg Sigma.fst hc₁').trans hcomm)).2 hc₂' hd₂
  have j₄ : Joins d' a :=
    (joins_step p j (congrArg Sigma.fst ha₁) (congrArg Sigma.fst hd₁')).2 hd₂' ha₂
  have hv : S.visits (p, n) = A ++ B ++ C ++ D := rfl
  rw [hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.isChain_append, A, B, C, D, cornerVisits_isChain, List.getLast?_append,
      hb', hc', ha', hb, hc, hd, Option.mem_def, Option.some.injEq, Option.some_or, true_and]
    exact ⟨⟨by rintro _ rfl _ rfl; exact j₁, by rintro _ rfl _ rfl; exact j₂⟩,
      by rintro _ rfl _ rfl; exact j₃⟩
  · simp only [A, B, C, D, List.getLast?_append, List.head?_append, ha, hd', Option.mem_def,
      Option.some.injEq, Option.some_or]
    rintro _ rfl _ rfl
    exact j₄
  · simp only [List.map_append, List.nodup_append, A, B, C, D, cornerVisits_nodup, true_and,
      List.mem_append, List.mem_map]
    have hne : p ≠ step p i ∧ p ≠ step (step p i) j ∧ p ≠ step p j ∧
        step p i ≠ step (step p i) j ∧ step p i ≠ step p j ∧
          step (step p i) j ≠ step p j := by
      obtain ⟨x, y, z⟩ := p
      fin_cases n <;> simp [i, j, step]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ e
      have := congrArg Sigma.fst e
      rw [cornerVisits_fst S _ _ _ hv, cornerVisits_fst S _ _ _ hv'] at this
      exact hne.1 this
    · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) _ ⟨v', hv', rfl⟩ e <;>
      · have := congrArg Sigma.fst e
        rw [cornerVisits_fst S _ _ _ hv, cornerVisits_fst S _ _ _ hv'] at this
        simp [hne] at this
    · rintro _ ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) _ ⟨v', hv', rfl⟩ e <;>
      · have := congrArg Sigma.fst e
        rw [cornerVisits_fst S _ _ _ hv, cornerVisits_fst S _ _ _ hv'] at this
        simp [hne] at this
  · have hax : ∀ q d, (d.2 = false → d.1 = 2 → q.2.2 ≠ 0) → HasAxis q d :=
      fun q d h ⟨he, hz⟩ => h (by rw [he]) (by rw [he]) hz
    have hst : ∀ q : Point, ∀ k : Fin 3, k = 2 → (step q k).2.2 ≠ 0 := fun q k h => by
      simp [step, h]
    intro v hv
    simp only [A, B, C, D, List.mem_append] at hv
    rcases hv with ((hv | hv) | hv) | hv <;>
      refine cornerVisits_mem_ends S _ _ _ (hax _ _ ?_) (hax _ _ ?_) ?_ hv
    all_goals first
      | (simp; done)
      | exact fun _ h => hst _ _ h
      | exact fun _ h => hcomm ▸ hst _ _ h
      | simp [Prod.ext_iff, hij.symm]

/-- A list joined in a row and round is joined at each index and the next. -/
theorem joins_getElem_finRotate {L : List Visit} (hc : L.IsChain Joins)
    (hl : ∀ v ∈ L.getLast?, ∀ w ∈ L.head?, Joins v w) :
    ∀ i : Fin L.length, Joins L[(i : ℕ)] L[(finRotate _ i : ℕ)] := by
  intro i
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (show L.length ≠ 0 from fun h => by
    simpa [h] using i.isLt)
  by_cases h : (i : ℕ) + 1 < L.length
  · have he : (finRotate _ i : ℕ) = i + 1 := by
      have : NeZero L.length := ⟨by omega⟩
      rw [finRotate_apply, Fin.val_add_one_of_lt' h]
    simp only [he]
    exact List.isChain_iff_getElem.1 hc i h
  · have hi : (i : ℕ) = L.length - 1 := by omega
    have he : (finRotate _ i : ℕ) = 0 := by
      have : NeZero L.length := ⟨by omega⟩
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hi,
        show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    refine hl _ ?_ _ ?_
    · simp only [hi, Option.mem_def, List.getLast?_eq_getElem?]
      rw [List.getElem?_eq_getElem]
    · simp only [he, Option.mem_def, List.head?_eq_getElem?]
      rw [List.getElem?_eq_getElem]

variable (P : Plaquette)

/-- Consecutive visits join, the last to the first. -/
theorem joins_visit (i : Fin (loopLength S P)) :
    Joins (visit S P i) (visit S P (finRotate _ i)) :=
  joins_getElem_finRotate (visits_spec P).1 (visits_spec P).2.1 i

/-- The visits of a loop are at different nodes. -/
theorem visit_node_injective : Function.Injective fun i => (visit S P i).node := fun i j h =>
  Fin.ext ((visits_spec (S := S) P).2.2.1.getElem_inj_iff (i := i) (j := j)
    (hi := by simpa [loopLength] using i.isLt) (hj := by simpa [loopLength] using j.isLt) |>.1
      (by rw [List.getElem_map, List.getElem_map]; exact h))

/-- The two ends of a visit on the loop. -/
theorem visit_mem_ends (i : Fin (loopLength S P)) :
    (visit S P i).back ∈ S.ends (visit S P i).node ∧
      (visit S P i).forth ∈ S.ends (visit S P i).node ∧
        (visit S P i).back ≠ (visit S P i).forth :=
  (visits_spec P).2.2.2 _ (List.get_mem _ _)

/-- An end on the edge out of a visit is that end, or the end into the next one. -/
theorem eq_visit_of_endEdge_eq {x : Node} {e : End} (he : e ∈ S.ends x) {i : Fin (loopLength S P)}
    (h : endEdge x e = endEdge (visit S P i).node (visit S P i).forth) :
    (x = (visit S P i).node ∧ e = (visit S P i).forth) ∨
      (x = (visit S P (finRotate _ i)).node ∧ e = (visit S P (finRotate _ i)).back) := by
  obtain ⟨hj, hs⟩ := joins_visit (S := S) P i
  by_cases hb : End.sense e = End.sense (visit S P i).forth
  · exact Or.inl (endEdge_inj he (visit_mem_ends P i).2.1 h hb)
  · refine Or.inr (endEdge_inj he (visit_mem_ends P _).1 (h.trans hj) ?_)
    rw [hs] at hb
    simpa using hb

end HigherFusion.WalkerWang
