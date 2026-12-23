/-
The ends at a node of a lattice of the half space.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.LoopEdges

/-!
# The ends at a node

The six or five cubic edges at a vertex have different components along the splitting, so their
ranks are all numbers from zero and every node gets three ends.

## Main results

* `HigherFusion.WalkerWang.HalfSpaceLattice.card_ends`: every node has three ends.
* `HigherFusion.WalkerWang.HalfSpaceLattice.leg_iff`: the leg of a visit is the one end off the
  loop.
* `HigherFusion.WalkerWang.HalfSpaceLattice.existsUnique_odd_end`: at every node one end points
  against the two others along `f`, and these follow it counterclockwise in exactly one order.
-/

namespace HigherFusion.WalkerWang.HalfSpaceLattice

/-- Every node of every lattice has three ends. -/
theorem card_ends (S : HalfSpaceLattice) (x : Node) : (S.ends x).card = 3 := by
  classical
  obtain ⟨p, q⟩ := x
  set w : Fin 3 × Bool → ℝ := fun d => ∑ i, S.endVec (Sum.inl d) i * S.f i with hw
  have hval : ∀ d, w d = if d.2 then S.f d.1 else -S.f d.1 := fun d => by
    simp only [hw, endVec, axisVec]
    obtain ⟨i, s⟩ := d
    fin_cases i <;> cases s <;> simp
  have hinj : Function.Injective w := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    rw [hval, hval] at h
    have habs : |S.f i| = |S.f j| := by
      cases s <;> cases t <;> simp at h <;> first | simp [h] | simp [← h]
    obtain rfl : i = j := S.f_abs_injective habs
    have := S.f_ne_zero i
    cases s <;> cases t <;> simp at h ⊢ <;> exact this (by linarith)
  set D := Finset.univ.filter fun d : Fin 3 × Bool => HasAxis p d with hD
  have hmem : ∀ d, d ∈ D ↔ HasAxis p d := fun d => by simp [hD]
  set rk : Fin 3 × Bool → ℕ := fun d => (D.filter fun d' => w d' < w d).card with hrk
  have hlt : ∀ a ∈ D, ∀ b ∈ D, w a < w b → rk a < rk b := fun a ha b _ hab =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => by
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans hab⟩).2 ⟨a, by simp [ha, hab], by simp⟩)
  have hrinj : Set.InjOn rk D := fun a ha b hb hab => by
    rcases lt_trichotomy (w a) (w b) with h | h | h
    · exact absurd hab (hlt a ha b hb h).ne
    · exact hinj h
    · exact absurd hab (hlt b hb a ha h).ne'
  have himg : D.image rk = Finset.range D.card := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨d, hd, lt_irrefl _⟩))
    · rw [Finset.card_image_of_injOn hrinj, Finset.card_range]
  have hnode : ∀ d, (S.nodeOf p d : ℕ) = min (rk d - 1) (nodeCount p - 1) := fun d => by
    simp only [nodeOf, hrk, hD, Finset.filter_filter, hw]
  have haxis : ((Finset.univ.filter fun d => S.IsEndAt ⟨p, q⟩ (Sum.inl d)).card : ℕ) =
      ((Finset.range D.card).filter fun r => min (r - 1) (nodeCount p - 1) = q.1).card := by
    rw [← himg, Finset.filter_image, Finset.card_image_of_injOn
      (hrinj.mono fun d hd => (Finset.mem_filter.1 hd).1)]
    congr 1
    ext d
    simp [IsEndAt, Fin.ext_iff, hnode, hmem]
  have hsplit : (S.ends ⟨p, q⟩).card =
      (Finset.univ.filter fun d => S.IsEndAt ⟨p, q⟩ (Sum.inl d)).card +
        ((if q.1 + 1 < nodeCount p then 1 else 0) + if 0 < q.1 then 1 else 0) := by
    simp only [ends, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp [IsEndAt]
    congr
  rw [hsplit, haxis]
  have hq := q.isLt
  generalize (q : ℕ) = n at hq ⊢
  by_cases hp : p.2.2 = 0
  · have hc : D.card = 5 := by
      rw [show D = Finset.univ.erase (2, false) by
        ext d; simp [hmem, HasAxis, hp], Finset.card_erase_of_mem (by simp)]
      rfl
    rw [hc, show nodeCount p = 3 by simp [nodeCount, hp]]
    rw [show nodeCount p = 3 by simp [nodeCount, hp]] at hq
    have : ∀ m < 3, ((Finset.range 5).filter fun r => min (r - 1) (3 - 1) = m).card +
        ((if m + 1 < 3 then 1 else 0) + if 0 < m then 1 else 0) = 3 := by decide
    exact this _ hq
  · have hc : D.card = 6 := by
      rw [show D = Finset.univ by ext d; simp [hmem, HasAxis, hp]]
      rfl
    rw [hc, show nodeCount p = 4 by simp [nodeCount, hp]]
    rw [show nodeCount p = 4 by simp [nodeCount, hp]] at hq
    have : ∀ m < 4, ((Finset.range 6).filter fun r => min (r - 1) (4 - 1) = m).card +
        ((if m + 1 < 4 then 1 else 0) + if 0 < m then 1 else 0) = 3 := by decide
    exact this _ hq

/-- The leg is the one end of a visit's node off the loop. -/
theorem leg_iff (S : HalfSpaceLattice) (P : Plaquette) (i : Fin (loopLength S P)) (e : End) :
    e = S.leg (visit S P i) ↔ e ∈ S.ends (visit S P i).node ∧ e ≠ (visit S P i).back ∧
      e ≠ (visit S P i).forth := by
  have h3 := visit_mem_ends (S := S) P i
  revert h3
  generalize visit S P i = v
  rintro ⟨hb, hf, hbf⟩
  classical
  have h1 : (((S.ends v.node).erase v.back).erase v.forth).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hbf.symm, hf⟩),
      Finset.card_erase_of_mem hb, card_ends]
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1
  have key : ∀ e', (e' ∈ S.ends v.node ∧ e' ≠ v.back ∧ e' ≠ v.forth) ↔ e' = l := fun e' => by
    rw [← Finset.mem_singleton, ← hl, Finset.mem_erase, Finset.mem_erase]
    tauto
  have hleg : S.leg v = l := by
    unfold leg
    split_ifs with h
    · exact (key _).1 h.choose_spec
    · exact absurd ⟨l, (key l).2 rfl⟩ h
  rw [key, hleg]


section Odd

variable (S : HalfSpaceLattice) {x : Node}

/-- The turn from one end to another as the viewer sees it. -/
noncomputable abbrev turn (e e' : End) : ℝ := det3 (S.endVec e) (S.endVec e') (-S.n)

/-- Turns are antisymmetric. -/
theorem det3_swap (u v w : Fin 3 → ℝ) : det3 v u w = -det3 u v w := by
  unfold det3
  ring

/-- The component of a cubic end along `f`. -/
theorem endVec_inl_dot (d : Fin 3 × Bool) :
    ∑ i, S.endVec (Sum.inl d) i * S.f i = if d.2 then S.f d.1 else -S.f d.1 := by
  obtain ⟨i, s⟩ := d
  fin_cases i <;> cases s <;> simp [endVec, axisVec]

/-- At the first node of a segment the cubic ends enter, at the last they leave. -/
theorem leaves_inl_of_isEndAt {d : Fin 3 × Bool} (h : S.IsEndAt x (Sum.inl d)) :
    (x.2.1 = 0 → S.leaves (Sum.inl d) = false) ∧
      (x.2.1 + 1 = nodeCount x.1 → S.leaves (Sum.inl d) = true) := by
  classical
  set w : Fin 3 × Bool → ℝ := fun d => ∑ i, S.endVec (Sum.inl d) i * S.f i with hw
  have hval : ∀ d, w d = if d.2 then S.f d.1 else -S.f d.1 := S.endVec_inl_dot
  have hne : ∀ d, w d ≠ 0 := fun d => by
    rw [hval]
    split_ifs <;> simp [S.f_ne_zero]
  set D := Finset.univ.filter fun d : Fin 3 × Bool => HasAxis x.1 d with hD
  set rk := (D.filter fun d' => w d' < w d).card with hrk
  have hq : (x.2 : ℕ) = min (rk - 1) (nodeCount x.1 - 1) := by
    rw [← h.2]
    simp only [nodeOf, hrk, hD, Finset.filter_filter, hw]
  -- at least two ends go each way
  set N := D.filter fun d' => w d' < 0 with hN
  set Q := D.filter fun d' => 0 < w d' with hQ
  have hpair : ∀ i : Fin 3, i ≠ 2 →
      ((i, true) ∈ Q ∧ (i, false) ∈ N) ∨ ((i, true) ∈ N ∧ (i, false) ∈ Q) := fun i hi => by
    have hh : ∀ s, (i, s) ∈ D := fun s => by simp [hD, HasAxis, hi]
    rcases lt_or_gt_of_ne (S.f_ne_zero i) with hf | hf
    · exact Or.inr (by simp [hN, hQ, hh, hval, hf])
    · exact Or.inl (by simp [hN, hQ, hh, hval, hf])
  have hN2 : 2 ≤ N.card ∧ 2 ≤ Q.card := by
    have h0 := hpair 0 (by decide)
    have h1 := hpair 1 (by decide)
    constructor <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      first
        | exact Finset.one_lt_card.2 ⟨_, h0.2, _, h1.2, by simp⟩
        | exact Finset.one_lt_card.2 ⟨_, h0.1, _, h1.1, by simp⟩
        | exact Finset.one_lt_card.2 ⟨_, h0.2, _, h1.1, by simp⟩
        | exact Finset.one_lt_card.2 ⟨_, h0.1, _, h1.2, by simp⟩
  have hcard : D.card = nodeCount x.1 + 2 := by
    by_cases hp : x.1.2.2 = 0
    · rw [show D = Finset.univ.erase (2, false) by ext d; simp [hD, HasAxis, hp],
        Finset.card_erase_of_mem (by simp), show nodeCount x.1 = 3 by simp [nodeCount, hp]]
      rfl
    · rw [show D = Finset.univ by ext d; simp [hD, HasAxis, hp],
        show nodeCount x.1 = 4 by simp [nodeCount, hp]]
      rfl
  have h2 := two_lt_nodeCount x.1
  constructor
  · intro h0
    simp only [leaves, decide_eq_false_iff_not, not_lt]
    by_contra hpos
    have : N.card ≤ rk := Finset.card_le_card fun c hc => by
      simp only [hN, Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans (not_le.1 hpos)⟩
    omega
  · intro hl
    simp only [leaves, decide_eq_true_eq]
    by_contra hneg
    have hlt : w d < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hne d)
    have hdN : d ∈ N := Finset.mem_filter.2 ⟨by simp [hD, h.1], hlt⟩
    have h1 : rk + 1 ≤ N.card := Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => by
      simp only [hN, Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans hlt⟩).2 ⟨d, hdN, by simp⟩)
    have hdisj : Disjoint N Q := Finset.disjoint_filter.2 fun c _ a b => lt_asymm a b
    have h3 : N.card + Q.card ≤ D.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    omega

/-- The piece ahead leaves and the piece behind enters. -/
theorem leaves_inr (s : Bool) : S.leaves (Sum.inr s) = s := by
  have hf : 0 < ∑ i, S.f i * S.f i := Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨0, Finset.mem_univ _, mul_self_pos.2 (S.f_ne_zero 0)⟩
  cases s <;> simp [leaves, endVec, hf, hf.le]

/-- A cubic end and a piece of the segment never line up for the viewer. -/
theorem turn_inl_inr (d : Fin 3 × Bool) (s : Bool) : S.turn (Sum.inl d) (Sum.inr s) ≠ 0 := by
  have h := S.f_transverse d
  cases s <;> simp only [turn, endVec, Bool.false_eq_true, if_false, if_true] <;>
    simp only [det3, Pi.neg_apply] at h ⊢ <;> intro h0 <;> exact h (by linarith)

/-- Cubic ends along different axes never line up for the viewer. -/
theorem turn_inl_inl {d d' : Fin 3 × Bool} (h : d.1 ≠ d'.1) :
    S.turn (Sum.inl d) (Sum.inl d') ≠ 0 := by
  have hn : ∀ i, S.n i ≠ 0 := fun i => by
    simpa [Pi.single_apply] using S.n_generic (Pi.single i 1) (by simp)
  obtain ⟨i, s⟩ := d
  obtain ⟨j, t⟩ := d'
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (cases s <;> cases t <;> simp [turn, det3, endVec, axisVec, hn])

/-- The three ends of a node: the odd one and two with the same sense, none of them lined up
except the two pieces of the segment, which are opposite. -/
theorem exists_odd_end (x : Node) : ∃ r a b : End, S.ends x = {r, a, b} ∧
    S.leaves a = S.leaves b ∧ S.leaves r ≠ S.leaves a ∧ S.turn r a ≠ 0 ∧ S.turn a b ≠ 0 ∧
    (S.turn b r ≠ 0 ∨ S.turn r a = S.turn a b) := by
  classical
  have hmem : ∀ e, e ∈ S.ends x ↔ S.IsEndAt x e := fun e => by simp [ends]
  have hl := fun d (h : Sum.inl d ∈ S.ends x) => S.leaves_inl_of_isEndAt ((hmem _).1 h)
  have hq := x.2.isLt
  have h2 := two_lt_nodeCount x.1
  have hfalse : Sum.inr false ∈ S.ends x ↔ 0 < x.2.1 := hmem _
  have htrue : Sum.inr true ∈ S.ends x ↔ x.2.1 + 1 < nodeCount x.1 := hmem _
  by_cases hmid : 0 < x.2.1 ∧ x.2.1 + 1 < nodeCount x.1
  · -- a middle node: both pieces and one cubic end
    obtain ⟨d, hd⟩ : ∃ d, S.ends x = {Sum.inr false, Sum.inr true, Sum.inl d} := by
      have hc : ((S.ends x).erase (Sum.inr false) |>.erase (Sum.inr true)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by simp, htrue.2 hmid.2⟩),
          Finset.card_erase_of_mem (hfalse.2 hmid.1), S.card_ends]
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 hc
      have he' := he.symm ▸ Finset.mem_singleton_self e
      simp only [Finset.mem_erase] at he'
      rcases e with d | s
      · refine ⟨d, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
        · simp [Finset.insert_subset_iff, hfalse.2 hmid.1, htrue.2 hmid.2, he'.2.2]
        · simp [S.card_ends]
      · cases s <;> simp at he'
    have hp : ∀ s, S.turn (Sum.inr s) (Sum.inl d) ≠ 0 := fun s => by
      simpa [turn, det3_swap _ (S.endVec (Sum.inl d))] using S.turn_inl_inr d s
    refine ⟨Sum.inr (!S.leaves (Sum.inl d)), Sum.inl d, Sum.inr (S.leaves (Sum.inl d)), ?_,
      ?_, ?_, hp _, S.turn_inl_inr _ _, Or.inr ?_⟩
    · rw [hd]
      ext e
      cases hs : S.leaves (Sum.inl d) <;> simp <;> tauto
    · rw [leaves_inr]
    · rw [leaves_inr]; simp
    · cases hs : S.leaves (Sum.inl d) <;> simp [turn, det3, endVec] <;> ring
  · -- an end node: one piece and two cubic ends of its sense
    obtain ⟨s, hs, hsense⟩ : ∃ s, Sum.inr s ∈ S.ends x ∧
        (∀ d, Sum.inl d ∈ S.ends x → S.leaves (Sum.inl d) = !s) ∧
        Sum.inr (!s) ∉ S.ends x := by
      by_cases h0 : x.2.1 = 0
      · exact ⟨true, htrue.2 (by omega), fun d hd => (hl d hd).1 h0,
          fun hc => by simpa [h0] using hfalse.1 hc⟩
      · exact ⟨false, hfalse.2 (by omega), fun d hd => (hl d hd).2 (by omega),
          fun hc => hmid ⟨by omega, htrue.1 hc⟩⟩
    obtain ⟨a, b, hab, hd⟩ : ∃ a b, a ≠ b ∧ S.ends x = {Sum.inr s, Sum.inl a, Sum.inl b} := by
      have hc : ((S.ends x).erase (Sum.inr s)).card = 2 := by
        rw [Finset.card_erase_of_mem hs, S.card_ends]
      obtain ⟨e, e', hne, he⟩ := Finset.card_eq_two.1 hc
      have hm : ∀ e ∈ (S.ends x).erase (Sum.inr s), ∃ d, e = Sum.inl d := fun e he => by
        rcases e with d | t
        · exact ⟨d, rfl⟩
        · obtain ⟨hts, ht⟩ := Finset.mem_erase.1 he
          obtain rfl : t = !s := by cases t <;> cases s <;> simp at hts ⊢
          exact absurd ht hsense.2
      obtain ⟨a, rfl⟩ := hm e (by simp [he])
      obtain ⟨b, rfl⟩ := hm e' (by simp [he])
      exact ⟨a, b, fun h => hne (congrArg Sum.inl h),
        by rw [← Finset.insert_erase hs, he]⟩
    have ha := hsense.1 a (by simp [hd])
    have hb := hsense.1 b (by simp [hd])
    have hax : a.1 ≠ b.1 := fun h => by
      refine hab (Prod.ext h ?_)
      have := ha.trans hb.symm
      simp only [leaves, decide_eq_decide, endVec_inl_dot] at this
      have hf := S.f_ne_zero a.1
      rw [← h] at this
      cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp [ha2, hb2] at this ⊢ <;>
        rcases lt_or_gt_of_ne hf with hh | hh <;>
        first | linarith [this.1 hh] | linarith [this.2 hh]
    refine ⟨Sum.inr s, Sum.inl a, Sum.inl b, hd, ha.trans hb.symm, ?_, ?_,
      S.turn_inl_inl hax, Or.inl (S.turn_inl_inr b s)⟩
    · rw [leaves_inr, ha]; simp
    · simpa [turn, det3_swap _ (S.endVec (Sum.inl a))] using S.turn_inl_inr a s

/-- At every node one end points against the two others along `f`, and these two follow it
counterclockwise in exactly one order: admissibility at a node is one equation. -/
theorem existsUnique_odd_end (x : Node) :
    ∃! t : End × End × End, t.1 ∈ S.ends x ∧ t.2.1 ∈ S.ends x ∧ t.2.2 ∈ S.ends x ∧
      S.IsCounterclockwise (S.endVec t.1) (S.endVec t.2.1) (S.endVec t.2.2) ∧
      S.leaves t.2.1 = S.leaves t.2.2 ∧ S.leaves t.1 ≠ S.leaves t.2.1 := by
  obtain ⟨r, a, b, hends, hab, hra, h₁, h₂, h₃⟩ := S.exists_odd_end x
  set A := det3 (S.endVec r) (S.endVec a) (-S.n)
  set B := det3 (S.endVec a) (S.endVec b) (-S.n)
  set C := det3 (S.endVec b) (S.endVec r) (-S.n)
  have hrev : S.IsCounterclockwise (S.endVec r) (S.endVec b) (S.endVec a) ↔
      (0 < -C ∧ 0 < -B) ∨ (0 < -B ∧ 0 < -A) ∨ (0 < -A ∧ 0 < -C) := by
    simp only [IsCounterclockwise, A, B, C, ← det3_swap]
  have hfwd : S.IsCounterclockwise (S.endVec r) (S.endVec a) (S.endVec b) ↔
      (0 < A ∧ 0 < B) ∨ (0 < B ∧ 0 < C) ∨ (0 < C ∧ 0 < A) := Iff.rfl
  have hexcl : S.IsCounterclockwise (S.endVec r) (S.endVec a) (S.endVec b) →
      ¬S.IsCounterclockwise (S.endVec r) (S.endVec b) (S.endVec a) := by
    rw [hfwd, hrev]
    rintro (h | h | h) (k | k | k) <;> linarith [h.1, h.2, k.1, k.2]
  have hirr : ∀ e e', ¬S.IsCounterclockwise (S.endVec e) (S.endVec e') (S.endVec e') := by
    intro e e' hc
    simp only [IsCounterclockwise, det3_swap (S.endVec e) (S.endVec e')] at hc
    have h0 : det3 (S.endVec e') (S.endVec e') (-S.n) = 0 := by unfold det3; ring
    rcases hc with h | h | h <;> linarith [h.1, h.2]
  have htot : S.IsCounterclockwise (S.endVec r) (S.endVec a) (S.endVec b) ∨
      S.IsCounterclockwise (S.endVec r) (S.endVec b) (S.endVec a) := by
    rw [hfwd, hrev]
    rcases lt_or_gt_of_ne h₁ with hA | hA <;> rcases lt_or_gt_of_ne h₂ with hB | hB
    · exact Or.inr (Or.inr (Or.inl ⟨neg_pos.2 hB, neg_pos.2 hA⟩))
    · rcases h₃ with hC | hC
      · rcases lt_or_gt_of_ne hC with hC | hC
        · exact Or.inr (Or.inr (Or.inr ⟨neg_pos.2 hA, neg_pos.2 hC⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨hB, hC⟩))
      · linarith
    · rcases h₃ with hC | hC
      · rcases lt_or_gt_of_ne hC with hC | hC
        · exact Or.inr (Or.inl ⟨neg_pos.2 hC, neg_pos.2 hB⟩)
        · exact Or.inl (Or.inr (Or.inr ⟨hC, hA⟩))
      · linarith
    · exact Or.inl (Or.inl ⟨hA, hB⟩)
  have key : ∀ t : End × End × End, t.1 ∈ S.ends x → t.2.1 ∈ S.ends x → t.2.2 ∈ S.ends x →
      S.IsCounterclockwise (S.endVec t.1) (S.endVec t.2.1) (S.endVec t.2.2) →
      S.leaves t.2.1 = S.leaves t.2.2 → S.leaves t.1 ≠ S.leaves t.2.1 →
      t = (r, a, b) ∨ t = (r, b, a) := by
    rintro ⟨e, e', e''⟩ he he' he'' hc hl hne
    simp only [hends, Finset.mem_insert, Finset.mem_singleton] at he he' he''
    have hne' : e' ≠ e'' := fun h => hirr e e' (h ▸ hc)
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      rcases he'' with rfl | rfl | rfl <;> simp_all
  rcases htot with h | h
  · refine ⟨(r, a, b), ⟨by simp [hends], by simp [hends], by simp [hends], h, hab, hra⟩, ?_⟩
    rintro t ⟨h1, h2, h3, h4, h5, h6⟩
    rcases key t h1 h2 h3 h4 h5 h6 with rfl | rfl
    · rfl
    · exact absurd h4 (hexcl h)
  · refine ⟨(r, b, a), ⟨by simp [hends], by simp [hends], by simp [hends], h, hab.symm,
      fun e => hra (e.trans hab.symm)⟩, ?_⟩
    rintro t ⟨h1, h2, h3, h4, h5, h6⟩
    rcases key t h1 h2 h3 h4 h5 h6 with rfl | rfl
    · exact absurd h (hexcl h4)
    · rfl

end Odd

end HigherFusion.WalkerWang.HalfSpaceLattice
