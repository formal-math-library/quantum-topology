/-
Generators joined by a domain with a bigon of a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SlidTips

/-!
# Generators joined by a domain with a bigon of a slide

For the two bigons of a slide and that in the tip of the finger, the points at which two generators
differ if a domain of index one with the bigon joins them.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.exists_left`, `exists_right`, `exists_tip`: the points.
* `FurtherProofs.BorderedSlides.IsTipSite.joins_left`, `joins_right`, `joins_tip`: the converse.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ} {i j k l n : ℕ}

/-- Two generators that differ at some crossings, given by other darts there. -/
theorem Differ.congr {X Y : Set M.Dart} {p q p' q' : List M.Dart} (h : Differ X Y p q)
    (hp : p.map crossing = p'.map crossing) (hq : q.map crossing = q'.map crossing) :
    Differ X Y p' q' := by
  have key : ∀ {p p' : List M.Dart}, p.map crossing = p'.map crossing → pts p = pts p' :=
    fun {p p'} hp => funext fun d => by
      have h1 : ∀ l : List M.Dart, pts l d = ((l.map crossing).map fun s => s.indicator 1 d).sum :=
        fun l => by rw [List.map_map]; rfl
      rw [h1, h1, hp]
  intro d
  rw [← key hp, ← key hq]
  exact h d

/-- The darts round the circle, backwards from the other end of the first edge. -/
theorem fA_turn_pow_sB (hl : l < circleLength e) :
    M.fA ((turn M ^ l) (M.sB e)) = circleDart e (circleLength e - 1 - l) := by
  have h1 : (turn M ^ circleLength e) e = e := by
    rw [← circleDart_mod, Nat.mod_self]
    rfl
  have h2 := fA_turn_zpow l (M.sB e)
  rw [zpow_natCast, sB_turn_zpow, M.sB_sB] at h2
  rw [h2]
  show _ = (turn M ^ (circleLength e - 1 - l)) e
  conv_lhs => rw [← h1]
  rw [← zpow_natCast, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
  congr 2
  omega

/-- Unmarked faces along a side that meets a marked face do not go round. -/
theorem lt_circleLength (hm : ∃ i : ℤ, M.marked ((turn M ^ i) e))
    (hk : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) e)) : k < circleLength e := by
  by_contra! h
  have h1 : (turn M ^ circleLength e) e = (turn M ^ 0) e := by
    rw [← circleDart_mod, Nat.mod_self]
    rfl
  have := eq_of_turn_pow_eq hm (fun i hi => hk i (hi.trans h)) (fun i hi => hk i (by omega)) h1
  exact (circleLength_pos e).ne' this

namespace IsTipSite

variable (hs : IsTipSite C t e)
include hs

/-- The row of squares on the two curves, in one direction. -/
theorem not_marked_circle (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t))) (i : ℕ) (hi : i ≤ k) :
    ¬ M.marked ((turn M ^ i) e) := by
  rw [hs.eq_sA, ← hs.nice.sA_turn_pow (n := k) (fun j _ => hU j) hi, M.marked_sA]
  exact hU i hi

/-- The row of squares on the two curves, in the other direction. -/
theorem not_marked_circle_sB (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) (i : ℕ) (hi : i ≤ l) :
    ¬ M.marked ((turn M ^ i) (M.sB e)) := by
  rw [← hs.sA_eq, ← hs.nice.sA_turn_pow (n := l) (fun j _ => hV j) hi, M.marked_sA]
  exact hV i hi

/-- The two ends of the row through the square leave a part of the circle. -/
theorem add_lt_circleLength (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t)))
    (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) : k + l + 1 < circleLength e := by
  obtain ⟨-, hb, h1⟩ := hs.isBand_row hU hV
  rw [h1] at hb
  by_contra! h
  refine hb.turn_pow_ne (i := 0) (circleLength_pos e) h ?_
  have h2 : (turn M ^ circleLength e) e = e := by
    rw [← circleDart_mod, Nat.mod_self]
    rfl
  rw [pow_zero, Equiv.Perm.one_apply, back_eq, ← Equiv.Perm.mul_apply, ← zpow_natCast,
    ← zpow_add, add_comm (circleLength e : ℤ), zpow_add, Equiv.Perm.mul_apply, zpow_natCast, h2]

/-- One end of the row through the square. -/
theorem lt_circleLength_of_not_marked (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) :
    l < circleLength e := by
  have := hs.add_lt_circleLength (k := 0) (l := l)
    (fun i hi => by rw [Nat.le_zero.1 hi]; exact hs.not_marked_sB) hV
  omega

variable {F G : Set (slid hs.canSlide).Dart}

/-- The darts on the row beyond the square. -/
theorem turn_pow_left (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t))) :
    (turn (slid hs.canSlide) ^ k) (oldDart hs.canSlide (M.sB t)) =
        oldDart hs.canSlide ((turn M ^ k) (M.sB t)) ∧
      (turn (slid hs.canSlide) ^ k) ((slid hs.canSlide).sB (oldDart hs.canSlide (M.sB t))) =
        newDart hs.canSlide (circleDart e k) false := by
  refine ⟨(hs.turn_pow_oldDart (.inr rfl) fun j hj => hU j hj.le).1, ?_⟩
  have h1 := (hs.sB_src false).1
  rw [show betaEnd t (false, false) = M.sB t from rfl] at h1
  rw [h1]
  exact (hs.turn_pow_newDart false fun j hj => hs.not_marked_circle hU j hj.le).1

/-- The darts on the row on the other side of the square. -/
theorem turn_pow_right (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) :
    (turn (slid hs.canSlide) ^ l) (newDart hs.canSlide (slideEnd e true) false) =
        newDart hs.canSlide ⟨(turn M ^ l) (slideEnd e true), turn_pow_mem_side _ l⟩ false ∧
      (turn (slid hs.canSlide) ^ l)
          ((slid hs.canSlide).sB (newDart hs.canSlide (slideEnd e true) false)) =
        oldDart hs.canSlide ((turn M ^ l) t) := by
  refine ⟨(hs.turn_pow_newDart true fun j hj => hs.not_marked_circle_sB hV j hj.le).1, ?_⟩
  rw [sB_slideEnd]
  exact (hs.turn_pow_oldDart (.inl rfl) fun j hj => hV j hj.le).1

/-- The darts on the squares beyond the tip. -/
theorem turn_pow_tip {b : M.Dart} (hb : b = M.fB e ∨ b = M.sB (M.fB e)) {n : ℕ} :
    (turn (slid hs.canSlide) ^ n) (oldDart hs.canSlide b) = oldDart hs.canSlide ((turn M ^ n) b) :=
  turn_pow_circle _ C hs.beta_ne (by rcases hb with rfl | rfl <;> simp [C.beta_fB, C.beta_sB]) n

omit hs in
/-- The crossings of new darts. -/
theorem crossing_newDart (h : (bare M).CanSlide t e) (hl : l < circleLength e) :
    crossing (newDart h ⟨(turn M ^ l) (slideEnd e true), turn_pow_mem_side _ l⟩ false) =
      crossing (newDart h (circleDart e (circleLength e - 1 - l)) true) := by
  have h1 : (⟨M.fA ((turn M ^ l) (slideEnd e true)), (fA_mem_side e).2 (turn_pow_mem_side _ l)⟩ :
      M.side e) = circleDart e (circleLength e - 1 - l) := Subtype.ext (fA_turn_pow_sB hl)
  rw [← crossing_fA, fA_newDart, ← crossing_fB (newDart h _ true), fB_newDart, h1]
  rfl

omit hs in
/-- The crossings on the other side of the circle. -/
theorem crossing_turn_pow_fB (n : ℕ) (b : M.Dart) :
    crossing ((turn M ^ n) (M.fB b)) = crossing ((turn M ^ n) b) := by
  have := fB_turn_zpow n b
  rw [zpow_natCast] at this
  rw [← this, crossing_fB]

/-- The beta edge of the tip. -/
theorem sB_tip : (slid hs.canSlide).sB (oldDart hs.canSlide (M.fB e)) =
    oldDart hs.canSlide (M.sB (M.fB e)) := by
  refine sB_oldDart _ ?_
  rintro ⟨q, hq⟩
  have := beta_betaEnd (t := t) C q
  rw [hq, C.beta_fB] at this
  exact hs.beta_ne this.symm

/-- The crossings on the squares beyond the tip. -/
theorem crossing_tip : crossing (oldDart hs.canSlide ((turn M ^ n) (M.fB e))) =
      crossing (oldDart hs.canSlide (circleDart e n)) ∧
    (n < circleLength e → crossing (oldDart hs.canSlide ((turn M ^ n) (M.sB (M.fB e)))) =
      crossing (oldDart hs.canSlide (circleDart e (circleLength e - 1 - n)))) := by
  have key : ∀ {x y : M.Dart}, crossing x = crossing y →
      crossing (oldDart hs.canSlide x) = crossing (oldDart hs.canSlide y) := fun {x y} h =>
    crossing_eq ((atCrossing_oldDart hs.canSlide).2
      (show x ∈ crossing y from h ▸ self_mem_crossing x))
  refine ⟨key (crossing_turn_pow_fB n e), fun hn => key ?_⟩
  rw [M.sB_fB, crossing_turn_pow_fB, ← crossing_fA, fA_turn_pow_sB hn]

/-- The faces of the tip and of the squares beyond it stay marked or not. -/
theorem marked_tip : (slid hs.canSlide).marked
    ((turn (slid hs.canSlide) ^ n) (oldDart hs.canSlide (M.fB e))) ↔
      M.marked ((turn M ^ n) (M.fB e)) := by
  have := fB_turn_zpow n e
  rw [zpow_natCast] at this
  rw [hs.turn_pow_tip (.inl rfl), marked_oldDart]
  rw [← this]
  exact fB_notMem_side (turn_pow_mem_side ⟨e, self_mem_side e⟩ n)

/-! ### Generators joined by a domain -/

/-- **The first bigon**: generators that differ at the ends of a row. -/
theorem joins_left (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t)))
    (h : Differ F G [oldDart hs.canSlide ((turn M ^ k) (M.sB t))]
      [newDart hs.canSlide (circleDart e k) true]) :
    Joins (oldDart hs.canSlide (M.sB t)) F G := by
  obtain ⟨h1, h2⟩ := hs.turn_pow_left hU
  refine ⟨k, ((forall_not_iff fun i hi => (hs.turn_pow_oldDart (.inr rfl) hi).2).1 k).2 hU, ?_⟩
  rw [h1, h2]
  refine h.congr rfl ?_
  rw [List.map_singleton, List.map_singleton, ← crossing_fB, fB_newDart]
  rfl

/-- **The second bigon**: generators that differ at the ends of a row. -/
theorem joins_right (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t))
    (h : Differ F G [newDart hs.canSlide (circleDart e (circleLength e - 1 - l)) true]
      [oldDart hs.canSlide ((turn M ^ l) t)]) :
    Joins (newDart hs.canSlide (slideEnd e true) false) F G := by
  have hl := hs.lt_circleLength_of_not_marked hV
  obtain ⟨h1, h2⟩ := hs.turn_pow_right hV
  refine ⟨l, ((forall_not_iff fun i hi => (hs.turn_pow_newDart true hi).2).1 l).2
    (hs.not_marked_circle_sB hV), ?_⟩
  rw [h1, h2]
  refine h.congr ?_ rfl
  rw [List.map_singleton, List.map_singleton, crossing_newDart _ hl]

/-- **The tip**: generators that differ at the ends of a row. -/
theorem joins_tip (hn : n < circleLength e) (hW : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) (M.fB e)))
    (h : Differ F G [oldDart hs.canSlide (circleDart e n)]
      [oldDart hs.canSlide (circleDart e (circleLength e - 1 - n))]) :
    Joins (oldDart hs.canSlide (M.fB e)) F G := by
  refine ⟨n, fun i hi => mt hs.marked_tip.1 (hW i hi), ?_⟩
  rw [hs.sB_tip, hs.turn_pow_tip (.inl rfl), hs.turn_pow_tip (.inr rfl)]
  refine h.congr ?_ ?_
  · rw [List.map_singleton, List.map_singleton, hs.crossing_tip.1]
  · rw [List.map_singleton, List.map_singleton, hs.crossing_tip.2 hn]

variable (hsign : dartSign e = -1)
include hsign

section

variable (hG : IsTuple (slidCurves hs.canSlide C) G)
include hG

/-- **The first bigon**: the points at which the generators differ. -/
theorem exists_left (h : Joins (oldDart hs.canSlide (M.sB t)) F G) :
    ∃ k < circleLength e, (∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t))) ∧
      Differ F G [oldDart hs.canSlide ((turn M ^ k) (M.sB t))]
        [newDart hs.canSlide (circleDart e k) true] ∧
      oldDart hs.canSlide ((turn M ^ k) (M.sB t)) ∈ F ∧
        newDart hs.canSlide (circleDart e k) true ∈ G := by
  obtain ⟨k, hk, hFG⟩ := h
  obtain ⟨h1, h2⟩ := (hs.isTip_left hsign).mem (isNiceMap_slidCurves hs) hk hFG
  have hU := ((forall_not_iff fun i hi => (hs.turn_pow_oldDart (.inr rfl) hi).2).1 k).1 hk
  obtain ⟨h3, h4⟩ := hs.turn_pow_left hU
  rw [h3] at h1 hFG
  rw [h4] at h2 hFG
  refine ⟨k, lt_circleLength hs.marked_side (hs.not_marked_circle hU), hU, hFG.congr rfl ?_, h1,
    hG.fB_mem _ h2⟩
  rw [List.map_singleton, List.map_singleton, ← crossing_fB, fB_newDart]
  rfl

end

section

variable (hF : IsTuple (slidCurves hs.canSlide C) F)
include hF

/-- **The second bigon**: the points at which the generators differ. -/
theorem exists_right (h : Joins (newDart hs.canSlide (slideEnd e true) false) F G) :
    ∃ l < circleLength e, (∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) ∧
      Differ F G [newDart hs.canSlide (circleDart e (circleLength e - 1 - l)) true]
        [oldDart hs.canSlide ((turn M ^ l) t)] ∧
      newDart hs.canSlide (circleDart e (circleLength e - 1 - l)) true ∈ F ∧
        oldDart hs.canSlide ((turn M ^ l) t) ∈ G := by
  obtain ⟨l, hl, hFG⟩ := h
  obtain ⟨h1, h2⟩ := (hs.isTip_right hsign).mem (isNiceMap_slidCurves hs) hl hFG
  have hV' := ((forall_not_iff fun i hi => (hs.turn_pow_newDart true hi).2).1 l).1 hl
  have hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t) := fun i hi => by
    rw [← M.sA_sA t, hs.sA_eq]
    exact (hs.nice.sA_turn_pow (n := l) (fun j _ => hV' j) hi) ▸ mt (M.marked_sA _).1 (hV' i hi)
  have hl' := hs.lt_circleLength_of_not_marked hV
  obtain ⟨h3, h4⟩ := hs.turn_pow_right hV
  rw [h3] at h1 hFG
  rw [h4] at h2 hFG
  refine ⟨l, hl', hV, hFG.congr ?_ rfl, hF.crossing_subset h1 ?_, h2⟩
  · rw [List.map_singleton, List.map_singleton, crossing_newDart _ hl']
  · rw [crossing_newDart _ hl']
    exact self_mem_crossing _

end

/-- **The tip**: the points at which the generators differ. -/
theorem exists_tip (hF : IsTuple (slidCurves hs.canSlide C) F)
    (hG : IsTuple (slidCurves hs.canSlide C) G) (h : Joins (oldDart hs.canSlide (M.fB e)) F G) :
    ∃ n < circleLength e, (∀ i ≤ n, ¬ M.marked ((turn M ^ i) (M.fB e))) ∧
      Differ F G [oldDart hs.canSlide (circleDart e n)]
        [oldDart hs.canSlide (circleDart e (circleLength e - 1 - n))] ∧
      oldDart hs.canSlide (circleDart e n) ∈ F ∧
        oldDart hs.canSlide (circleDart e (circleLength e - 1 - n)) ∈ G := by
  obtain ⟨n, hn, hFG⟩ := h
  obtain ⟨h1, h2⟩ := (hs.isTip_tip hsign).mem (isNiceMap_slidCurves hs) hn hFG
  have hW : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) (M.fB e)) := fun i hi => mt hs.marked_tip.2 (hn i hi)
  have hn' : n < circleLength e := by
    by_contra! h
    have h1 : (turn M ^ circleLength e) (M.fB e) = (turn M ^ 0) (M.fB e) := by
      have := fB_turn_zpow (circleLength e) e
      rw [zpow_natCast, ← circleDart_mod, Nat.mod_self] at this
      exact this.symm
    exact (circleLength_pos e).ne' (eq_of_turn_pow_eq hs.marked_side_tip
      (fun i hi => hW i (hi.trans h)) (fun i hi => hW i (by omega)) h1)
  rw [hs.turn_pow_tip (.inl rfl)] at h1 hFG
  rw [hs.sB_tip, hs.turn_pow_tip (.inr rfl)] at h2 hFG
  have e1 := hs.crossing_tip (n := n)
  refine ⟨n, hn', hW, hFG.congr ?_ ?_, hF.crossing_subset h1 ?_, hG.crossing_subset h2 ?_⟩
  · rw [List.map_singleton, List.map_singleton, e1.1]
  · rw [List.map_singleton, List.map_singleton, e1.2 hn']
  · rw [e1.1]
    exact self_mem_crossing _
  · rw [e1.2 hn']
    exact self_mem_crossing _

end IsTipSite

end FurtherProofs.BorderedSlides
