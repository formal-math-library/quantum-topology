/-
Domains that contain a bigon of a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SlidTurns

/-!
# Domains that contain a bigon of a slide

A slide makes two bigons of a square, and the bigon in the tip of the finger stays.  The domains of
index one that contain one of them are rows of squares on both sides of it.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.isTip_left`, `isTip_right`, `isTip_tip`: the three
  bigons.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}

/-- Two sequences of faces with the same first marked face. -/
theorem forall_not_iff {p q : ℕ → Prop} (h : ∀ i, (∀ j < i, ¬ q j) → (p i ↔ q i)) :
    (∀ i, (∀ j ≤ i, ¬ p j) ↔ ∀ j ≤ i, ¬ q j) ∧ ((∃ i, q i) → ∃ i, p i) := by
  classical
  refine ⟨fun i => ⟨fun hp j hj => ?_, fun hq j hj => ?_⟩, fun hq => ?_⟩
  · induction j using Nat.strong_induction_on with
    | _ j ih => exact fun hqj => hp j hj ((h j fun l hl => ih l hl (by omega)).2 hqj)
  · exact fun hpj => hq j hj ((h j fun l hl => hq l (by omega)).1 hpj)
  · exact ⟨Nat.find hq, (h _ fun j hj => Nat.find_min hq hj).2 (Nat.find_spec hq)⟩

namespace IsTipSite

variable (hs : IsTipSite C t e)
include hs

/-- Both ends of the edge that is slid lie on sides that meet marked faces. -/
theorem marked_src (ha : a = t ∨ a = M.sB t) : ∃ i : ℕ, M.marked ((turn M ^ i) a) := by
  obtain ⟨h1, h2⟩ := exists_marked_pow hs.marked_side_src
  rcases ha with rfl | rfl
  · rwa [M.sB_sB] at h2
  · exact h1

/-- The curve that is slid does not lie on the circle. -/
theorem notMem_side_src {x : M.Dart} (hx : C.beta x = C.beta t) : x ∉ M.side e := fun h =>
  hs.beta_ne (hx.symm.trans (beta_of_mem_side C h))

/-- **The row beyond the square** on the curve that is slid, up to the first marked face. -/
theorem turn_pow_oldDart (ha : a = t ∨ a = M.sB t) {i : ℕ}
    (hi : ∀ j < i, ¬ M.marked ((turn M ^ j) a)) :
    (turn (slid hs.canSlide) ^ i) (oldDart hs.canSlide a) =
        oldDart hs.canSlide ((turn M ^ i) a) ∧
      ((slid hs.canSlide).marked ((turn (slid hs.canSlide) ^ i) (oldDart hs.canSlide a)) ↔
        M.marked ((turn M ^ i) a)) := by
  have hm : ∃ i : ℤ, M.marked ((turn M ^ i) a) := by
    obtain ⟨i, hi⟩ := hs.marked_src ha
    exact ⟨i, by rwa [zpow_natCast]⟩
  have h1 := turn_pow_src hs.canSlide ha (i := i) fun j hj =>
    turn_pow_succ_ne hm fun l hl => hi l (by omega)
  refine ⟨h1, ?_⟩
  rw [h1, marked_oldDart]
  refine hs.notMem_side_src ?_
  rw [beta_turn_pow]
  rcases ha with rfl | rfl <;> simp [C.beta_sB]

/-- Both ends of the gap lie on sides that meet marked faces. -/
theorem marked_slideEnd (b : Bool) : ∃ i : ℕ, M.marked ((turn M ^ i) (slideEnd e b : M.Dart)) := by
  obtain ⟨h1, h2⟩ := exists_marked_pow hs.marked_side
  cases b
  exacts [h1, h2]

/-- **The row beyond the square** on the parallel, up to the first marked face. -/
theorem turn_pow_newDart (b : Bool) {i : ℕ}
    (hi : ∀ j < i, ¬ M.marked ((turn M ^ j) (slideEnd e b : M.Dart))) :
    (turn (slid hs.canSlide) ^ i) (newDart hs.canSlide (slideEnd e b) false) =
        newDart hs.canSlide ⟨(turn M ^ i) (slideEnd e b), turn_pow_mem_side _ i⟩ false ∧
      ((slid hs.canSlide).marked
          ((turn (slid hs.canSlide) ^ i) (newDart hs.canSlide (slideEnd e b) false)) ↔
        M.marked ((turn M ^ i) (slideEnd e b : M.Dart))) := by
  have hm : ∃ i : ℤ, M.marked ((turn M ^ i) (slideEnd e b : M.Dart)) := by
    obtain ⟨i, hi⟩ := hs.marked_slideEnd b
    exact ⟨i, by rwa [zpow_natCast]⟩
  have h1 := turn_pow_new hs.canSlide b false (i := i) fun j hj =>
    turn_pow_succ_ne hm fun l hl => hi l (by omega)
  refine ⟨h1, ?_⟩
  rw [h1, marked_newDart_false]

/-- The crossings along the row beyond the square belong to the diagram. -/
theorem free_oldDart (ha : a = t ∨ a = M.sB t) (i : ℕ)
    (hi : ∀ j ≤ i, ¬ (slid hs.canSlide).marked
      ((turn (slid hs.canSlide) ^ j) (oldDart hs.canSlide a))) :
    (turn (slid hs.canSlide) ^ i) (oldDart hs.canSlide a) ∈ (slidCurves hs.canSlide C).free := by
  have h1 := ((forall_not_iff fun i hi => (hs.turn_pow_oldDart ha hi).2).1 i).1 hi
  rw [(hs.turn_pow_oldDart ha fun j hj => h1 j hj.le).1]
  exact hs.free_src a (by rwa [M.sB_sB, or_comm]) i h1

/-- The crossings on the parallel belong to the diagram. -/
theorem free_newDart (b : Bool) (i : ℕ)
    (hi : ∀ j ≤ i, ¬ (slid hs.canSlide).marked
      ((turn (slid hs.canSlide) ^ j) (newDart hs.canSlide (slideEnd e b) false))) :
    (turn (slid hs.canSlide) ^ i) (newDart hs.canSlide (slideEnd e b) false) ∈
      (slidCurves hs.canSlide C).free := by
  have h1 := ((forall_not_iff fun i hi => (hs.turn_pow_newDart b hi).2).1 i).1 hi
  rw [(hs.turn_pow_newDart b fun j hj => h1 j hj.le).1]
  exact hs.free _ (beta_of_mem_side C (turn_pow_mem_side _ i))

/-- The two bigons of the square. -/
theorem sB_src (b : Bool) : (slid hs.canSlide).sB (oldDart hs.canSlide (betaEnd t (b, false))) =
      newDart hs.canSlide (slideEnd e b) false ∧
    (slid hs.canSlide).sA (oldDart hs.canSlide (betaEnd t (b, false))) =
      newDart hs.canSlide (slideEnd e b) false := by
  refine ⟨sB_betaEnd _ b false, ?_⟩
  have h1 : betaEnd t (b, false) ∉ M.side e := hs.canSlide.notMem_side _
  rw [← placeDart_of_notMem hs.canSlide h1, sA_placeDart, ← placeDart_of_mem]
  congr 1
  cases b
  exacts [hs.eq_sA.symm, hs.sA_eq]

variable (hsign : dartSign e = -1)
include hsign

/-- The bigon on the side of the square where the curve that is slid begins. -/
theorem isTip_left : IsTip (slidCurves hs.canSlide C) (oldDart hs.canSlide (M.sB t)) where
  sA_eq := (hs.sB_src false).2.trans (hs.sB_src false).1.symm
  sign := hs.dartSign_sB_src hsign
  beyond := (marked_betaEnd hs.canSlide hs.marked_beyond false).2
  marked := by
    obtain ⟨i, hi⟩ := (forall_not_iff fun i hi => (hs.turn_pow_oldDart (.inr rfl) hi).2).2
      (hs.marked_src (.inr rfl))
    exact ⟨i, by rwa [zpow_natCast]⟩
  free := by
    rintro _ (rfl | rfl) i hi
    · exact hs.free_oldDart (.inr rfl) i hi
    · have h1 := (hs.sB_src false).1
      rw [show betaEnd t (false, false) = M.sB t from rfl] at h1
      rw [h1] at hi ⊢
      exact hs.free_newDart false i hi

/-- The bigon on the other side of the square. -/
theorem isTip_right :
    IsTip (slidCurves hs.canSlide C) (newDart hs.canSlide (slideEnd e true) false) where
  sA_eq := by
    rw [← (hs.sB_src true).2, (slid hs.canSlide).sA_sA, (hs.sB_src true).2, ← (hs.sB_src true).1,
      (slid hs.canSlide).sB_sB]
  sign := by
    rw [dartSign_newDart_false]
    simp [slideEnd, dartSign_sB, hsign]
  beyond := by
    rw [fB_newDart, ← (slid hs.canSlide).marked_sB, Bool.not_false, sB_slideEnd]
    exact (marked_betaEnd hs.canSlide hs.marked_beyond true).2
  marked := by
    obtain ⟨i, hi⟩ := (forall_not_iff fun i hi => (hs.turn_pow_newDart true hi).2).2
      (hs.marked_slideEnd true)
    exact ⟨i, by rwa [zpow_natCast]⟩
  free := by
    rintro _ (rfl | rfl) i hi
    · exact hs.free_newDart true i hi
    · rw [sB_slideEnd] at hi ⊢
      exact hs.free_oldDart (.inl rfl) i hi

/-- The bigon in the tip of the finger. -/
theorem isTip_tip : IsTip (slidCurves hs.canSlide C) (oldDart hs.canSlide (M.fB e)) where
  sA_eq := by
    have h1 : M.fB e ∉ M.side e := fB_notMem_side (self_mem_side e)
    rw [← placeDart_of_notMem hs.canSlide h1, sA_placeDart, hs.tip, placeDart_of_notMem _ h1,
      placeDart_of_notMem _ (mt (sB_mem_side e).1 h1), sB_oldDart]
    rintro ⟨q, hq⟩
    have := beta_betaEnd (t := t) C q
    rw [hq, C.beta_fB] at this
    exact hs.beta_ne this.symm
  sign := by rw [dartSign_oldDart, dartSign_fB, hsign, neg_neg]
  beyond := by
    rw [fB_oldDart, M.fB_fB]
    exact .inr ⟨.inl rfl, hs.marked_beyond⟩
  marked := by
    obtain ⟨i, hi⟩ := (exists_marked_pow hs.marked_side_tip).1
    refine ⟨i, ?_⟩
    rw [zpow_natCast, turn_pow_circle _ C hs.beta_ne (C.beta_fB e), marked_oldDart]
    · exact hi
    · have := fB_turn_zpow i e
      rw [zpow_natCast] at this
      rw [← this]
      exact fB_notMem_side (turn_pow_mem_side ⟨e, self_mem_side e⟩ i)
  free := by
    have key : ∀ (x : M.Dart), C.beta x = C.beta e → ∀ i : ℕ,
        (turn (slid hs.canSlide) ^ i) (oldDart hs.canSlide x) ∈ (slidCurves hs.canSlide C).free :=
      fun x hx i => by
        rw [turn_pow_circle _ C hs.beta_ne hx]
        exact hs.free _ (by rw [baseDart_oldDart, beta_turn_pow, hx])
    rintro _ (rfl | rfl) i -
    · exact key _ (C.beta_fB e) i
    · rw [sB_oldDart]
      · exact key _ (by rw [C.beta_sB, C.beta_fB]) i
      · rintro ⟨q, hq⟩
        have := beta_betaEnd (t := t) C q
        rw [hq, C.beta_fB] at this
        exact hs.beta_ne this.symm

end IsTipSite

end FurtherProofs.BorderedSlides
