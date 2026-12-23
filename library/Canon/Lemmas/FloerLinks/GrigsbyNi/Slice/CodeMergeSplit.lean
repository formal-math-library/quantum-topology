/-
Every edge of the cube of a closed braid word is a merge or a split.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.WordCode
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.ThroughIff
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopAlgebra
import Canon.Lemmas.Perm.SwapCycles
import Mathlib.Algebra.Group.Nat.Even

/-!
# Merges and splits in the cube of a braid word

The circles of a smoothing of a closed braid word can be followed upwards at even positions and
downwards at odd ones, as cups, caps and their closing arcs join positions of the parities that
this needs.  They are the cycles of one permutation, and turning a letter composes it with a
transposition, so that two circles merge or one splits.  For a strand code of the word this gives
that every edge is a merge or a split, and turning back the last turned letter, for the order by
lowest position and then first in time, keeps the meetings on different circles.

## Main results

* `Grid.BraidGrid.mergeOrSplit_update`: turning one letter.
* `FloerLinks.GrigsbyNi.Braided.IsWordCode.isMergeOrSplit`: the edges of the code of a word.
* `FloerLinks.GrigsbyNi.Braided.IsWordCode.injective_circ_iff`: the meetings lie on different
  circles exactly in the through states.
* `FloerLinks.GrigsbyNi.Braided.IsWordCode.injective_circ_update_oriented`: turning back.
-/

open Function Relation KhovanovB.CubeCommutes

namespace KhovanovB.CubeCommutes

/-- The two circles at a refinement may be named by other points of them. -/
theorem Refines.congr_points {X A B : Type*} {φ : X → A} {ψ : X → B} {p q p' q' : X}
    (h : Refines φ ψ p q)
    (h' : φ p' = φ p ∧ φ q' = φ q ∨ φ p' = φ q ∧ φ q' = φ p) : Refines φ ψ p' q' := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨by rwa [e1, e2], (h3 _ _).2 (Or.inr ⟨Or.inl e1, Or.inr e2⟩),
      fun u v => by rw [h3, e1, e2]⟩
  · exact ⟨by rw [e1, e2]; exact h1.symm, (h3 _ _).2 (Or.inr ⟨Or.inr e1, Or.inl e2⟩),
      fun u v => by rw [h3, e1, e2, or_comm (a := φ u = φ p), or_comm (a := φ v = φ p)]⟩

/-- The maps to the cycles before and after a transposition are a merge or a split. -/
theorem mergeOrSplit_mul_swap {X A B : Type*} [Finite X] [DecidableEq X] {σ : Equiv.Perm X}
    {f : X → A} {g : X → B} {a b : X} (hab : a ≠ b)
    (hf : ∀ u v, f u = f v ↔ σ.SameCycle u v)
    (hg : ∀ u v, g u = g v ↔ (σ * Equiv.swap a b).SameCycle u v) : MergeOrSplit f g a b := by
  have key : ∀ (τ : Equiv.Perm X) (u v : X),
      τ.SameCycle u v ∨ (τ.SameCycle u a ∧ τ.SameCycle b v) ∨
          (τ.SameCycle u b ∧ τ.SameCycle a v) ↔
        τ.SameCycle u v ∨ ((τ.SameCycle u a ∨ τ.SameCycle u b) ∧
          (τ.SameCycle v a ∨ τ.SameCycle v b)) := by
    intro τ u v
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [Or.inl h, Or.inr ⟨Or.inl h1, Or.inr h2.symm⟩, Or.inr ⟨Or.inr h1, Or.inl h2.symm⟩]
    · rintro (h | ⟨h1 | h1, h2 | h2⟩)
      exacts [Or.inl h, Or.inl (h1.trans h2.symm), Or.inr (Or.inl ⟨h1, h2.symm⟩),
        Or.inr (Or.inr ⟨h1, h2.symm⟩), Or.inl (h1.trans h2.symm)]
  by_cases hs : σ.SameCycle a b
  · refine Or.inr ⟨fun h => Equiv.Perm.not_sameCycle_mul_swap_self_of_sameCycle hab hs
      ((hg a b).1 h), (hf a b).2 hs, fun u v => ?_⟩
    simp only [hf, hg, Equiv.Perm.sameCycle_iff_mul_swap_of_sameCycle hab hs u v]
    exact key _ u v
  · refine Or.inl ⟨fun h => hs ((hf a b).1 h),
      (hg a b).2 (Equiv.Perm.sameCycle_mul_swap_self_of_not_sameCycle hs), fun u v => ?_⟩
    simp only [hf, hg, Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle hs u v]
    exact key _ u v

end KhovanovB.CubeCommutes

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- A position takes part in a turned letter. -/
def TurnsAt (R : Fin w.length → Bool) (t : Fin w.length) (k : Fin m) : Prop :=
  (k = lo w t ∨ k = hi w t) ∧ R t = true

instance (R : Fin w.length → Bool) (t : Fin w.length) (k : Fin m) :
    Decidable (TurnsAt R t k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The neighbour of a point above it. -/
def upperNeighbour (R : Fin w.length → Bool) (x : Fin (w.length + 1) × Fin m) :
    Fin (w.length + 1) × Fin m :=
  Fin.lastCases (0, x.2)
    (fun t => if TurnsAt R t x.2 then (t.castSucc, Equiv.swap (lo w t) (hi w t) x.2)
      else (t.succ, x.2)) x.1

/-- The neighbour of a point below it. -/
def lowerNeighbour (R : Fin w.length → Bool) (x : Fin (w.length + 1) × Fin m) :
    Fin (w.length + 1) × Fin m :=
  Fin.cases (Fin.last w.length, x.2)
    (fun t => if TurnsAt R t x.2 then (t.succ, Equiv.swap (lo w t) (hi w t) x.2)
      else (t.castSucc, x.2)) x.1

/-- The next point along a circle, upwards at the even positions for `b = true`. -/
def circleStep (R : Fin w.length → Bool) (b : Bool) (x : Fin (w.length + 1) × Fin m) :
    Fin (w.length + 1) × Fin m :=
  if decide (Even (x.2 : ℕ)) = b then upperNeighbour R x else lowerNeighbour R x

/-- The two positions of a letter have different parities. -/
theorem decide_even_swap {t : Fin w.length} {k : Fin m} (h : k = lo w t ∨ k = hi w t) :
    decide (Even (Equiv.swap (lo w t) (hi w t) k : ℕ)) = !decide (Even (k : ℕ)) := by
  rcases h with rfl | rfl <;>
    simp [lo_val_add_one, Nat.even_add_one, -Nat.not_even_iff_odd]

/-- A step back undoes a step. -/
theorem circleStep_not_circleStep (R : Fin w.length → Bool) (b : Bool)
    (x : Fin (w.length + 1) × Fin m) : circleStep R (!b) (circleStep R b x) = x := by
  obtain ⟨s, k⟩ := x
  have hswap : ∀ t, TurnsAt R t k → TurnsAt R t (Equiv.swap (lo w t) (hi w t) k) :=
    fun t h => ⟨by rcases h.1 with rfl | rfl <;> simp, h.2⟩
  rcases Bool.eq_or_eq_not (decide (Even (k : ℕ))) b with hk | hk
  · refine Fin.lastCases ?_ (fun t => ?_) s
    · simp [circleStep, hk, upperNeighbour, lowerNeighbour]
    · by_cases h : TurnsAt R t k
      · simp [circleStep, hk, upperNeighbour, h, hswap t h, decide_even_swap h.1]
      · simp [circleStep, hk, upperNeighbour, lowerNeighbour, h]
  · refine Fin.cases ?_ (fun t => ?_) s
    · simp [circleStep, hk, upperNeighbour, lowerNeighbour]
    · by_cases h : TurnsAt R t k
      · simp [circleStep, hk, lowerNeighbour, h, hswap t h, decide_even_swap h.1]
      · simp [circleStep, hk, upperNeighbour, lowerNeighbour, h]

/-- The permutation along the circles of a smoothing of the closed word. -/
def circlePerm (R : Fin w.length → Bool) : Equiv.Perm (Fin (w.length + 1) × Fin m) where
  toFun := circleStep R true
  invFun := circleStep R false
  left_inv x := circleStep_not_circleStep R true x
  right_inv x := circleStep_not_circleStep R false x

/-- A step is a segment. -/
theorem eqvGen_circleStep (R : Fin w.length → Bool) (b : Bool)
    (x : Fin (w.length + 1) × Fin m) : EqvGen (StateJoin w 0 R) x (circleStep R b x) := by
  obtain ⟨s, k⟩ := x
  have hv : ∀ t : Fin w.length, ¬ TurnsAt R t k →
      StateJoin w 0 R (t.castSucc, k) (t.succ, k) := fun t h =>
    .vertical t k fun hk => Bool.eq_false_iff.2 fun hR => h ⟨by simpa using hk, hR⟩
  unfold circleStep
  split_ifs
  · refine Fin.lastCases ?_ (fun t => ?_) s
    · simp only [upperNeighbour, Fin.lastCases_last]
      exact .symm _ _ (.rel _ _ (.closing k (Nat.zero_le _)))
    · simp only [upperNeighbour, Fin.lastCases_castSucc]
      split_ifs with h
      · rcases h.1 with rfl | rfl
        · simpa using .rel _ _ (.lower t h.2)
        · simpa using .symm _ _ (.rel _ _ (.lower t h.2))
      · exact .rel _ _ (hv t h)
  · refine Fin.cases ?_ (fun t => ?_) s
    · simp only [lowerNeighbour, Fin.cases_zero]
      exact .rel _ _ (.closing k (Nat.zero_le _))
    · simp only [lowerNeighbour, Fin.cases_succ]
      split_ifs with h
      · rcases h.1 with rfl | rfl
        · simpa using .rel _ _ (.upper t h.2)
        · simpa using .symm _ _ (.rel _ _ (.upper t h.2))
      · exact .symm _ _ (.rel _ _ (hv t h))

/-- **The circles are the cycles.** -/
theorem sameCycle_circlePerm_iff (R : Fin w.length → Bool) {x y : Fin (w.length + 1) × Fin m} :
    (circlePerm R).SameCycle x y ↔ EqvGen (StateJoin w 0 R) x y := by
  constructor
  · exact Equiv.Perm.SameCycle.rel_of_forall_rel_apply (EqvGen.is_equivalence _)
      (eqvGen_circleStep R true)
  intro h
  induction h with
  | refl => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y hxy =>
    have key : circleStep R true x = y ∨ circleStep R true y = x := by
      cases hxy with
      | vertical t k hk =>
        have h : ¬ TurnsAt R t k := fun h => absurd h.2 (by simp [hk (by simpa using h.1)])
        by_cases he : Even (k : ℕ)
        · exact Or.inl (by simp [circleStep, he, upperNeighbour, h])
        · exact Or.inr (by simp [circleStep, he, lowerNeighbour, h])
      | lower t ht =>
        by_cases he : Even (lo w t : ℕ)
        · exact Or.inl (by simp [circleStep, he, upperNeighbour, TurnsAt, ht])
        · exact Or.inr (by
            simp [circleStep, he, upperNeighbour, TurnsAt, ht, lo_val_add_one, Nat.even_add_one])
      | upper t ht =>
        by_cases he : Even (lo w t : ℕ)
        · exact Or.inr (by
            simp [circleStep, he, lowerNeighbour, TurnsAt, ht, lo_val_add_one, Nat.even_add_one])
        · exact Or.inl (by simp [circleStep, he, lowerNeighbour, TurnsAt, ht])
      | closing k hk =>
        by_cases he : Even (k : ℕ)
        · exact Or.inr (by simp [circleStep, he, upperNeighbour])
        · exact Or.inl (by simp [circleStep, he, lowerNeighbour])
    rcases key with rfl | rfl
    · exact Equiv.Perm.sameCycle_apply_right (f := circlePerm R).2 (.refl _ _)
    · exact (Equiv.Perm.sameCycle_apply_right (f := circlePerm R).2 (.refl _ _)).symm

/-- **Turning a letter composes with a transposition.** -/
theorem circlePerm_update (R : Fin w.length → Bool) {t : Fin w.length} (hR : R t = false)
    {k k' : Fin m} (hk : k = lo w t ∨ k = hi w t)
    (hk' : k' = Equiv.swap (lo w t) (hi w t) k) (he : Even (k : ℕ)) :
    circlePerm (update R t true) = circlePerm R * Equiv.swap (t.castSucc, k) (t.succ, k') := by
  have hko : k' = lo w t ∨ k' = hi w t := by subst hk'; rcases hk with rfl | rfl <;> simp
  have he' : ¬ Even (k' : ℕ) := by
    have := decide_even_swap hk
    rw [← hk'] at this
    simpa [he] using this
  have hkk : Equiv.swap (lo w t) (hi w t) k' = k := by rw [hk', Equiv.swap_apply_self]
  have hon : ∀ j, (j = lo w t ∨ j = hi w t) → TurnsAt (update R t true) t j :=
    fun j h => ⟨h, by simp⟩
  have hoff : ∀ j, ¬ TurnsAt R t j := fun j h => absurd h.2 (by simp [hR])
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.mul_apply]
  show circleStep _ true x = circleStep R true _
  by_cases ha : x = (t.castSucc, k)
  · subst ha
    rw [Equiv.swap_apply_left]
    simp [circleStep, he, he', upperNeighbour, lowerNeighbour, hon k hk, hoff, ← hk']
  by_cases hb : x = (t.succ, k')
  · subst hb
    rw [Equiv.swap_apply_right]
    simp [circleStep, he, he', upperNeighbour, lowerNeighbour, hon k' hko, hoff, hkk]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  obtain ⟨s, j⟩ := x
  have hne : ∀ i, i ≠ t → (TurnsAt (update R t true) i j ↔ TurnsAt R i j) := fun i hi => by
    simp [TurnsAt, update_of_ne hi]
  have hparity : ∀ {p : Fin m}, (p = lo w t ∨ p = hi w t) → (j = lo w t ∨ j = hi w t) →
      (Even (j : ℕ) ↔ Even (p : ℕ)) → j = p := fun {p} hp hj h => by
    rcases hp with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | rfl | (simp [lo_val_add_one, Nat.even_iff] at h; omega)
  unfold circleStep
  by_cases hj : Even (j : ℕ)
  · simp only [hj, decide_true, if_true]
    induction s using Fin.lastCases with
    | last => simp [upperNeighbour]
    | cast i =>
      simp only [upperNeighbour, Fin.lastCases_castSucc]
      refine if_congr ?_ rfl rfl
      rcases eq_or_ne i t with rfl | hi
      · exact iff_of_false (fun h => ha (Prod.ext rfl (hparity hk h.1 (iff_of_true hj he))))
          (hoff j)
      · exact hne i hi
  · simp only [hj, decide_false, Bool.false_eq_true, if_false]
    induction s using Fin.cases with
    | zero => simp [lowerNeighbour]
    | succ i =>
      simp only [lowerNeighbour, Fin.cases_succ]
      refine if_congr ?_ rfl rfl
      rcases eq_or_ne i t with rfl | hi
      · exact iff_of_false (fun h => hb (Prod.ext rfl (hparity hko h.1 (iff_of_false hj he'))))
          (hoff j)
      · exact hne i hi

/-- The circle of a point. -/
def smoothingCircle (R : Fin w.length → Bool) (x : Fin (w.length + 1) × Fin m) :
    Quotient (EqvGen.setoid (StateJoin w 0 R)) := Quotient.mk _ x

/-- Two points have one circle when they are joined. -/
theorem smoothingCircle_eq_iff {R : Fin w.length → Bool} {x y : Fin (w.length + 1) × Fin m} :
    smoothingCircle R x = smoothingCircle R y ↔ EqvGen (StateJoin w 0 R) x y :=
  Quotient.eq (r := EqvGen.setoid (StateJoin w 0 R))

/-- **Turning a letter merges two circles or splits one**, at a point below the letter and the
point diagonally above it. -/
theorem mergeOrSplit_update {R : Fin w.length → Bool} {t : Fin w.length} (hR : R t = false)
    {k k' : Fin m} (hk : k = lo w t ∨ k = hi w t)
    (hk' : k' = Equiv.swap (lo w t) (hi w t) k) :
    MergeOrSplit (smoothingCircle R) (smoothingCircle (update R t true))
      (t.castSucc, k) (t.succ, k') := by
  have hko : k' = lo w t ∨ k' = hi w t := by subst hk'; rcases hk with rfl | rfl <;> simp
  have main : ∀ {j j' : Fin m}, (j = lo w t ∨ j = hi w t) →
      j' = Equiv.swap (lo w t) (hi w t) j → Even (j : ℕ) →
      MergeOrSplit (smoothingCircle R) (smoothingCircle (update R t true))
        (t.castSucc, j) (t.succ, j') := fun {j j'} hj hj' he => by
    refine mergeOrSplit_mul_swap (σ := circlePerm R)
      (fun e => Fin.castSucc_lt_succ.ne (congrArg Prod.fst e))
      (fun u v => smoothingCircle_eq_iff.trans (sameCycle_circlePerm_iff R).symm) fun u v => ?_
    rw [← circlePerm_update R hR hj hj' he, smoothingCircle_eq_iff, sameCycle_circlePerm_iff]
  by_cases he : Even (k : ℕ)
  · exact main hk hk' he
  -- with `k` odd the two points are on the circles of the other diagonal
  have he' : Even (k' : ℕ) := by
    have := decide_even_swap hk
    rw [← hk'] at this
    simpa [he] using this
  have hkk : k = Equiv.swap (lo w t) (hi w t) k' := by rw [hk', Equiv.swap_apply_self]
  have hup : ∀ j, smoothingCircle R (t.castSucc, j) = smoothingCircle R (t.succ, j) := fun j =>
    smoothingCircle_eq_iff.2 (.rel _ _ (.vertical t j fun _ => hR))
  set R' := update R t true
  have hR' : R' t = true := update_self _ _ _
  have hside : ∀ {j j' : Fin m}, (j = lo w t ∨ j = hi w t) →
      j' = Equiv.swap (lo w t) (hi w t) j →
      smoothingCircle R' (t.castSucc, j) = smoothingCircle R' (t.castSucc, j') ∧
        smoothingCircle R' (t.succ, j) = smoothingCircle R' (t.succ, j') := fun {j j'} hj hj' => by
    subst hj'
    simp only [smoothingCircle_eq_iff]
    rcases hj with rfl | rfl <;> simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · exact ⟨.rel _ _ (.lower t hR'), .rel _ _ (.upper t hR')⟩
    · exact ⟨.symm _ _ (.rel _ _ (.lower t hR')), .symm _ _ (.rel _ _ (.upper t hR'))⟩
  rcases main hko hkk he' with h | h
  · exact Or.inl (h.congr_points (Or.inr ⟨hup k, (hup k').symm⟩))
  · exact Or.inr (h.congr_points (Or.inl ⟨(hside hk hk').1, ((hside hk hk').2).symm⟩))

end Grid.BraidGrid

namespace FloerLinks.GrigsbyNi.Braided.IsWordCode

open Grid.BraidGrid Seam Seam.StrandCode

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {hn : n ≤ m}
  {S : StrandCode n w.length} (h : IsWordCode w hn S)
include h

/-- **Every edge of the cube of a word is a merge or a split.** -/
theorem isMergeOrSplit {s : Fin w.length → Bool} {c : Fin w.length} (hc : s c = false) :
    S.IsMergeOrSplit s c := by
  set R := turned w n S s with hR
  set R' := turned w n S (update s c true) with hR'
  have hupd : ∀ i, i ≠ c → R' i = R i := fun i hi => by simp [R, R', turned, update_of_ne hi]
  have hms : MergeOrSplit (smoothingCircle R) (smoothingCircle R')
      (c.castSucc, entry w c false) (c.succ, entry w c true) := by
    have hswap : entry w c true = Equiv.swap (lo w c) (hi w c) (entry w c false) := by
      cases hs : sgn w c <;> simp [entry, side, hs]
    cases ho : S.oriented c with
    | false =>
      have h1 : R c = false := by simp [R, turned, hc, ho]
      have h2 : R' = update R c true := funext fun i => by
        rcases eq_or_ne i c with rfl | hi
        · simp [R', turned, ho]
        · rw [update_of_ne hi, hupd i hi]
      exact h2 ▸ mergeOrSplit_update h1 (entry_eq c false) hswap
    | true =>
      have h1 : R' c = false := by simp [R', turned, ho]
      have h2 : R = update R' c true := funext fun i => by
        rcases eq_or_ne i c with rfl | hi
        · simp [R, turned, hc, ho]
        · rw [update_of_ne hi, hupd i hi]
      exact (h2 ▸ mergeOrSplit_update h1 (entry_eq c false) hswap).symm
  have hcirc : ∀ t (u v : Node n w.length), S.circ t u = S.circ t v ↔
      smoothingCircle (turned w n S t) (outPoint w hn u) =
        smoothingCircle (turned w n S t) (outPoint w hn v) := fun t u v => by
    rw [S.circ_eq_iff, smoothingCircle_eq_iff, h.rel_iff]
  have hp : ∀ t, smoothingCircle (turned w n S t)
      (outPoint w hn (S.inSeg (Sum.inr (c, false)))) =
        smoothingCircle (turned w n S t) (c.castSucc, entry w c false) := fun t =>
    smoothingCircle_eq_iff.2 (eqvGen_of_steps _ (h.steps_inSeg (Sum.inr (c, false))))
  have key : ∀ s₁ s₂, Refines (smoothingCircle (turned w n S s₁))
      (smoothingCircle (turned w n S s₂)) (c.castSucc, entry w c false) (c.succ, entry w c true) →
      Refines (S.circ s₁) (S.circ s₂) (S.inSeg (Sum.inr (c, false))) (Sum.inr (c, false)) :=
    fun s₁ s₂ ⟨g1, g2, g3⟩ => by
      refine ⟨?_, ?_, fun u v => ?_⟩
      · rw [ne_eq, hcirc, hp]; exact g1
      · rw [hcirc, hp]; exact g2
      · simp only [hcirc, hp]
        exact g3 _ _
  exact hms.imp (key _ _) (key _ _)

/-- **The meetings lie on different circles exactly in the through states.** -/
theorem injective_circ_iff (s : Fin w.length → Bool) :
    Injective (fun j : Fin n => S.circ s (Sum.inl j)) ↔ IsThrough w n (turned w n S s) := by
  rw [isThrough_iff_closure]
  constructor
  · intro hi k k' hk hk' hkk
    obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hk
    obtain ⟨j', rfl⟩ := exists_meetPosition_eq (hn := hn) hk'
    exact congrArg _ (hi (S.circ_eq_iff.2 ((h.rel_iff s (Sum.inl j) (Sum.inl j')).2 hkk)))
  · intro ht j j' hjj
    exact meetPosition_injective (ht _ _ (meetPosition_lt j) (meetPosition_lt j')
      ((h.rel_iff s (Sum.inl j) (Sum.inl j')).1 (S.circ_eq_iff.1 hjj)))

/-- **Turning back the turned letter of lowest position, first in time, keeps the meetings on
different circles.** -/
theorem injective_circ_update_oriented {s : Fin w.length → Bool}
    (hs : Injective fun j : Fin n => S.circ s (Sum.inl j)) {c : Fin w.length}
    (hc : s c = !S.oriented c)
    (hpos : ∀ j, s j ≠ S.oriented j → pos w c ≤ pos w j)
    (hfirst : ∀ j, s j ≠ S.oriented j → pos w j = pos w c → c ≤ j) :
    Injective fun j : Fin n => S.circ (update s c (S.oriented c)) (Sum.inl j) := by
  rw [h.injective_circ_iff] at hs ⊢
  have hR : turned w n S (update s c (S.oriented c)) = update (turned w n S s) c false :=
    funext fun i => by
      rcases eq_or_ne i c with rfl | hi
      · simp [turned]
      · simp [turned, update_of_ne hi]
  rw [hR]
  refine hs.update_lowest ?_ (fun j hj => hpos j ?_) fun j hj => hfirst j ?_
  · simp [turned, hc]
  all_goals simpa [turned] using hj

end FloerLinks.GrigsbyNi.Braided.IsWordCode
