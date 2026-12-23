import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# The edge maps near the lowest degree

The enhanced states with every circle labelled `x`, and those with exactly one circle labelled
`1`, are the ones that occur in the two lowest degrees over a state.  Along an edge that merges
two circles the sum of the entries from the states with one `1` to the state without `1` is two,
and along an edge that splits a circle the sum of the entries from the states with one `1` to a
given state with one `1` is one.

## Main definitions

* `KhovanovB.trueState`: the state with the 1-smoothing at the crossings of a set.
* `KhovanovB.allX`, `KhovanovB.oneAt`: the enhanced states of the two lowest degrees over a
  state.

## Main statements

* `KhovanovB.incidence_oneAt_allX`: the entry along a merging edge.
* `KhovanovB.sum_incidence_oneAt_allX`: the sum along a merging edge.
* `KhovanovB.sum_incidence_oneAt_oneAt`: the sum along a splitting edge.
-/

namespace KhovanovB

open Diagram CubeCommutes

variable {D : PD}

/-- The state with the 1-smoothing exactly at the crossings of `T`. -/
def trueState (D : PD) (T : Finset D.Crossing) : D.State := fun c => decide (c ∈ T)

/-- The enhanced state over `s` with every circle labelled `x`. -/
def allX (s : D.State) : EnhancedState D := ⟨s, fun _ => true⟩

/-- The enhanced state over `s` with the circle `u` labelled `1` and all others labelled `x`. -/
def oneAt (s : D.State) (u : D.Circle s) : EnhancedState D := ⟨s, fun C => !decide (C = u)⟩

/-- The crossings of the 1-smoothing of `trueState D T` are those of `T`. -/
theorem trueState_eq_true_iff (T : Finset D.Crossing) (c : D.Crossing) :
    trueState D T c = true ↔ c ∈ T :=
  decide_eq_true_iff

/-- A crossing outside `T` has the 0-smoothing in `trueState D T`. -/
theorem trueState_eq_false {T : Finset D.Crossing} {c : D.Crossing} (h : c ∉ T) :
    trueState D T c = false :=
  decide_eq_false h

/-- Changing a crossing to the 1-smoothing inserts it into the set. -/
theorem update_trueState (T : Finset D.Crossing) (c : D.Crossing) :
    Function.update (trueState D T) c true = trueState D (insert c T) := by
  funext k
  by_cases h : k = c
  · subst h; simp [trueState]
  · simp [trueState, h]

/-- The state `trueState` determines the set. -/
theorem trueState_injective : Function.Injective (trueState D) := fun T T' h =>
  Finset.ext fun c => by rw [← trueState_eq_true_iff, ← trueState_eq_true_iff, h]

/-- Every state is `trueState` of the set of its 1-smoothed crossings. -/
theorem trueState_filter (s : D.State) :
    trueState D (Finset.univ.filter fun c => s c = true) = s := by
  funext c
  cases h : s c <;> simp [trueState, h]

/-- The height of an enhanced state over `trueState D T`. -/
theorem height_of_state_eq {x : EnhancedState D} {T : Finset D.Crossing}
    (h : x.state = trueState D T) : x.height = T.card := by
  simp [EnhancedState.height, h, trueState_eq_true_iff]

/-- An enhanced state of height `k` lies over `trueState D T` for a set `T` of `k` crossings. -/
theorem exists_state_eq_trueState {x : EnhancedState D} {k : ℕ} (h : x.height = (k : ℤ)) :
    ∃ T : Finset D.Crossing, T.card = k ∧ x.state = trueState D T := by
  refine ⟨Finset.univ.filter fun c => x.state c = true, ?_, (trueState_filter _).symm⟩
  have h' : ((Finset.univ.filter fun c => x.state c = true).card : ℤ) = k := h
  exact_mod_cast h'

/-- The degree is twice the number of circles labelled `1`, less the number of circles, plus the
height. -/
theorem qDegree_eq_two_mul (x : EnhancedState D) :
    x.qDegree = 2 * (Finset.univ.filter fun C => x.label C = false).card
      - Fintype.card (D.Circle x.state) + x.height := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (D.Circle x.state))) (fun C => x.label C = false)
  simp only [Bool.not_eq_false, Finset.card_univ] at h
  simp only [EnhancedState.qDegree]
  omega

/-- The degree of the state with every circle labelled `x`. -/
theorem qDegree_allX (s : D.State) :
    (allX s).qDegree = -(Fintype.card (D.Circle s) : ℤ) + (allX s).height := by
  rw [qDegree_eq_two_mul]
  simp [allX]
  rfl

/-- The degree of a state with one circle labelled `1`. -/
theorem qDegree_oneAt (s : D.State) (u : D.Circle s) :
    (oneAt s u).qDegree = 2 - (Fintype.card (D.Circle s) : ℤ) + (oneAt s u).height := by
  have h1 : (Finset.univ.filter fun C : D.Circle s => (!decide (C = u)) = false).card = 1 := by
    simp [Finset.filter_eq']
  have h : (oneAt s u).qDegree = 2 * ((Finset.univ.filter fun C : D.Circle s =>
      (!decide (C = u)) = false).card : ℤ) - Fintype.card (D.Circle s) + (oneAt s u).height :=
    qDegree_eq_two_mul (oneAt s u)
  rw [h, h1, Nat.cast_one, mul_one]

/-- An enhanced state of the lowest degree over its state has every circle labelled `x`. -/
theorem eq_allX_of_qDegree (s : D.State) (l : D.Circle s → Bool)
    (h : (⟨s, l⟩ : EnhancedState D).qDegree =
      -(Fintype.card (D.Circle s) : ℤ) + (⟨s, l⟩ : EnhancedState D).height) :
    (⟨s, l⟩ : EnhancedState D) = allX s := by
  have h1 : (⟨s, l⟩ : EnhancedState D).qDegree =
      2 * ((Finset.univ.filter fun C : D.Circle s => l C = false).card : ℤ)
        - Fintype.card (D.Circle s) + (⟨s, l⟩ : EnhancedState D).height :=
    qDegree_eq_two_mul _
  have h0 : (Finset.univ.filter fun C : D.Circle s => l C = false).card = 0 := by omega
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_const,
    Bool.not_eq_false] at h0
  exact congrArg (EnhancedState.mk s) (funext h0)

/-- An enhanced state of the second lowest degree over its state has one circle labelled `1`. -/
theorem exists_eq_oneAt_of_qDegree (s : D.State) (l : D.Circle s → Bool)
    (h : (⟨s, l⟩ : EnhancedState D).qDegree =
      2 - (Fintype.card (D.Circle s) : ℤ) + (⟨s, l⟩ : EnhancedState D).height) :
    ∃ u, (⟨s, l⟩ : EnhancedState D) = oneAt s u := by
  have h1 : (⟨s, l⟩ : EnhancedState D).qDegree =
      2 * ((Finset.univ.filter fun C : D.Circle s => l C = false).card : ℤ)
        - Fintype.card (D.Circle s) + (⟨s, l⟩ : EnhancedState D).height :=
    qDegree_eq_two_mul _
  have h0 : (Finset.univ.filter fun C : D.Circle s => l C = false).card = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h0
  refine ⟨u, congrArg (EnhancedState.mk s) (funext fun C => ?_)⟩
  have hC := Finset.ext_iff.1 hu C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hC
  by_cases hCu : C = u
  · simpa [hCu] using hC.2 hCu
  · simpa [hCu] using mt hC.1 hCu

/-- The matrix of the differential between states that differ at the crossing `c` is the signed
edge map at `c`. -/
theorem incidence_eq_edge {x y : EnhancedState D} {c : D.Crossing}
    (hy : y.state = Function.update x.state c true) :
    incidence D x y =
      edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y := by
  unfold incidence cubeIncidence
  refine Finset.sum_eq_single c (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ c) h)
  rw [edgeIncidence, if_neg, mul_zero]
  rintro ⟨hk0, hk1, -⟩
  have := congrFun (hy.symm.trans hk1) k
  rw [Function.update_of_ne hk, Function.update_self, hk0] at this
  exact Bool.false_ne_true this

/-- A nonzero entry of the differential adds one crossing to the set of 1-smoothings. -/
theorem exists_insert_of_incidence_ne_zero {x y : EnhancedState D} {T T' : Finset D.Crossing}
    (hx : x.state = trueState D T) (hy : y.state = trueState D T') (h : incidence D x y ≠ 0) :
    ∃ c, c ∉ T ∧ T' = insert c T := by
  unfold incidence cubeIncidence at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold edgeIncidence at hc
  split at hc
  case isTrue hcond =>
    refine ⟨c, fun hcT => ?_, trueState_injective ?_⟩
    · have := hcond.1
      rw [hx, (trueState_eq_true_iff T c).2 hcT] at this
      exact Bool.false_ne_true this.symm
    · rw [← update_trueState, ← hx, ← hy]
      exact hcond.2.1
  case isFalse => exact absurd (mul_zero _) hc

/-- The product of a sign with itself is one modulo two. -/
theorem edgeSign_cast_zmod_two (s : D.State) (c : D.Crossing) :
    (edgeSign s c : ZMod 2) = 1 := by
  simp [edgeSign, show (-1 : ZMod 2) = 1 from by decide]

/-- From the state without 1-smoothings every edge has the sign `1`. -/
theorem edgeSign_trueState_empty (c : D.Crossing) : edgeSign (trueState D ∅) c = 1 := by
  simp [edgeSign, trueState]

/-- The signs of the two edges that change a second crossing are opposite. -/
theorem edgeSign_singleton_add {a b : D.Crossing} (h : a ≠ b) :
    edgeSign (trueState D {a}) b + edgeSign (trueState D {b}) a = 0 := by
  have key : ∀ a b : D.Crossing, edgeSign (trueState D {a}) b = if a < b then -1 else 1 := by
    intro a b
    by_cases hab : a < b
    · have : (Finset.univ.filter fun k => k < b ∧ trueState D {a} k = true) = {a} := by
        ext k; simp [trueState]; rintro rfl; exact hab
      rw [if_pos hab, edgeSign, this, Finset.card_singleton, pow_one]
    · have : (Finset.univ.filter fun k => k < b ∧ trueState D {a} k = true) = ∅ := by
        ext k; simp [trueState]; rintro hk rfl; exact hab hk
      rw [if_neg hab, edgeSign, this, Finset.card_empty, pow_zero]
  rw [key, key]
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', h'.asymm]
  · simp [h', h'.asymm]

variable (hD : IsMergeSplit D) {s : D.State} {c : D.Crossing} (hs : s c = false)

include hD hs in
/-- An edge between two different circles merges them. -/
theorem refines_of_ne (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) :
    Refines (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) :=
  (hD s c hs).merge hne

include hD hs in
/-- An edge at one circle splits it. -/
theorem refines_of_eq (he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) :
    Refines (D.circleOf (Function.update s c true)) (D.circleOf s) (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) :=
  (hD s c hs).split he

include hD hs in
/-- A merge lowers the number of circles by one. -/
theorem card_circle_update_of_ne (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) :
    Fintype.card (D.Circle (Function.update s c true)) + 1 = Fintype.card (D.Circle s) := by
  have key := CubeDegree.Refines.sum_label (refines_of_ne hD hs hne) (D.circleOf_surjective s)
    (D.circleOf_surjective _) (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
  omega

include hD hs in
/-- A split raises the number of circles by one. -/
theorem card_circle_update_of_eq (he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) :
    Fintype.card (D.Circle (Function.update s c true)) = Fintype.card (D.Circle s) + 1 := by
  have key := CubeDegree.Refines.sum_label (refines_of_eq hD hs he) (D.circleOf_surjective _)
    (D.circleOf_surjective s) (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
  omega

include hD hs in
/-- The entry along a merge from a state with one `1` to the state without: it is the sign when
the `1` is on one of the merged circles, and zero otherwise. -/
theorem incidence_oneAt_allX (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2))
    (u : D.Circle s) :
    incidence D (oneAt s u) (allX (Function.update s c true)) =
      if u = D.dartCircle s (c, 0) ∨ u = D.dartCircle s (c, 2) then edgeSign s c else 0 := by
  have heq : D.dartCircle (Function.update s c true) (c, 0) =
      D.dartCircle (Function.update s c true) (c, 2) := (refines_of_ne hD hs hne).2.1
  rw [incidence_eq_edge (x := oneAt s u) (y := allX (Function.update s c true)) rfl]
  have hcond : (∀ d : D.Dart, D.dartCircle s d ≠ D.dartCircle s (c, 0) →
        D.dartCircle s d ≠ D.dartCircle s (c, 2) → D.dartCircle s d ≠ u) ∧
      (∀ l : Fin D.loops, D.loopCircle s l ≠ u) ↔
      u = D.dartCircle s (c, 0) ∨ u = D.dartCircle s (c, 2) := by
    constructor
    · rintro ⟨h1, h2⟩
      rcases D.exists_eq_dartCircle_or_eq_loopCircle s u with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · by_contra hh
        rw [not_or] at hh
        exact h1 d hh.1 hh.2 rfl
      · exact absurd rfl (h2 l)
    · rintro (rfl | rfl)
      · exact ⟨fun d h _ => h, fun l => (D.dartCircle_ne_loopCircle s _ l).symm⟩
      · exact ⟨fun d _ h => h, fun l => (D.dartCircle_ne_loopCircle s _ l).symm⟩
  by_cases hu : u = D.dartCircle s (c, 0) ∨ u = D.dartCircle s (c, 2)
  · obtain ⟨h1, h2⟩ := hcond.2 hu
    rw [if_pos hu, edgeIncidence, if_pos, if_pos ⟨hne, heq⟩]
    · rcases hu with rfl | rfl
      · simp [oneAt, allX, mulCoeff, hne.symm]
      · simp [oneAt, allX, mulCoeff, hne]
    · exact ⟨hs, rfl, fun d a b => by simp [oneAt, allX, h1 d a b],
        fun l => by simp [oneAt, allX, h2 l]⟩
  · rw [if_neg hu, edgeIncidence, if_neg, mul_zero]
    rintro ⟨-, -, h1, h2⟩
    exact hu (hcond.1 ⟨fun d a b => by simpa [oneAt, allX] using h1 d a b,
      fun l => by simpa [oneAt, allX] using h2 l⟩)

include hD hs in
/-- Along a merge the entries from all states with one `1` to the state without sum to twice the
sign. -/
theorem sum_incidence_oneAt_allX (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) :
    ∑ u, incidence D (oneAt s u) (allX (Function.update s c true)) = 2 * edgeSign s c := by
  simp only [incidence_oneAt_allX hD hs hne]
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun u => u = D.dartCircle s (c, 0) ∨ u = D.dartCircle s (c, 2)) =
      {D.dartCircle s (c, 0), D.dartCircle s (c, 2)} := by
    ext u; simp
  rw [this, Finset.sum_pair hne, two_mul]

include hD hs in
/-- Along a split, the entries from all states with one `1` to a given state with one `1` sum to
the sign. -/
theorem sum_incidence_oneAt_oneAt (he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2))
    (w : D.Circle (Function.update s c true)) :
    ∑ u, incidence D (oneAt s u) (oneAt (Function.update s c true) w) = edgeSign s c := by
  revert w
  generalize ht : Function.update s c true = t
  intro w
  obtain ⟨hne, -, hiff⟩ := refines_of_eq hD hs he
  rw [ht] at hne hiff
  have hne' : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2) := hne
  have hiff' : ∀ a b : D.Dart, D.dartCircle s a = D.dartCircle s b ↔
      D.dartCircle t a = D.dartCircle t b ∨
        ((D.dartCircle t a = D.dartCircle t (c, 0) ∨ D.dartCircle t a = D.dartCircle t (c, 2)) ∧
          (D.dartCircle t b = D.dartCircle t (c, 0) ∨ D.dartCircle t b = D.dartCircle t (c, 2))) :=
    fun a b => hiff (D.edgeOf a) (D.edgeOf b)
  have hz : ∀ (u₀ u : D.Circle s),
      ((∀ d : D.Dart, D.dartCircle s d ≠ D.dartCircle s (c, 0) →
          D.dartCircle s d ≠ D.dartCircle s (c, 2) →
          (D.dartCircle t d = w ↔ D.dartCircle s d = u)) ∧
        (∀ l : Fin D.loops, D.loopCircle t l = w ↔ D.loopCircle s l = u) → u = u₀) →
      u ≠ u₀ → incidence D (oneAt s u) (oneAt t w) = 0 := by
    intro u₀ u h hu
    rw [incidence_eq_edge (x := oneAt s u) (y := oneAt t w) ht.symm, edgeIncidence, if_neg,
      mul_zero]
    rintro ⟨-, -, h1, h2⟩
    exact hu (h ⟨fun d a b => by simpa [oneAt] using h1 d a b,
      fun l => by simpa [oneAt] using h2 l⟩)
  rcases D.exists_eq_dartCircle_or_eq_loopCircle t w with ⟨d₀, rfl⟩ | ⟨l₀, rfl⟩
  · rw [Fintype.sum_eq_single (D.dartCircle s d₀)]
    · rw [incidence_eq_edge (x := oneAt s (D.dartCircle s d₀))
        (y := oneAt t (D.dartCircle t d₀)) ht.symm, edgeIncidence, if_pos,
        if_neg (fun h => h.1 he), if_pos ⟨he, hne'⟩]
      · suffices comulCoeff (!decide (D.dartCircle s (c, 0) = D.dartCircle s d₀))
            (!decide (D.dartCircle t (c, 0) = D.dartCircle t d₀))
            (!decide (D.dartCircle t (c, 2) = D.dartCircle t d₀)) = 1 by
          simp only [oneAt]
          rw [this, mul_one]
        by_cases h0 : D.dartCircle t (c, 0) = D.dartCircle t d₀
        · have h2 : D.dartCircle t (c, 2) ≠ D.dartCircle t d₀ := fun h => hne' (h0.trans h.symm)
          simp [h0, h2, (hiff' _ _).2 (Or.inl h0), comulCoeff]
        · by_cases h2 : D.dartCircle t (c, 2) = D.dartCircle t d₀
          · have h : D.dartCircle s (c, 0) = D.dartCircle s d₀ :=
              he.trans ((hiff' _ _).2 (Or.inl h2))
            simp [h0, h2, h, comulCoeff]
          · have h : D.dartCircle s (c, 0) ≠ D.dartCircle s d₀ := by
              intro h
              rcases (hiff' _ _).1 h with h' | ⟨-, h' | h'⟩
              · exact h0 h'
              · exact h0 h'.symm
              · exact h2 h'.symm
            simp [h0, h2, h, comulCoeff]
      · refine ⟨hs, ht.symm, fun d a b => ?_,
          fun l => by simp [oneAt, (D.dartCircle_ne_loopCircle _ _ l).symm]⟩
        simp only [oneAt, Bool.not_inj_iff, decide_eq_decide]
        refine ⟨fun h => (hiff' _ _).2 (Or.inl h), fun h => ?_⟩
        rcases (hiff' _ _).1 h with h' | ⟨h' | h', -⟩
        · exact h'
        · exact absurd ((hiff' _ _).2 (Or.inl h')) a
        · exact absurd ((hiff' _ _).2 (Or.inl h')) b
    · intro u hu
      refine hz _ u ?_ hu
      rintro ⟨h1, h2⟩
      rcases D.exists_eq_dartCircle_or_eq_loopCircle s u with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · by_cases ha : D.dartCircle s d₀ = D.dartCircle s (c, 0)
        · by_contra hd
          have hd0 : D.dartCircle s d ≠ D.dartCircle s (c, 0) := fun e => hd (e.trans ha.symm)
          have h' := (h1 d hd0 (fun e => hd0 (e.trans he.symm))).2 rfl
          exact hd ((hiff' _ _).2 (Or.inl h'))
        · exact ((h1 d₀ ha (fun e => ha (e.trans he.symm))).1 rfl).symm
      · exact absurd ((h2 l).2 rfl) (D.dartCircle_ne_loopCircle t d₀ l).symm
  · rw [Fintype.sum_eq_single (D.loopCircle s l₀)]
    · rw [incidence_eq_edge (x := oneAt s (D.loopCircle s l₀))
        (y := oneAt t (D.loopCircle t l₀)) ht.symm, edgeIncidence, if_pos,
        if_neg (fun h => h.1 he), if_pos ⟨he, hne'⟩]
      · simp [oneAt, comulCoeff, D.dartCircle_ne_loopCircle]
      · exact ⟨hs, ht.symm, fun d _ _ => by simp [oneAt, D.dartCircle_ne_loopCircle],
          fun l => by simp [oneAt, (D.loopCircle_injective _).eq_iff]⟩
    · intro u hu
      exact hz _ u (fun h => ((h.2 l₀).1 rfl).symm) hu

end KhovanovB
