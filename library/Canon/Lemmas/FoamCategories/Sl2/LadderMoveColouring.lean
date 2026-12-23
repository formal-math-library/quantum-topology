/-
Colourings of ladder webs along the moves of the reduction of closed ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderColouring
import Canon.Lemmas.FoamCategories.Sl2.LadderInduction
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Colourings along the moves of ladder webs

For each move the colourings of the old piece with given ends are those of the new one, times a
choice of pigment for the circle removed, and on an upright labelled `1` between the two rungs the
second pigment is, up to a flip fixed by the labels, read off at an end or at the circle.

## Main definitions

* `FoamCat.Sl2.IsMiddleRead`: where a colour between the two rungs of a move is read off.

## Main results

* `FoamCat.Sl2.exists_moveEquiv`: the bijection for each move.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The paths of a ladder from `R` to `L`. -/
abbrev ColouredPaths (w : List (Rung m)) (L R : Colouring m) : Type :=
  Between Colouring.rungStep (w.map Rung.colour) L R

/-- The circles removed by a move. -/
abbrev circleCount (c : Bool) : ℕ := if c = true then 1 else 0

/-- The bijections of colourings of a move over the labels `μ`, for all colourings of its ends. -/
abbrev MoveEquiv (μ : Labels m) (mid mid' : List (Rung m)) (c : Bool) : Type :=
  ∀ L M, HasLabels M μ →
    ColouredPaths mid L M ≃ (Fin (circleCount c) → Bool) × ColouredPaths mid' L M

/-- Between the two rungs of `mid`, on every upright labelled `1`, the place of the second
pigment is, up to a flip that does not depend on the colouring, that on an upright labelled `1`
at the right end or at the left end, or the choice for the circle. -/
def IsMiddleRead {μ : Labels m} {mid mid' : List (Rung m)} {c : Bool}
    (e : MoveEquiv μ mid mid' c) : Prop :=
  ∀ k l μ' ν, mid = [k, l] → wordAct Rung.act [l] (some μ) = some ν →
    wordAct Rung.act mid (some μ) = some μ' → ∀ j, ν j = 1 → ∃ flip : Bool,
    (∃ j', μ j' = 1 ∧ ∀ L M (_ : HasLabels M μ) (s : ColouredPaths mid L M),
      s.1.getD 1 M true j = xor flip (M true j')) ∨
    (∃ j', μ' j' = 1 ∧ ∀ L M (_ : HasLabels M μ) (s : ColouredPaths mid L M),
      s.1.getD 1 M true j = xor flip (L true j')) ∨
    ∃ t, ∀ L M (h : HasLabels M μ) (s : ColouredPaths mid L M),
      s.1.getD 1 M true j = xor flip ((e L M h s).1 t)

/-- The colour of the opposite rung. -/
theorem colour_single_reverse (a : Step m) :
    (Rung.single a.reverse).colour = (a.2, !decide (a.1 = 1), 1) := by
  rcases Int.units_eq_one_or a.1 with e | e <;>
    simp [Rung.colour, Rung.step, Rung.label, Step.reverse, e, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The colour of the opposite thick rung. -/
theorem colour_double_reverse (a : Step m) :
    (Rung.double a.reverse).colour = (a.2, !decide (a.1 = 1), 2) := by
  rcases Int.units_eq_one_or a.1 with e | e <;>
    simp [Rung.colour, Rung.step, Rung.label, Step.reverse, e, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The upright a step reaches, in bits. -/
theorem localCount_step {a : Step m} {R : Colouring m} {μ : Labels m} (h : HasLabels R μ) :
    Colouring.localCount (Colouring.localPart a.2 R) (!decide (a.1 = 1)) = μ a.target ∧
      Colouring.localCount (Colouring.localPart a.2 R) (decide (a.1 = 1)) = μ a.source :=
  localCount_eq (l := .single a) h

/-- Between two rungs the labels are those after the right one. -/
theorem middle_data {k l : Rung m} {μ ν : Labels m} {L M : Colouring m}
    (hν : wordAct Rung.act [l] (some μ) = some ν) (hM : HasLabels M μ)
    (s : ColouredPaths [k, l] L M) :
    HasLabels (s.1.getD 1 M) ν ∧ Colouring.rungStep l.colour (s.1.getD 1 M) M ∧
      Colouring.rungStep k.colour L (s.1.getD 1 M) := by
  have h := Between.val_eq_of_twoEquiv s
  have hM' : s.1.getD 1 M = (Between.twoEquiv s).1 := by rw [h]; rfl
  rw [hM']
  exact ⟨hasLabels_of_step (Between.twoEquiv s).2.2 hM (by simpa using hν),
    (Between.twoEquiv s).2.2, (Between.twoEquiv s).2.1⟩

/-- An upright read in bits. -/
theorem localPart_apply (i : Fin (m - 1)) (R : Colouring m) (a h : Bool) :
    R a (if h = true then hi i else lo i) = Colouring.localPart i R a h :=
  rfl

/-- The reading off for two rungs at one node: away from it nothing changes, and at it the
reading is given on the bits. -/
theorem isMiddleRead_of_local {μ : Labels m} {k l : Rung m} {mid' : List (Rung m)} {c : Bool}
    (e : MoveEquiv μ [k, l] mid' c) (i : Fin (m - 1)) (hl : l.step.2 = i)
    (hloc : ∀ ν, wordAct Rung.act [l] (some μ) = some ν → ∀ h,
      ν (if h = true then hi i else lo i) = 1 → ∃ flip : Bool,
        (μ (if (!h) = true then hi i else lo i) = 1 ∧ ∀ L M, HasLabels M μ →
          ∀ s : ColouredPaths [k, l] L M,
            Colouring.localPart i (s.1.getD 1 M) true h =
              xor flip (Colouring.localPart i M true (!h))) ∨
        ∃ t, ∀ L M (hM : HasLabels M μ) (s : ColouredPaths [k, l] L M),
          Colouring.localPart i (s.1.getD 1 M) true h = xor flip ((e L M hM s).1 t)) :
    IsMiddleRead e := by
  intro k' l' μ' ν heq hν _ j hj
  obtain ⟨rfl, rfl⟩ : k = k' ∧ l = l' := by simpa using heq
  by_cases hlo : j = lo i
  · subst hlo
    obtain ⟨flip, ⟨h1, h2⟩ | ⟨t, ht⟩⟩ := hloc ν hν false hj
    · exact ⟨flip, Or.inl ⟨_, h1, h2⟩⟩
    · exact ⟨flip, Or.inr (Or.inr ⟨t, ht⟩)⟩
  by_cases hhi : j = hi i
  · subst hhi
    obtain ⟨flip, ⟨h1, h2⟩ | ⟨t, ht⟩⟩ := hloc ν hν true hj
    · exact ⟨flip, Or.inl ⟨_, h1, h2⟩⟩
    · exact ⟨flip, Or.inr (Or.inr ⟨t, ht⟩)⟩
  · refine ⟨false, Or.inl ⟨j, ?_, fun L M hM s => ?_⟩⟩
    · simp only [wordAct_cons, wordAct_nil, Rung.act] at hν
      split_ifs at hν with hc
      obtain rfl := Option.some.inj hν
      have hside : j ≠ l.step.source ∧ j ≠ l.step.target := by
        subst hl
        rcases Int.units_eq_one_or l.step.1 with e' | e' <;>
          simp [Step.source, Step.target, e', show (-1 : ℤˣ) ≠ 1 by decide] <;>
          constructor <;> assumption
      rwa [Function.update_of_ne hside.2, Function.update_of_ne hside.1] at hj
    · subst hl
      simpa using (middle_data hν hM s).2.1.1 true j hlo hhi

/-- Between the rungs of a digon the single pigment is the one that was on the other upright. -/
theorem local_read_cancel : ∀ b q R h, Colouring.localCount R (!b) = Colouring.localCount R b + 1 →
    Colouring.LocalRung (!b) 1 q R → Colouring.localCount q h = 1 →
      Colouring.localCount R (!h) = 1 ∧ q true h = R true (!h) := by decide +kernel

/-- Between the rungs of a circle the two uprights carry one pigment each. -/
theorem local_read_circle : ∀ b q R h, Colouring.localCount R (!b) = 2 →
    Colouring.localCount R b = 0 → Colouring.LocalRung (!b) 1 q R →
      q true h = xor (h != b) (q true b) := by decide +kernel

/-- Beside an exchange, at the upright which two rungs reach. -/
theorem local_read_target : ∀ b q R, Colouring.LocalRung b 1 q R →
    Colouring.localCount R (!b) = 0 →
      (Colouring.localCount R b = 1 → q true (!b) = R true b) ∧
      (Colouring.localCount R b = 2 → q true (!b) = !q true b) := by decide +kernel

/-- Beside an exchange, at the upright which two rungs leave. -/
theorem local_read_source : ∀ b q R, Colouring.LocalRung b 1 q R →
    Colouring.localCount R b = 2 →
      (Colouring.localCount R (!b) = 0 → q true b = !q true (!b)) ∧
      (Colouring.localCount R (!b) = 1 → q true b = R true (!b)) := by decide +kernel

/-- The labels between the rungs, in bits. -/
theorem localCount_middle {k l : Rung m} {μ ν : Labels m} {L M : Colouring m} (i : Fin (m - 1))
    (hν : wordAct Rung.act [l] (some μ) = some ν) (hM : HasLabels M μ)
    (s : ColouredPaths [k, l] L M) {h : Bool} (hj : ν (if h = true then hi i else lo i) = 1) :
    Colouring.localCount (Colouring.localPart i (s.1.getD 1 M)) h = 1 := by
  refine Colouring.localCount_of_count ?_
  rw [(middle_data hν hM s).1, hj]
  rfl

/-- The bijections of a move other than the circle, from one between the pieces. -/
def withoutCircle {μ : Labels m} {mid mid' : List (Rung m)}
    (e : ∀ L M, HasLabels M μ → ColouredPaths mid L M ≃ ColouredPaths mid' L M) :
    MoveEquiv μ mid mid' false :=
  fun L M h => (e L M h).trans
    (haveI : IsEmpty (Fin (circleCount false)) := Fin.isEmpty
     (Equiv.uniqueProd _ _).symm)

/-- The labels after a rung at the two uprights of its node. -/
theorem act_node {l : Rung m} {μ ν : Labels m} (hν : wordAct Rung.act [l] (some μ) = some ν) :
    (ν l.step.target : ℕ) = μ l.step.target + l.label ∧
      (ν l.step.source : ℕ) + l.label = μ l.step.source := by
  simp only [wordAct_cons, wordAct_nil, Rung.act] at hν
  split_ifs at hν with hc
  obtain rfl := Option.some.inj hν
  rw [Function.update_self, Function.update_of_ne l.step.source_ne_target, Function.update_self]
  exact ⟨rfl, Nat.sub_add_cancel hc.1⟩

/-- The upright of a node in bits is its source or its target. -/
theorem bit_upright (a : Step m) (h : Bool) :
    (if h = true then hi a.2 else lo a.2) =
      if h = decide (a.1 = 1) then a.source else a.target := by
  rcases Int.units_eq_one_or a.1 with e | e <;> cases h <;>
    simp [Step.source, Step.target, Step.left, Step.right, lo, hi, e,
      show (-1 : ℤˣ) ≠ 1 by decide]

/-- Reading off at a node where no upright between the rungs is labelled `1`. -/
theorem isMiddleRead_of_none {μ : Labels m} {mid' : List (Rung m)} {k l : Rung m} {a : Step m}
    (hl : l.step = a.reverse) (e : MoveEquiv μ [k, l] mid' false)
    (hcase : ((μ a.target : ℕ) = 2 ∧ (μ a.source : ℕ) = 0 ∧ l.label = 2) ∨
      ((μ a.target : ℕ) = 1 ∧ (μ a.source : ℕ) = 1 ∧ l.label = 1)) : IsMiddleRead e := by
  refine isMiddleRead_of_local e a.2 (by rw [hl]; rfl) fun ν hν h hj => ?_
  obtain ⟨h1, h2⟩ := act_node hν
  rw [hl, Step.target_reverse] at h1
  rw [hl, Step.source_reverse] at h2
  rw [bit_upright] at hj
  exfalso
  split_ifs at hj <;>
    (have h3 := congrArg Fin.val hj
     simp only [Fin.val_one] at h3
     omega)

/-- Reading off beside an exchange at an upright that both rungs meet. -/
theorem exchange_read {μ μ' ν : Labels m} {k l : Rung m} (hne : k.step.2 ≠ l.step.2)
    (hk : k.step.1 = -1) (hl : l.step.1 = 1) (e : MoveEquiv μ [k, l] [l, k] false)
    (hν : wordAct Rung.act [l] (some μ) = some ν)
    (hμ' : wordAct Rung.act [k] (some ν) = some μ') {j : Fin m} (hj : ν j = 1)
    (hjl : j = l.step.source ∨ j = l.step.target) (hjk : j = k.step.source ∨ j = k.step.target) :
    ∃ flip : Bool,
      (∃ j', μ j' = 1 ∧ ∀ L M (_ : HasLabels M μ) (s : ColouredPaths [k, l] L M),
        s.1.getD 1 M true j = xor flip (M true j')) ∨
      ∃ j', μ' j' = 1 ∧ ∀ L M (_ : HasLabels M μ) (s : ColouredPaths [k, l] L M),
        s.1.getD 1 M true j = xor flip (L true j') := by
  obtain ⟨l1, l2⟩ := act_node hν
  obtain ⟨k1, k2⟩ := act_node hμ'
  have hjν : (ν j : ℕ) = 1 := by rw [hj]; rfl
  have hst : l.step.source ≠ k.step.target ∧ l.step.target ≠ k.step.source := by
    have hn : (k.step.2 : ℕ) ≠ l.step.2 := fun h => hne (Fin.ext h)
    constructor <;>
      (intro h
       simp [Step.source, Step.target, Step.left, Step.right, hk, hl, Fin.ext_iff,
         show (-1 : ℤˣ) ≠ 1 by decide] at h
       omega)
  have hboth : ¬(l.step.source = k.step.source ∧ l.step.target = k.step.target) := by
    simp [Step.source, Step.target, Step.left, Step.right, hk, hl, Fin.ext_iff,
      show (-1 : ℤˣ) ≠ 1 by decide]
    omega
  have hout : ∀ u, u = l.step.source ∨ u = l.step.target → u ≠ j →
      u ≠ k.step.source ∧ u ≠ k.step.target := by
    intro u hu huj
    rcases hu with rfl | rfl
    · have hj' : j = l.step.target := hjl.resolve_left fun h => huj h.symm
      subst hj'
      refine ⟨fun h' => hboth ⟨h', hjk.resolve_left hst.2⟩, hst.1⟩
    · have hj' : j = l.step.source := hjl.resolve_right fun h => huj h.symm
      subst hj'
      exact ⟨hst.2, fun h' => hboth ⟨hjk.resolve_right hst.1, h'⟩⟩
  have hsame : ∀ u, u = l.step.source ∨ u = l.step.target → u ≠ j → μ' u = ν u ∧
      ∀ L M, HasLabels M μ → ∀ s : ColouredPaths [k, l] L M,
        L true u = s.1.getD 1 M true u := by
    intro u hu huj
    obtain ⟨h₁, h₂⟩ := hout u hu huj
    constructor
    · simp only [wordAct_cons, wordAct_nil, Rung.act] at hμ'
      split_ifs at hμ' with hc
      obtain rfl := Option.some.inj hμ'
      rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
    · intro L M hM s
      have hside : u ≠ lo k.step.2 ∧ u ≠ hi k.step.2 := by
        simp [Step.source, Step.target, hk, show (-1 : ℤˣ) ≠ 1 by decide] at h₁ h₂
        exact ⟨h₁, h₂⟩
      exact (middle_data hν hM s).2.2.1 true u hside.1 hside.2
  have ht : l.step.target = lo l.step.2 := by simp [Step.target, Step.left, lo, hl]
  have hs : l.step.source = hi l.step.2 := by simp [Step.source, Step.right, hi, hl]
  have hlne := l.step.source_ne_target
  have labelled : ∀ L M, HasLabels M μ → ∀ s : ColouredPaths [k, l] L M,
      Colouring.LocalRung true l.label (Colouring.localPart l.step.2 (s.1.getD 1 M))
        (Colouring.localPart l.step.2 M) := fun L M hM s => by
    have h := (middle_data hν hM s).2.1.2
    simpa [Rung.colour, hl] using h
  have bits : ∀ M, HasLabels M μ →
      Colouring.localCount (Colouring.localPart l.step.2 M) false = μ l.step.target ∧
        Colouring.localCount (Colouring.localPart l.step.2 M) true = μ l.step.source :=
    fun M hM => by simpa [hl] using localCount_step (a := l.step) hM
  rcases hjl with rfl | rfl
  · -- the upright both rungs leave
    have hjk' : l.step.source = k.step.source := hjk.resolve_right fun h => hst.1 h
    rw [← hjk'] at k2
    have hr : l.label = 1 := by
      have := (μ l.step.source).isLt
      cases l <;> cases k <;> simp [Rung.label] at k2 l2 ⊢ <;> omega
    rw [hr] at l1 l2
    obtain ⟨hμt, hL⟩ := hsame l.step.target (Or.inr rfl) hlne.symm
    have hcase : (μ l.step.target : ℕ) = 0 ∨ (μ l.step.target : ℕ) = 1 := by
      have := (ν l.step.target).isLt
      omega
    rcases hcase with h0 | h1
    · refine ⟨true, Or.inr ⟨l.step.target, by rw [hμt]; exact Fin.ext (by omega),
        fun L M hM s => ?_⟩⟩
      rw [hL L M hM s]
      have h := ((local_read_source true _ _ (hr ▸ labelled L M hM s))
        (by rw [(bits M hM).2]; omega)).1 (by rw [Bool.not_true, (bits M hM).1]; omega)
      simpa [Colouring.localPart, hs, ht] using h
    · refine ⟨false, Or.inl ⟨l.step.target, Fin.ext (by omega), fun L M hM s => ?_⟩⟩
      have h := ((local_read_source true _ _ (hr ▸ labelled L M hM s))
        (by rw [(bits M hM).2]; omega)).2 (by rw [Bool.not_true, (bits M hM).1]; omega)
      simpa [Colouring.localPart, hs, ht] using h
  · -- the upright both rungs reach
    have hjk' : l.step.target = k.step.target := hjk.resolve_left fun h => hst.2 h
    rw [← hjk'] at k1
    have hr : l.label = 1 := by
      have := (μ' l.step.target).isLt
      cases l <;> cases k <;> simp [Rung.label] at k1 l1 ⊢ <;> omega
    rw [hr] at l1 l2
    obtain ⟨hμs, hL⟩ := hsame l.step.source (Or.inl rfl) hlne
    have hcase : (μ l.step.source : ℕ) = 2 ∨ (μ l.step.source : ℕ) = 1 := by
      have := (μ l.step.source).isLt
      omega
    rcases hcase with h2 | h1
    · refine ⟨true, Or.inr ⟨l.step.source, by rw [hμs]; exact Fin.ext (by omega),
        fun L M hM s => ?_⟩⟩
      rw [hL L M hM s]
      have h := ((local_read_target true _ _ (hr ▸ labelled L M hM s))
        (by rw [Bool.not_true, (bits M hM).1]; omega)).2 (by rw [(bits M hM).2]; omega)
      simpa [Colouring.localPart, hs, ht] using h
    · refine ⟨false, Or.inl ⟨l.step.source, Fin.ext (by omega), fun L M hM s => ?_⟩⟩
      have h := ((local_read_target true _ _ (hr ▸ labelled L M hM s))
        (by rw [Bool.not_true, (bits M hM).1]; omega)).1 (by rw [(bits M hM).2]; omega)
      simpa [Colouring.localPart, hs, ht] using h

/-- Reading off along an exchange. -/
theorem isMiddleRead_exchange {μ : Labels m} {k l : Rung m} (hne : k.step.2 ≠ l.step.2)
    (hk : k.step.1 = -1) (hl : l.step.1 = 1) (e : MoveEquiv μ [k, l] [l, k] false) :
    IsMiddleRead e := by
  intro k' l' μ' ν heq hν hμ' j hj
  obtain ⟨rfl, rfl⟩ : k = k' ∧ l = l' := by simpa using heq
  have hμ'' : wordAct Rung.act [k] (some ν) = some μ' := by
    rw [← hν, ← wordAct_append]
    exact hμ'
  by_cases hjl : j = l.step.source ∨ j = l.step.target
  · by_cases hjk : j = k.step.source ∨ j = k.step.target
    · obtain ⟨flip, h | h⟩ := exchange_read hne hk hl e hν hμ'' hj hjl hjk
      · exact ⟨flip, Or.inl h⟩
      · exact ⟨flip, Or.inr (Or.inl h)⟩
    · have hside : j ≠ lo k.step.2 ∧ j ≠ hi k.step.2 := by
        simp [Step.source, Step.target, hk, show (-1 : ℤˣ) ≠ 1 by decide] at hjk
        exact hjk
      refine ⟨false, Or.inr (Or.inl ⟨j, ?_, fun L M hM s => ?_⟩)⟩
      · simp only [wordAct_cons, wordAct_nil, Rung.act] at hμ''
        split_ifs at hμ'' with hc
        obtain rfl := Option.some.inj hμ''
        rwa [Function.update_of_ne fun h => hjk (Or.inr h),
          Function.update_of_ne fun h => hjk (Or.inl h)]
      · rw [Bool.false_xor]
        exact ((middle_data hν hM s).2.2.1 true j hside.1 hside.2).symm
  · have hside : j ≠ lo l.step.2 ∧ j ≠ hi l.step.2 := by
      simp [Step.source, Step.target, hl] at hjl
      exact hjl.symm
    refine ⟨false, Or.inl ⟨j, ?_, fun L M hM s => ?_⟩⟩
    · simp only [wordAct_cons, wordAct_nil, Rung.act] at hν
      split_ifs at hν with hc
      obtain rfl := Option.some.inj hν
      rwa [Function.update_of_ne fun h => hjl (Or.inr h),
        Function.update_of_ne fun h => hjl (Or.inl h)] at hj
    · rw [Bool.false_xor]
      exact (middle_data hν hM s).2.1.1 true j hside.1 hside.2

/-- **The colourings along a circle**: its choice is the place of the second pigment between the
two rungs, read at the source of the left one. -/
theorem exists_moveEquiv_circle {μ : Labels m} {a : Step m} (hs : μ a.source = 0)
    (ht : μ a.target = 2) :
    ∃ e : MoveEquiv μ [.single a, .single a.reverse] [] true, IsMiddleRead e ∧
      ∀ L M (h : HasLabels M μ) (s : ColouredPaths [.single a, .single a.reverse] L M),
        s.1.getD 1 M true a.source = (e L M h s).1 ⟨0, Nat.one_pos⟩ := by
  have hs' : (μ a.source : ℕ) = 0 := by rw [hs]; rfl
  have ht' : (μ a.target : ℕ) = 2 := by rw [ht]; rfl
  have hw : [Rung.single a, Rung.single a.reverse].map Rung.colour =
      [(a.2, decide (a.1 = 1), 1), (a.2, !decide (a.1 = 1), 1)] := by
    simp [colour_single_reverse]
    rfl
  let cast : ∀ L M, ColouredPaths [Rung.single a, Rung.single a.reverse] L M ≃
      Between Colouring.rungStep [(a.2, decide (a.1 = 1), 1), (a.2, !decide (a.1 = 1), 1)] L M :=
    fun L M => Equiv.subtypeEquivRight fun _ => by rw [hw]
  refine ⟨fun L M hM => (cast L M).trans <| (Colouring.circleEquiv
      ((localCount_step hM).1.trans ht') ((localCount_step hM).2.trans hs')).trans
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool).symm (Equiv.refl _)),
    isMiddleRead_of_local _ a.2 rfl fun ν hν b hj => ?_, fun L M hM s => ?_⟩
  swap
  · have hv := Between.val_eq_of_twoEquiv (cast L M s)
    have hv' : (cast L M s).1 = s.1 := rfl
    rw [hv'] at hv
    rw [hv]
    show _ = Colouring.localPart a.2 _ true (decide (a.1 = 1))
    rw [← localPart_apply]
    rw [bit_upright, if_pos rfl]
    rfl
  · refine ⟨b != decide (a.1 = 1), Or.inr ⟨⟨0, Nat.one_pos⟩, fun L M hM s => ?_⟩⟩
    have h1 := (middle_data hν hM s).2.1.2
    rw [colour_single_reverse] at h1
    rw [local_read_circle _ _ _ b ((localCount_step hM).1.trans ht')
      ((localCount_step hM).2.trans hs') h1]
    congr 1
    have hv := Between.val_eq_of_twoEquiv (cast L M s)
    have hv' : (cast L M s).1 = s.1 := rfl
    rw [hv'] at hv
    rw [hv]
    rfl

/-- **The colourings along every move.** -/
theorem exists_moveEquiv {μ : Labels m} {mid mid' : List (Rung m)} {c : Bool}
    (hm : LadderMove μ mid mid' c) : ∃ e : MoveEquiv μ mid mid' c, IsMiddleRead e := by
  cases hm with
  | exchange k l h hk hl =>
    refine ⟨withoutCircle fun L M _ => ?_, isMiddleRead_exchange h hk hl _⟩
    show Between _ [k.colour, l.colour] L M ≃ Between _ [l.colour, k.colour] L M
    simpa [Rung.colour, hk, hl, show (-1 : ℤˣ) ≠ 1 by decide] using
      (Colouring.exchangeEquiv (L := L) (R := M) (r := l.label) (s := k.label) h.symm).symm
  | swap a hs ht =>
    have hs' : (μ a.source : ℕ) = 1 := by rw [hs]; rfl
    have ht' : (μ a.target : ℕ) = 1 := by rw [ht]; rfl
    refine ⟨withoutCircle fun L M hM => ?_,
      isMiddleRead_of_none (a := a) rfl _ (Or.inr ⟨ht', hs', rfl⟩)⟩
    show Between _ [(a.2, decide (a.1 = 1), 1), (Rung.single a.reverse).colour] L M ≃
      Between _ [(Rung.single a.reverse).colour, (a.2, decide (a.1 = 1), 1)] L M
    rw [colour_single_reverse]
    exact Colouring.swapEquiv ((localCount_step hM).1.trans ht') ((localCount_step hM).2.trans hs')
  | cancel a h =>
    refine ⟨withoutCircle fun L M hM => ?_, isMiddleRead_of_local _ a.2 rfl fun ν hν b hj => ?_⟩
    · show Between _ [(a.2, decide (a.1 = 1), 1), (Rung.single a.reverse).colour] L M ≃
        Between _ [] L M
      rw [colour_single_reverse]
      exact Colouring.cancelEquiv (by rw [(localCount_step hM).1, (localCount_step hM).2, h])
    · refine ⟨false, Or.inl ⟨?_, fun L M hM s => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := act_node hν
        simp [Rung.step, Rung.label, Step.target_reverse, Step.source_reverse] at h1 h2
        rw [bit_upright] at hj ⊢
        refine Fin.ext ?_
        rcases Bool.eq_or_eq_not b (decide (a.1 = 1)) with e | e <;> subst e <;>
          simp at hj ⊢ <;> simp [hj] at h1 h2 <;> omega
      · have h1 := (middle_data hν hM s).2.1.2
        rw [colour_single_reverse] at h1
        rw [Bool.false_xor]
        exact (local_read_cancel _ _ _ b (by rw [(localCount_step hM).1, (localCount_step hM).2, h])
          h1 (localCount_middle a.2 hν hM s hj)).2
  | cancelThick a hs ht =>
    have hs' : (μ a.source : ℕ) = 0 := by rw [hs]; rfl
    have ht' : (μ a.target : ℕ) = 2 := by rw [ht]; rfl
    refine ⟨withoutCircle fun L M hM => ?_,
      isMiddleRead_of_none (a := a) rfl _ (Or.inl ⟨ht', hs', rfl⟩)⟩
    show Between _ [(a.2, decide (a.1 = 1), 2), (Rung.double a.reverse).colour] L M ≃
      Between _ [] L M
    rw [colour_double_reverse]
    exact Colouring.cancelThickEquiv ((localCount_step hM).1.trans ht')
      ((localCount_step hM).2.trans hs')
  | lowerThin a hs ht =>
    have hs' : (μ a.source : ℕ) = 0 := by rw [hs]; rfl
    have ht' : (μ a.target : ℕ) = 2 := by rw [ht]; rfl
    refine ⟨withoutCircle fun L M hM => ?_,
      isMiddleRead_of_none (a := a) rfl _ (Or.inl ⟨ht', hs', rfl⟩)⟩
    show Between _ [(a.2, decide (a.1 = 1), 1), (Rung.double a.reverse).colour] L M ≃
      Between _ [(Rung.single a.reverse).colour] L M
    rw [colour_double_reverse, colour_single_reverse]
    exact Colouring.lowerThinEquiv ((localCount_step hM).1.trans ht')
      ((localCount_step hM).2.trans hs')
  | raiseThin a hs ht =>
    have hs' : (μ a.source : ℕ) = 1 := by rw [hs]; rfl
    have ht' : (μ a.target : ℕ) = 1 := by rw [ht]; rfl
    refine ⟨withoutCircle fun L M hM => ?_,
      isMiddleRead_of_none (a := a) rfl _ (Or.inr ⟨ht', hs', rfl⟩)⟩
    show Between _ [(a.2, decide (a.1 = 1), 2), (Rung.single a.reverse).colour] L M ≃
      Between _ [(a.2, decide (a.1 = 1), 1)] L M
    rw [colour_single_reverse]
    exact Colouring.raiseThinEquiv ((localCount_step hM).1.trans ht')
      ((localCount_step hM).2.trans hs')
  | circle a hs ht =>
    obtain ⟨e, he, -⟩ := exists_moveEquiv_circle hs ht
    exact ⟨e, he⟩

end FoamCat.Sl2
