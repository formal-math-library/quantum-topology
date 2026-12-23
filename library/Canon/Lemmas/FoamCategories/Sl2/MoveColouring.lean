/-
The moves that reduce closed ladders keep the colourings, except the circle, which doubles them.
-/
import Canon.Lemmas.FoamCategories.Sl2.RungColouring

/-!
# Colourings along the moves

For given colourings of the two ends, each move of the reduction of closed ladders other than the
circle keeps the number of colourings, at most one, and the circle has two for equal ends, told
apart by the pigment that moves.  So the colourings of a closed web are the choices of a pigment
for each circle removed on the way to the empty ladder.  The two rungs of a move are the rung
`(i, b, r)` after the opposite rung `(i, !b, s)`, for both directions `b`; its upright `!b` gains
and its upright `b` loses, in the bits of `FoamCat.Sl2.Colouring.localPart`.

## Main results

* `FoamCat.Sl2.Colouring.cancelEquiv`, `cancelThickEquiv`, `lowerThinEquiv`, `raiseThinEquiv`,
  `swapEquiv`, `circleEquiv`: the moves at one place.
-/

namespace FoamCat.Sl2.Colouring

open Between

variable {m : ℕ} {i : Fin (m - 1)} {L M R : Colouring m} {b : Bool}

/-- Two types with at most one element each are in bijection when both are empty or neither. -/
noncomputable def equivOfIff {A B : Sort*} [Subsingleton A] [Subsingleton B]
    (h : Nonempty A ↔ Nonempty B) : A ≃ B where
  toFun a := Classical.choice (h.1 ⟨a⟩)
  invFun b := Classical.choice (h.2 ⟨b⟩)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The bits at two uprights, one by one. -/
def localOfBits (a b c d : Bool) : Local
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d

theorem localOfBits_apply (p : Local) :
    localOfBits (p false false) (p false true) (p true false) (p true true) = p := by
  funext x y
  cases x <;> cases y <;> rfl

/-- Statements about all bits at two uprights are decided by four bits. -/
local instance {P : Local → Prop} [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff (∀ a b c d, P (localOfBits a b c d))
    ⟨fun h p => localOfBits_apply p ▸ h .., fun h _ _ _ _ => h _⟩

/-- The existence of bits at two uprights is decided by four bits. -/
local instance {P : Local → Prop} [DecidablePred P] : Decidable (∃ p, P p) :=
  decidable_of_iff (∃ a b c d, P (localOfBits a b c d))
    ⟨fun ⟨_, _, _, _, h⟩ => ⟨_, h⟩, fun ⟨p, h⟩ => ⟨_, _, _, _, (localOfBits_apply p).symm ▸ h⟩⟩

/-- Bits at two uprights are compared one by one. -/
local instance : DecidableEq Local := fun p q =>
  decidable_of_iff (∀ x y, p x y = q x y) ⟨fun h => funext₂ h, fun h x y => congrFun₂ h x y⟩

/-- A statement about two elements with the conditions on the first one tested first. -/
theorem forall_comm_of {A B : Local → Prop} {C : Local → Local → Prop} :
    (∀ q q', A q → B q → C q q') ↔ ∀ q, A q → B q → ∀ q', C q q' :=
  ⟨fun h q hA hB q' => h q q' hA hB, fun h q q' hA hB => h q hA hB q'⟩

set_option synthInstance.maxSize 1000 in
/-- The middle bits of a digon between labels differing by one are unique, and exist only for
equal ends. -/
theorem local_cancel : ∀ b L R, localCount R (!b) = localCount R b + 1 →
    ((∃ q, LocalRung b 1 L q ∧ LocalRung (!b) 1 q R) ↔ L = R) ∧
      ∀ q q', LocalRung b 1 L q → LocalRung (!b) 1 q R → LocalRung b 1 L q' →
        LocalRung (!b) 1 q' R → q = q' := by
  simp only [forall_comm_of]
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The middle bits of the thick pair at labels two and zero. -/
theorem local_cancelThick : ∀ b L R, localCount R (!b) = 2 → localCount R b = 0 →
    ((∃ q, LocalRung b 2 L q ∧ LocalRung (!b) 2 q R) ↔ L = R) ∧
      ∀ q q', LocalRung b 2 L q → LocalRung (!b) 2 q R → LocalRung b 2 L q' →
        LocalRung (!b) 2 q' R → q = q' := by
  simp only [forall_comm_of]
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The middle bits of a thin rung after an opposite thick one at labels two and zero. -/
theorem local_lowerThin : ∀ b L R, localCount R (!b) = 2 → localCount R b = 0 →
    ((∃ q, LocalRung b 1 L q ∧ LocalRung (!b) 2 q R) ↔ LocalRung (!b) 1 L R) ∧
      ∀ q q', LocalRung b 1 L q → LocalRung (!b) 2 q R → LocalRung b 1 L q' →
        LocalRung (!b) 2 q' R → q = q' := by
  simp only [forall_comm_of]
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The middle bits of a thick rung after an opposite thin one at labels one and one. -/
theorem local_raiseThin : ∀ b L R, localCount R (!b) = 1 → localCount R b = 1 →
    ((∃ q, LocalRung b 2 L q ∧ LocalRung (!b) 1 q R) ↔ LocalRung b 1 L R) ∧
      ∀ q q', LocalRung b 2 L q → LocalRung (!b) 1 q R → LocalRung b 2 L q' →
        LocalRung (!b) 1 q' R → q = q' := by
  simp only [forall_comm_of]
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The middle bits of two opposite thin rungs in both orders at labels one and one. -/
theorem local_swap : ∀ b L R, localCount R (!b) = 1 → localCount R b = 1 →
    ((∃ q, LocalRung b 1 L q ∧ LocalRung (!b) 1 q R) ↔
      ∃ q, LocalRung (!b) 1 L q ∧ LocalRung b 1 q R) ∧
      (∀ q q', LocalRung b 1 L q → LocalRung (!b) 1 q R → LocalRung b 1 L q' →
        LocalRung (!b) 1 q' R → q = q') ∧
      ∀ q q', LocalRung (!b) 1 L q → LocalRung b 1 q R → LocalRung (!b) 1 L q' →
        LocalRung b 1 q' R → q = q' := by
  simp only [forall_comm_of]
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The middle bits of a circle: the pigment on one upright. -/
theorem local_circle : ∀ b L R, localCount R (!b) = 2 → localCount R b = 0 →
    ((∃ q, LocalRung b 1 L q ∧ LocalRung (!b) 1 q R) → L = R) ∧
      (L = R → ∀ t, ∃ q, LocalRung b 1 L q ∧ LocalRung (!b) 1 q R ∧ q true b = t) ∧
      ∀ q q', LocalRung b 1 L q → LocalRung (!b) 1 q R → LocalRung b 1 L q' →
        LocalRung (!b) 1 q' R → q true b = q' true b → q = q' := by
  simp only [forall_comm_of]
  decide +kernel

/-- The local label from the label. -/
theorem localCount_of_count {n : ℕ} (h : count R (if b = true then hi i else lo i) = n) :
    localCount (localPart i R) b = n := by
  rw [count_eq_localCount] at h
  exact_mod_cast h

/-- Two rungs at one place with unique middle bits have at most one colouring with given ends. -/
theorem subsingleton_pair {x y : Bool × ℕ}
    (h : ∀ q q', LocalRung x.1 x.2 (localPart i L) q → LocalRung y.1 y.2 q (localPart i R) →
      LocalRung x.1 x.2 (localPart i L) q' → LocalRung y.1 y.2 q' (localPart i R) → q = q') :
    Subsingleton (Between rungStep [(i, x.1, x.2), (i, y.1, y.2)] L R) :=
  ⟨fun _ _ => (Between.twoEquiv.trans (twoRungEquiv x y)).injective
    (Subtype.ext (h _ _ ((twoRungEquiv x y) _).2.2.1 ((twoRungEquiv x y) _).2.2.2
      ((twoRungEquiv x y) _).2.2.1 ((twoRungEquiv x y) _).2.2.2))⟩

/-- There is a colouring of two rungs at one place with given ends when there are middle bits. -/
theorem nonempty_pair_iff {x y : Bool × ℕ} :
    Nonempty (Between rungStep [(i, x.1, x.2), (i, y.1, y.2)] L R) ↔
      AgreeAway i L R ∧
        ∃ q, LocalRung x.1 x.2 (localPart i L) q ∧ LocalRung y.1 y.2 q (localPart i R) := by
  rw [Between.twoEquiv.nonempty_congr, nonempty_subtype]
  exact twoRung_iff

/-- A digon between labels differing by one has the colourings of the empty word. -/
noncomputable def cancelEquiv
    (h : localCount (localPart i R) (!b) = localCount (localPart i R) b + 1) :
    Between rungStep [(i, b, 1), (i, !b, 1)] L R ≃ Between rungStep [] L R :=
  haveI := subsingleton_pair (x := (b, 1)) (y := (!b, 1)) (i := i) (L := L)
    (local_cancel _ _ _ h).2
  haveI : Subsingleton (Between rungStep [] L R) := Between.nilEquiv.subsingleton
  equivOfIff <| by
    rw [nonempty_pair_iff (x := (b, 1)) (y := (!b, 1)), (local_cancel _ _ _ h).1,
      Between.nilEquiv.nonempty_congr, ← eq_iff_localPart]
    exact ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩

/-- The thick pair at labels two and zero has the colourings of the empty word. -/
noncomputable def cancelThickEquiv (h : localCount (localPart i R) (!b) = 2)
    (h' : localCount (localPart i R) b = 0) :
    Between rungStep [(i, b, 2), (i, !b, 2)] L R ≃ Between rungStep [] L R :=
  haveI := subsingleton_pair (x := (b, 2)) (y := (!b, 2)) (i := i) (L := L)
    (local_cancelThick _ _ _ h h').2
  haveI : Subsingleton (Between rungStep [] L R) := Between.nilEquiv.subsingleton
  equivOfIff <| by
    rw [nonempty_pair_iff (x := (b, 2)) (y := (!b, 2)), (local_cancelThick _ _ _ h h').1,
      Between.nilEquiv.nonempty_congr, ← eq_iff_localPart]
    exact ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩

/-- A thin rung after an opposite thick one at labels two and zero has the colourings of one
thin rung. -/
noncomputable def lowerThinEquiv (h : localCount (localPart i R) (!b) = 2)
    (h' : localCount (localPart i R) b = 0) :
    Between rungStep [(i, b, 1), (i, !b, 2)] L R ≃ Between rungStep [(i, !b, 1)] L R :=
  haveI := subsingleton_pair (x := (b, 1)) (y := (!b, 2)) (i := i) (L := L)
    (local_lowerThin _ _ _ h h').2
  haveI : Subsingleton (Between rungStep [(i, !b, 1)] L R) := Between.oneEquiv.subsingleton
  equivOfIff <| by
    rw [nonempty_pair_iff (x := (b, 1)) (y := (!b, 2)), (local_lowerThin _ _ _ h h').1,
      Between.oneEquiv.nonempty_congr]
    exact ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩

/-- A thick rung after an opposite thin one at labels one and one has the colourings of one
thin rung. -/
noncomputable def raiseThinEquiv (h : localCount (localPart i R) (!b) = 1)
    (h' : localCount (localPart i R) b = 1) :
    Between rungStep [(i, b, 2), (i, !b, 1)] L R ≃ Between rungStep [(i, b, 1)] L R :=
  haveI := subsingleton_pair (x := (b, 2)) (y := (!b, 1)) (i := i) (L := L)
    (local_raiseThin _ _ _ h h').2
  haveI : Subsingleton (Between rungStep [(i, b, 1)] L R) := Between.oneEquiv.subsingleton
  equivOfIff <| by
    rw [nonempty_pair_iff (x := (b, 2)) (y := (!b, 1)), (local_raiseThin _ _ _ h h').1,
      Between.oneEquiv.nonempty_congr]
    exact ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩

/-- Two opposite thin rungs at labels one and one have the same colourings in both orders. -/
noncomputable def swapEquiv (h : localCount (localPart i R) (!b) = 1)
    (h' : localCount (localPart i R) b = 1) :
    Between rungStep [(i, b, 1), (i, !b, 1)] L R ≃ Between rungStep [(i, !b, 1), (i, b, 1)] L R :=
  have hl := local_swap b (localPart i L) _ h h'
  haveI := subsingleton_pair (x := (b, 1)) (y := (!b, 1)) (i := i) (L := L) hl.2.1
  haveI := subsingleton_pair (x := (!b, 1)) (y := (b, 1)) (i := i) (L := L) hl.2.2
  equivOfIff <| by
    rw [nonempty_pair_iff (x := (b, 1)) (y := (!b, 1)),
      nonempty_pair_iff (x := (!b, 1)) (y := (b, 1)), hl.1]

/-- The colour of a circle on a path: whether the second pigment is, between the two rungs, on the
upright that was empty. -/
noncomputable def circlePigment (s : Between rungStep [(i, b, 1), (i, !b, 1)] L R) : Bool :=
  (twoRungEquiv (b, 1) (!b, 1) (Between.twoEquiv s)).1 true b

/-- A circle at labels two and zero has the colourings of the empty word, once for each
pigment. -/
noncomputable def circleEquiv (h : localCount (localPart i R) (!b) = 2)
    (h' : localCount (localPart i R) b = 0) :
    Between rungStep [(i, b, 1), (i, !b, 1)] L R ≃ Bool × Between rungStep [] L R :=
  have hl := local_circle b (localPart i L) _ h h'
  have eq_of : ∀ s : Between rungStep [(i, b, 1), (i, !b, 1)] L R, L = R := fun s =>
    let q := twoRungEquiv (b, 1) (!b, 1) (Between.twoEquiv s)
    eq_iff_localPart.2 ⟨q.2.1, hl.1 ⟨q.1, q.2.2⟩⟩
  Equiv.ofBijective (fun s => (circlePigment s, Between.nilEquiv.symm ⟨eq_of s⟩)) <| by
    constructor
    · intro s t e
      let qs := twoRungEquiv (b, 1) (!b, 1) (Between.twoEquiv s)
      let qt := twoRungEquiv (b, 1) (!b, 1) (Between.twoEquiv t)
      exact (Between.twoEquiv.trans (twoRungEquiv (b, 1) (!b, 1))).injective
        (Subtype.ext (hl.2.2 _ _ qs.2.2.1 qs.2.2.2 qt.2.2.1 qt.2.2.2 (congrArg Prod.fst e)))
    · rintro ⟨t, z⟩
      have e : L = R := (Between.nilEquiv z).down
      obtain ⟨q, h₁, h₂, rfl⟩ := hl.2.1 (congrArg (localPart i) e) t
      refine ⟨(Between.twoEquiv.trans (twoRungEquiv (b, 1) (!b, 1))).symm
        ⟨q, ((eq_iff_localPart (i := i)).1 e).1, h₁, h₂⟩, Prod.ext ?_ ?_⟩
      · simp [circlePigment]
      · exact Between.nilEquiv.injective (Subsingleton.elim _ _)

end FoamCat.Sl2.Colouring
