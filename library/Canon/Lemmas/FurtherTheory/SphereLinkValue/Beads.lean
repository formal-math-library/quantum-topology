import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosingValue
import Canon.Lemmas.FurtherTheory.SphereLinkValue.PairExchange

/-!
# Cutting open all strands at a level

A bead on a strand cuts it open and leads the two ends down on the left of all strands. A tangle
with beads on all its upper strands makes no closed component with any tangle on top of it.

## Main definitions and results

* `FurtherTheory.beads`: the beads on the strands of a word.
* `FurtherTheory.Closes`: closing pairs of ends one after the other.
* `FurtherTheory.beadAll`: beads on all upper strands.
* `FurtherTheory.isDet_beadAll`: the colours of the lower ends then determine those of the upper.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB

namespace FurtherTheory

/-- The strings of `b` join the upper end `j` to one of the first two lower ends and the other upper
ends to the lower ends under them, said with colours. -/
def Reads {v : List Bool} (b : FramedHom (false :: true :: v) v) (j : ℕ) (c : Bool) : Prop :=
  ∀ (x y : Bool) (α β : List Bool), b.Admits (x :: y :: α) β → β = α.set j (cond c y x)

/-- The first strand is cut open and its two ends lead down on its left. -/
noncomputable def bead : ∀ s : Bool, FramedHom [false, true, s] [s]
  | false => FramedHom.stacking.tensor (w := [true, false]) (z := []) (FramedHom.strands [false])
      (FramedHom.cap false)
  | true => FramedHom.stacking.comp (v := [true, false, true]) (pairPass true)
      (FramedHom.stacking.tensor (u := [true, false]) (v := []) (FramedHom.cap false)
        (FramedHom.strands [true]))

/-- When the ends of a bead are joined again the strand is whole. -/
theorem cup_comp_bead : ∀ s : Bool, FramedHom.stacking.comp (u := [s]) (v := [false, true, s])
    (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [s])) (bead s) =
      FramedHom.strands [s]
  | false => FramedHom.stacking.zig false
  | true => by
    refine (FramedHom.stacking.comp_assoc _ _ _).symm.trans ?_
    rw [cup_comp_pairPass]
    exact FramedHom.stacking.zag false

theorem admits_cap {S : Type*} {s : Bool} {α β : List S} :
    (FramedHom.cap s).Admits α β ↔ ∃ x, α = [x, x] ∧ β = [] :=
  (FramedHom.isClassOf_mk _ _).admits_iff.trans (admits_cap_iff s)

/-- The colours of a bead. -/
theorem admits_bead {S : Type*} [Nonempty S] : ∀ {s : Bool} {x y z : S} {β : List S},
    (bead s).Admits [x, y, z] β → β = [cond s y x]
  | false, x, y, z, β, h => by
    obtain ⟨α₁, α₂, β₁, β₂, e, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff
      (w := [true, false]) (z := []) (FramedHom.strands [false]) (FramedHom.cap false)).1 h
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₁
    obtain ⟨x', rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨w, rfl, rfl⟩ := admits_cap.1 h₂
    obtain ⟨rfl, -, -⟩ : x = x' ∧ y = w ∧ z = w := by simpa using e
    rfl
  | true, x, y, z, β, h => by
    obtain ⟨γ, h₀, h⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
    obtain ⟨x', y', z', e, rfl⟩ := admits_pairPass h₀
    obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = z' := by simpa using e
    obtain ⟨α₁, α₂, β₁, β₂, e, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff
      (u := [true, false]) (v := []) (FramedHom.cap false) (FramedHom.strands [true])).1 h
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₂
    obtain ⟨w', rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨w, rfl, rfl⟩ := admits_cap.1 h₁
    obtain ⟨-, -, rfl⟩ : z = w ∧ x = w ∧ y = w' := by simpa using e
    rfl

/-- The beads on the strands of a word, from left to right. -/
noncomputable def beads : ∀ v : List Bool, List (FramedHom (false :: true :: v) v)
  | [] => []
  | s :: v => FramedHom.stacking.tensor (bead s) (FramedHom.strands v) ::
      (beads v).map fun b => FramedHom.stacking.comp (v := s :: false :: true :: v)
        (FramedHom.stacking.tensor (pairPass s) (FramedHom.strands v))
        (FramedHom.stacking.tensor (FramedHom.strands [s]) b)

/-- When the ends of a bead are joined again all strands are whole. -/
theorem cup_comp_of_mem_beads : ∀ {v : List Bool} {b : FramedHom (false :: true :: v) v},
    b ∈ beads v → FramedHom.stacking.comp (u := v) (v := false :: true :: v)
      (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands v)) b =
        FramedHom.strands v
  | [], b, h => absurd h (by simp [beads])
  | s :: v, b, h => by
    have e : FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
        (FramedHom.strands (s :: v)) = FramedHom.stacking.tensor (u := [s]) (v := [false, true, s])
          (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [s]))
            (FramedHom.strands v) :=
      ((eq_of_heq (FramedHom.stacking.tensor_assoc (u := []) (FramedHom.cup false)
        (FramedHom.strands [s]) (FramedHom.strands v))).trans
          (congrArg (FramedHom.stacking.tensor (u := []) (FramedHom.cup false))
            (FramedHom.stacking.tensor_strands [s] v))).symm
    rw [e]
    rcases List.mem_cons.1 h with rfl | h
    · refine (FramedHom.stacking.tensor_comp (u := [s]) _ (bead s) (FramedHom.strands v)
        (FramedHom.strands v)).symm.trans ?_
      rw [cup_comp_bead, FramedHom.stacking.strands_comp]
      exact FramedHom.stacking.tensor_strands [s] v
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      have e' : FramedHom.stacking.comp (u := s :: v) (v := false :: true :: s :: v)
          (FramedHom.stacking.tensor (u := [s]) (v := [false, true, s])
            (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [s]))
              (FramedHom.strands v))
          (FramedHom.stacking.tensor (pairPass s) (FramedHom.strands v)) =
          FramedHom.stacking.tensor (FramedHom.strands [s])
            (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands v)) := by
        refine (FramedHom.stacking.tensor_comp (u := [s]) _ (pairPass s) (FramedHom.strands v)
          (FramedHom.strands v)).symm.trans ?_
        rw [cup_comp_pairPass, FramedHom.stacking.strands_comp]
        exact eq_of_heq (FramedHom.stacking.tensor_assoc (w := []) (FramedHom.strands [s])
          (FramedHom.cup false) (FramedHom.strands v))
      refine (FramedHom.stacking.comp_assoc _ _ _).symm.trans
        ((congrArg (FramedHom.stacking.comp · _) e').trans
          ((FramedHom.stacking.tensor_comp (FramedHom.strands [s]) (FramedHom.strands [s])
            _ b).symm.trans ?_))
      rw [cup_comp_of_mem_beads hb, FramedHom.stacking.strands_comp]
      exact FramedHom.stacking.tensor_strands [s] v

/-- The colours of the beads on the strands after the first. -/
theorem reads_succ {v : List Bool} {s : Bool} {b : FramedHom (false :: true :: v) v} {j : ℕ}
    {c : Bool} (h : Reads b j c) :
    Reads (FramedHom.stacking.comp (v := s :: false :: true :: v)
      (FramedHom.stacking.tensor (pairPass s) (FramedHom.strands v))
      (FramedHom.stacking.tensor (FramedHom.strands [s]) b)) (j + 1) c := by
  intro x y α β hb
  obtain ⟨γ, h₀, hγ⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hb
  obtain ⟨α₁, α₂, γ₁, γ₂, e, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₀
  obtain ⟨rfl, -⟩ := (FramedHom.admits_strands_iff _).1 h₂
  obtain ⟨x', y', z, rfl, rfl⟩ := admits_pairPass h₁
  obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ α = z :: α₂ := by simpa using e
  obtain ⟨α₁, α₃, γ₁, γ₂, e, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff
    (FramedHom.strands [s]) b).1 hγ
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₁
  obtain ⟨z', rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨rfl, rfl⟩ : z = z' ∧ x :: y :: α₂ = α₃ := by simpa using e
  rw [h x y α₂ γ₂ h₂]
  rfl

/-- The colours of the bead on the first strand. -/
theorem reads_zero (v : List Bool) (s : Bool) :
    Reads (v := s :: v) (FramedHom.stacking.tensor (bead s) (FramedHom.strands v)) 0 s := by
  intro x y α β hb
  have hl := hb.length_eq.1
  obtain ⟨α₁, α₂, γ₁, γ₂, e, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff
    (bead s) (FramedHom.strands v)).1 hb
  obtain ⟨rfl, -⟩ := (FramedHom.admits_strands_iff _).1 h₂
  obtain ⟨x', y', z, rfl⟩ := List.length_eq_three.1 h₁.length_eq.1
  obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ α = z :: α₂ := by simpa using e
  rw [admits_bead h₁]
  rfl

theorem exists_reads_of_mem_beads : ∀ {v : List Bool} {b : FramedHom (false :: true :: v) v},
    b ∈ beads v → ∃ j c, Reads b j c
  | [], _, h => absurd h (by simp [beads])
  | s :: v, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, s, reads_zero v s⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      obtain ⟨j, c, h⟩ := exists_reads_of_mem_beads hb
      exact ⟨j + 1, c, reads_succ h⟩

theorem exists_mem_beads_reads : ∀ {v : List Bool} {j : ℕ}, j < v.length →
    ∃ b ∈ beads v, ∃ c, Reads b j c
  | s :: v, 0, _ => ⟨_, List.mem_cons_self, s, reads_zero v s⟩
  | s :: v, j + 1, h => by
    obtain ⟨b, hb, c, h⟩ := exists_mem_beads_reads (Nat.lt_of_succ_lt_succ h)
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hb), c, reads_succ h⟩

/-! ### Tangles with pairs of lower ends -/

section AddBead

variable {v : List Bool} {m : ℕ}

/-- A bead on top of a tangle whose lower ends come in pairs: there is one more pair. -/
noncomputable def addBead (b : FramedHom (false :: true :: v) v) (S : FramedHom (cutWord m) v) :
    FramedHom (cutWord (m + 1)) v :=
  FramedHom.stacking.comp (u := cutWord (m + 1)) (v := false :: true :: v)
    (FramedHom.stacking.tensor (FramedHom.strands [false, true]) S) b

theorem closeAt_succ_comp_addBead (i : ℕ) (b : FramedHom (false :: true :: v) v)
    (S : FramedHom (cutWord (m + 1)) v) :
    FramedHom.stacking.comp (closeAt (i + 1) (m + 1)) (addBead b S) =
      addBead b (FramedHom.stacking.comp (closeAt i m) S) := by
  have e : FramedHom.stacking.comp (closeAt (i + 1) (m + 1))
      (FramedHom.stacking.tensor (FramedHom.strands [false, true]) S) =
      FramedHom.stacking.tensor (FramedHom.strands [false, true])
        (FramedHom.stacking.comp (closeAt i m) S) := by
    refine (FramedHom.stacking.tensor_comp (FramedHom.strands [false, true])
      (FramedHom.strands [false, true]) (closeAt i m) S).symm.trans ?_
    rw [FramedHom.stacking.strands_comp]
  exact (FramedHom.stacking.comp_assoc _ _ _).symm.trans (congrArg (FramedHom.stacking.comp · b) e)

/-- When the ends of a bead are joined again it is gone. -/
theorem closeAt_zero_comp_addBead {b : FramedHom (false :: true :: v) v} (hb : b ∈ beads v)
    (S : FramedHom (cutWord m) v) : FramedHom.stacking.comp (closeAt 0 m) (addBead b S) = S := by
  have e : FramedHom.stacking.comp (closeAt 0 m)
      (FramedHom.stacking.tensor (FramedHom.strands [false, true]) S) =
      FramedHom.stacking.comp (u := cutWord m) (v := v) (w := false :: true :: v) S
        (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands v)) := by
    refine (FramedHom.stacking.tensor_comp (FramedHom.cup false) (FramedHom.strands _)
      (FramedHom.strands _) S).symm.trans (Eq.trans ?_ ((FramedHom.stacking.tensor_comp
        (FramedHom.strands []) (FramedHom.cup false) S (FramedHom.strands v)).trans ?_))
    · rw [FramedHom.stacking.strands_comp, FramedHom.stacking.strands_comp,
        FramedHom.stacking.comp_strands, FramedHom.stacking.comp_strands]
    · rw [FramedHom.stacking.strands_nil_tensor]
  refine (FramedHom.stacking.comp_assoc _ _ _).symm.trans
    ((congrArg (FramedHom.stacking.comp · b) e).trans
      ((FramedHom.stacking.comp_assoc _ _ _).trans ?_))
  rw [cup_comp_of_mem_beads hb, FramedHom.stacking.comp_strands]

end AddBead

/-- The classes of tangles whose lower ends come in pairs, with the upper word `v`. -/
abbrev Opened (v : List Bool) : Type := Σ m : ℕ, FramedHom (cutWord m) v

/-- The second tangle comes from the first by closing pairs of lower ends. -/
inductive Closes {v : List Bool} : Opened v → Opened v → Prop
  | refl (S : Opened v) : Closes S S
  | step {m i : ℕ} {S : FramedHom (cutWord (m + 1)) v} {T : Opened v} (hi : i ≤ m)
      (h : Closes ⟨m, FramedHom.stacking.comp (closeAt i m) S⟩ T) : Closes ⟨m + 1, S⟩ T

section Closes

variable {u v : List Bool}

/-- A class on top of a tangle. -/
noncomputable def push (f : FramedHom u v) (S : Opened u) : Opened v :=
  ⟨S.1, FramedHom.stacking.comp S.2 f⟩

/-- Beads on all upper strands. -/
noncomputable def beadAll (S : Opened v) : Opened v :=
  (beads v).foldr (fun b S => ⟨S.1 + 1, addBead b S.2⟩) S

theorem Closes.trans {S T R : Opened v} (h : Closes S T) (h' : Closes T R) : Closes S R := by
  induction h with
  | refl => exact h'
  | step hi _ ih => exact .step hi (ih h')

theorem Closes.push {S T : Opened u} (h : Closes S T) (f : FramedHom u v) :
    Closes (push f S) (push f T) := by
  induction h with
  | refl => exact .refl _
  | step hi _ ih =>
    refine .step hi ?_
    rw [← FramedHom.stacking.comp_assoc]
    exact ih

theorem Closes.addBead {S T : Opened v} (h : Closes S T) (b : FramedHom (false :: true :: v) v) :
    Closes ⟨S.1 + 1, addBead b S.2⟩ ⟨T.1 + 1, addBead b T.2⟩ := by
  induction h with
  | refl => exact .refl _
  | step hi _ ih =>
    refine .step (Nat.succ_le_succ hi) ?_
    rw [closeAt_succ_comp_addBead]
    exact ih

theorem Closes.beadAll {S T : Opened v} (h : Closes S T) : Closes (beadAll S) (beadAll T) := by
  unfold FurtherTheory.beadAll
  induction beads v with
  | nil => exact h
  | cons b l ih => exact ih.addBead b

/-- Beads are closed to whole strands. -/
theorem closes_beadAll (S : Opened v) : Closes (beadAll S) S := by
  have key : ∀ l : List (FramedHom (false :: true :: v) v), (∀ b ∈ l, b ∈ beads v) →
      Closes (l.foldr (fun b S => ⟨S.1 + 1, addBead b S.2⟩) S) S := by
    intro l hl
    induction l with
    | nil => exact .refl S
    | cons b l ih =>
      refine .step (Nat.zero_le _) ?_
      rw [closeAt_zero_comp_addBead (hl b List.mem_cons_self)]
      exact ih fun b' hb' => hl b' (List.mem_cons_of_mem b hb')
  exact key _ fun _ h => h

theorem Closes.noCircles {S T : Opened v} (h : Closes S T) (hT : T.2.NoCircles) :
    S.2.NoCircles := by
  induction h with
  | refl => exact hT
  | step _ _ ih => exact (FramedHom.stacking.noCircles_comp (ih hT)).2

theorem Closes.isValue {Z : Type*} {N : ∀ m : ℕ, FramedHom (cutWord m) [] → Z} {S T : Opened []}
    {z : Z} (h : Closes S T) (hT : IsValue N T.2 z) : IsValue N S.2 z := by
  induction h with
  | refl => exact hT
  | step hi _ ih => exact .close hi (ih hT).noCircles (ih hT)

/-- The colours of the upper ends of a tangle with one more bead. -/
theorem Reads.eq_set {b : FramedHom (false :: true :: v) v} {j : ℕ} {c : Bool} (hb : Reads b j c)
    {m : ℕ} {S : FramedHom (cutWord m) v} {α β : List Bool} (h : (addBead b S).Admits α β) :
    ∃ x y α' β', α = x :: y :: α' ∧ S.Admits α' β' ∧ β = β'.set j (cond c y x) := by
  obtain ⟨γ, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
  obtain ⟨α₁, α₂, γ₁, γ₂, rfl, rfl, h₃, h₄⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₁
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₃
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
  exact ⟨x, y, α₂, γ₂, rfl, h₄, hb x y γ₂ β h₂⟩

/-- **Beads on all strands**: the colours of the lower ends determine those of the upper ends. -/
theorem isDet_beadAll (S : Opened v) : IsDet (beadAll S).2 := by
  -- the upper ends that are read by one of the beads are determined
  have key : ∀ l : List (FramedHom (false :: true :: v) v), (∀ b ∈ l, ∃ j c, Reads b j c) →
      ∀ (α β β' : List Bool),
        (l.foldr (fun b S => (⟨S.1 + 1, addBead b S.2⟩ : Opened v)) S).2.Admits α β →
        (l.foldr (fun b S => (⟨S.1 + 1, addBead b S.2⟩ : Opened v)) S).2.Admits α β' →
        ∀ j, (∃ b ∈ l, ∃ c, Reads b j c) → β[j]? = β'[j]? := by
    intro l hl
    induction l with
    | nil => rintro α β β' - - j ⟨b, hb, -⟩; exact absurd hb List.not_mem_nil
    | cons b l ih =>
      rintro α β β' h h' j ⟨b', hb', c, hj⟩
      have main : ∀ {i : ℕ} {d : Bool}, Reads b i d → (i = j ∨ b' ∈ l) → β[j]? = β'[j]? := by
        intro i d hi hij
        obtain ⟨x, y, α', γ, rfl, h₁, rfl⟩ := hi.eq_set h
        obtain ⟨x', y', α'', γ', e, h₁', rfl⟩ := hi.eq_set h'
        obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ α' = α'' := by simpa using e
        by_cases hji : i = j
        · subst hji
          rw [List.getElem?_set, List.getElem?_set, if_pos rfl, if_pos rfl,
            h₁.length_eq.2, h₁'.length_eq.2]
        · rw [List.getElem?_set_ne hji, List.getElem?_set_ne hji]
          exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) _ _ _ h₁ h₁' j
            ⟨b', hij.resolve_left hji, c, hj⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact main hj (Or.inl rfl)
      · obtain ⟨i, d, hi⟩ := hl b List.mem_cons_self
        exact main hi (Or.inr hb')
  intro α β β' h h'
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < v.length
  · exact key _ (fun b hb => exists_reads_of_mem_beads hb) α β β' h h' j (exists_mem_beads_reads hj)
  · rw [List.getElem?_eq_none (by rw [h.length_eq.2]; omega),
      List.getElem?_eq_none (by rw [h'.length_eq.2]; omega)]

end Closes

end FurtherTheory
