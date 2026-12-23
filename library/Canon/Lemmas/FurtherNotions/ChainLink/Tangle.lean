import Canon.Lemmas.FurtherTheory.SphereLinkValue.Clasp
import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedPairs
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCap

/-!
# The tangle of a chain link

Caps side by side, the neighbouring feet of which are linked by two crossings, with full twists on
the first foot of each, are a tangle of a chain of circles with given framings.

## Main definitions and results

* `ChainLink.step`: a cap that is linked with the strand on its right.
* `ChainLink.chain`: the tangle.
* `ChainLink.isCut_chain`, `ChainLink.exists_isCutTangle_chain`: it is cut out of a link.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB FurtherTheory

namespace ChainLink

/-- An upward strand that makes `a` full twists. -/
noncomputable def turn (a : ℤ) : FramedHom [false] [false] :=
  FramedHom.stacking.real (RibbonCat.twistAut false ^ a).hom

/-- A cap whose first foot makes `a` full twists and whose second foot is linked once with the first
of two more strands. -/
noncomputable def step (a : ℤ) : FramedHom (cutWord 2) (cutWord 1) :=
  FramedHom.stacking.comp
    (FramedHom.stacking.tensor (turn a)
      (FramedHom.stacking.tensor linkedStrands (FramedHom.strands [true])))
    (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.strands [false, true]))

/-- The chain of `m + 1` caps, each linked with the next one, whose first feet make the numbers `a`
of full twists. -/
noncomputable def chain : (m : ℕ) → (Fin (m + 1) → ℤ) → FramedHom (cutWord (m + 1)) []
  | 0, a => turnedCap (a 0)
  | m + 1, a => FramedHom.stacking.comp
      (FramedHom.stacking.tensor (step (a 0)) (FramedHom.strands (cutWord m)))
      (chain m fun j => a j.succ)

/-- The strand with `a` full twists is the class of a strand whose framing is turned `a` times. -/
theorem isClassOf_turn (a : ℤ) :
    (turn a).IsClassOf ((FramedTangleB.strands [false]).twistArcs fun _ => a) :=
  FramedHom.stacking.isClassOf_real_twistAut_zpow_twistArcs false a rfl

/-- A twisted strand admits one colour. -/
theorem admits_turn {S : Type*} [Nonempty S] (a : ℤ) {α β : List S} :
    (turn a).Admits α β ↔ ∃ x, α = [x] ∧ β = [x] := by
  refine ((isClassOf_turn a).admits_iff.trans (TangleB.admits_strands_iff [false])).trans ?_
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h
    exact ⟨x, rfl, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- A twisted strand, two linked strands and one more strand admit four colours. -/
theorem admits_lower_step {S : Type*} [Nonempty S] (a : ℤ) {α β : List S} :
    (FramedHom.stacking.tensor (turn a)
      (FramedHom.stacking.tensor linkedStrands (FramedHom.strands [true]))).Admits α β ↔
      α = β ∧ α.length = 4 := by
  rw [FramedHom.stacking.admits_tensor_iff]
  constructor
  · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
    obtain ⟨α₃, α₄, β₃, β₄, rfl, rfl, h₃, h₄⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₂
    obtain ⟨w, rfl, rfl⟩ := (admits_turn a).1 h₁
    obtain ⟨rfl, e₄⟩ := (FramedHom.admits_strands_iff _).1 h₄
    obtain ⟨x, y, rfl, rfl⟩ := admits_linkedStrands.1 h₃
    exact ⟨rfl, by simp [e₄]⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨x, y, z, w, rfl⟩ := List.length_eq_four.1 h
    exact ⟨[x], [y, z, w], [x], [y, z, w], rfl, rfl, (admits_turn a).2 ⟨x, rfl, rfl⟩,
      (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[y, z], [w], [y, z], [w], rfl, rfl,
        admits_linkedStrands.2 ⟨y, z, rfl, rfl⟩, (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩⟩

/-- A cap beside two strands admits the colour of the cap twice and two more colours. -/
theorem admits_upper_step {S : Type*} [Nonempty S] {α β : List S} :
    (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.strands [false, true])).Admits α β ↔
      ∃ x y z, α = [x, x, y, z] ∧ β = [y, z] := by
  have hc : ∀ {α β : List S}, (FramedHom.cap true).Admits α β ↔ ∃ x, α = [x, x] ∧ β = [] :=
    (FramedHom.isClassOf_mk _ _).admits_iff.trans (TangleB.admits_cap_iff true)
  rw [FramedHom.stacking.admits_tensor_iff]
  constructor
  · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
    obtain ⟨x, rfl, rfl⟩ := hc.1 h₁
    obtain ⟨rfl, e⟩ := (FramedHom.admits_strands_iff _).1 h₂
    obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 e
    exact ⟨x, y, z, rfl, rfl⟩
  · rintro ⟨x, y, z, rfl, rfl⟩
    exact ⟨[x, x], [y, z], [], [y, z], rfl, rfl, hc.2 ⟨x, rfl, rfl⟩,
      (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩

/-- A cap that is linked with the next strand admits the colours `x`, `x`, `y`, `z` below and `y`,
`z` above. -/
theorem admits_step {S : Type*} [Nonempty S] (a : ℤ) {α β : List S} :
    (step a).Admits α β ↔ ∃ x y z, α = [x, x, y, z] ∧ β = [y, z] := by
  refine (FramedHom.stacking.admits_comp_iff _ _).trans ?_
  constructor
  · rintro ⟨γ, h₁, h₂⟩
    obtain ⟨rfl, -⟩ := (admits_lower_step a).1 h₁
    exact admits_upper_step.1 h₂
  · rintro ⟨x, y, z, rfl, rfl⟩
    exact ⟨_, (admits_lower_step a).2 ⟨rfl, rfl⟩, admits_upper_step.2 ⟨x, y, z, rfl, rfl⟩⟩

/-- A cap that is linked with the next strand has no closed components. -/
theorem noCircles_step (a : ℤ) : (step a).NoCircles := by
  refine FramedHom.stacking.noCircles_comp_of_mid_unique
    (noCircles_tensor ⟨_, _, isClassOf_turn a⟩
      (noCircles_tensor noCircles_linkedStrands
        ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩))
    (noCircles_tensor ⟨_, FramedTangleB.cap true, FramedHom.isClassOf_mk _ _⟩
      ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩) fun α γ β β' h₁ _ h₂ _ => ?_
  exact ((admits_lower_step a).1 h₁).1.symm.trans ((admits_lower_step a).1 h₂).1

/-- Beside further strands, a cap that is linked with the next strand takes away two equal
colours. -/
theorem admits_step_tensor {S : Type*} [Nonempty S] (a : ℤ) (w : List Bool) {α β : List S} :
    (FramedHom.stacking.tensor (step a) (FramedHom.strands w)).Admits α β ↔
      ∃ x, α = x :: x :: β ∧ β.length = w.length + 2 := by
  rw [FramedHom.stacking.admits_tensor_iff]
  constructor
  · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
    obtain ⟨x, y, z, rfl, rfl⟩ := (admits_step a).1 h₁
    obtain ⟨rfl, e⟩ := (FramedHom.admits_strands_iff _).1 h₂
    exact ⟨x, rfl, by simp [e]⟩
  · rintro ⟨x, rfl, h⟩
    obtain ⟨y, z, γ, rfl⟩ : ∃ y z γ, β = y :: z :: γ := by
      rcases β with _ | ⟨y, _ | ⟨z, γ⟩⟩
      · simp at h
      · simp at h
      · exact ⟨y, z, γ, rfl⟩
    exact ⟨[x, x, y, z], γ, [y, z], γ, rfl, rfl, (admits_step a).2 ⟨x, y, z, rfl, rfl⟩,
      (FramedHom.admits_strands_iff _).2 ⟨rfl, by simpa using h⟩⟩

/-- **The chain has no closed component and joins the ends of each pair.** -/
theorem isCut_chain : ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), IsCut (chain m a)
  | 0, a => noCircles_admits_turnedCap (a 0)
  | m + 1, a => by
    obtain ⟨hn, hA⟩ := isCut_chain m fun j => a j.succ
    refine ⟨FramedHom.stacking.noCircles_comp_of_mid_unique (noCircles_tensor (noCircles_step _)
      ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩) hn fun α γ β β' h₁ _ h₂ _ => ?_,
      (FramedHom.stacking.admits_comp_iff _ _).2 ⟨(endLabels (m + 1)).map fun j => j.val + 1,
        (admits_step_tensor _ _).2 ⟨0, ?_, ?_⟩, ?_⟩⟩
    · obtain ⟨x, rfl, -⟩ := (admits_step_tensor _ _).1 h₁
      obtain ⟨y, e, -⟩ := (admits_step_tensor _ _).1 h₂
      exact (List.cons.inj (List.cons.inj e).2).2
    · simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]
    · exact (congrArg List.length (map_endLabels_eq_pairColours (m + 1) (· + 1))).trans
        (length_pairColours _ _)
    · have h := hA.map (· + 1)
      rw [List.map_map] at h
      exact h

/-- The chain is a tangle of a link with `m + 1` components. -/
theorem exists_isCutTangle_chain (m : ℕ) (a : Fin (m + 1) → ℤ) :
    ∃ L, IsCutTangle (chain m a) L :=
  exists_isCutTangle_of_admits (isCut_chain m a).1 (isCut_chain m a).2

end ChainLink
