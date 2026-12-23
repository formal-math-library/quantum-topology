/-
The functional of insides with the twists of all four groups absorbed.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.GroupTwist

/-!
# Absorbed functionals

An outside absorbs twists if every group has the twist of one of the two entering groups `A`,
`B`.  Then the value against it, summed with the twists at `A` and `B` and corrected by `z / a`,
is a functional that takes one value on the twists of a code at all four groups.  So invariance
of this functional and of its twist under a turn of the disc passes from a code to its twists and
back, and to linear combinations.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.Absorbs`: outsides with groups joined by strands of two.
* `LinkPoly.Mutation.MarkedCode.absorbed`: the functional.
* `LinkPoly.Mutation.MarkedCode.TurnFixed`: invariance under a turn.

## Main statements

* `LinkPoly.Mutation.MarkedCode.absorbed_groupTwist`: one value at all groups.
* `LinkPoly.Mutation.MarkedCode.turnFixed_groupTwist_iff`: invariance passes to twists and back.
* `LinkPoly.Mutation.MarkedCode.value_eq_of_turnFixed`: invariance of the functional gives that of
  the value for codes with symmetric twists.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {R : Type*} [CommRing R] (a : Rˣ) (z δ : R) (T : MarkedCode 8) (A B : Fin 4)

/-- The outside `T` absorbs twists into those of the groups `A` and `B`. -/
structure Absorbs : Prop where
  /-- The two marks of a group have one direction. -/
  group : ∀ k, T.dir (groupMark k + 1) = T.dir (groupMark k)
  /-- Twists act on outsides. -/
  adjointable : ∀ k ov, IsAdjointable a z δ T.dir fun X => X.groupTwist k ov
  /-- The twist of every group is that of one of the two. -/
  slide : ∀ k, ∃ e, (e = A ∨ e = B) ∧ ∀ X : MarkedCode 8, X.dir = T.dir →
    value a z δ (X.groupTwist k false) T = value a z δ (X.groupTwist e false) T

/-- The value against `T` with the twists at `A` and `B` absorbed. -/
noncomputable def absorbed (X : MarkedCode 8) : R :=
  value a z δ (X.groupTwist A false) T + value a z δ (X.groupTwist B false) T -
    ((a⁻¹ : Rˣ) : R) * z * value a z δ X T

/-- The absorbed functional of a code and of its twist at `A` do not change under `τ`. -/
def TurnFixed (τ : MarkedCode 8 → MarkedCode 8) (X : MarkedCode 8) : Prop :=
  absorbed a z δ T A B (τ X) = absorbed a z δ T A B X ∧
    absorbed a z δ T A B (τ (X.groupTwist A false)) = absorbed a z δ T A B (X.groupTwist A false)

variable {a z δ T A B} {X Y Z : MarkedCode 8} {τ : MarkedCode 8 → MarkedCode 8}
variable (hT : Absorbs a z δ T A B)
include hT

/-- The absorbed functional is linear. -/
theorem absorbed_comb {c c' : R} (hX : X.dir = T.dir) (hY : Y.dir = T.dir) (hZ : Z.dir = T.dir)
    (e : ∀ U, value a z δ X U = c * value a z δ Y U + c' * value a z δ Z U) :
    absorbed a z δ T A B X = c * absorbed a z δ T A B Y + c' * absorbed a z δ T A B Z := by
  have h1 := (hT.adjointable A false).value_comb hX hY hZ e T
  have h2 := (hT.adjointable B false).value_comb hX hY hZ e T
  unfold absorbed
  rw [h1, h2, e T]
  ring

/-- Equal functionals have one absorbed value. -/
theorem absorbed_congr (hX : X.dir = T.dir) (hY : Y.dir = T.dir)
    (e : ∀ U, value a z δ X U = value a z δ Y U) :
    absorbed a z δ T A B X = absorbed a z δ T A B Y := by
  unfold absorbed
  rw [(hT.adjointable A false).value_congr hX hY e T, (hT.adjointable B false).value_congr hX hY e T,
    e T]

/-- **One value at all four groups.** -/
theorem absorbed_groupTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hX : X.dir = T.dir) (k : Fin 4) :
    absorbed a z δ T A B (X.groupTwist k false) =
      absorbed a z δ T A B (X.groupTwist A false) := by
  have hd : ∀ g, (X.groupTwist g false).dir = T.dir := fun g => (dir_groupTwist X g false).trans hX
  have comm : ∀ g g', value a z δ ((X.groupTwist g false).groupTwist g' false) T =
      value a z δ ((X.groupTwist g' false).groupTwist g false) T := fun g g' =>
    value_groupTwist_comm hδ hT.group hX g g' false T
  have quad : ∀ g, value a z δ ((X.groupTwist g false).groupTwist g false) T =
      (((a ^ 2)⁻¹ : Rˣ) : R) * value a z δ X T +
        ((a⁻¹ : Rˣ) : R) * z * value a z δ (X.groupTwist g false) T := fun g =>
    value_groupTwist_twice hδ hT.group hX g T
  obtain ⟨e, he, hs⟩ := hT.slide k
  unfold absorbed
  rw [comm k A, comm k B, hs _ (hd A), hs _ (hd B), hs X hX]
  rcases he with he | he <;> subst e
  · rw [comm B A]
  · rw [quad A, quad B]
    ring

/-- The twist at `A` of a twist at any group. -/
theorem absorbed_groupTwist_groupTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hX : X.dir = T.dir)
    (k : Fin 4) :
    absorbed a z δ T A B ((X.groupTwist k false).groupTwist A false) =
      (((a ^ 2)⁻¹ : Rˣ) : R) * absorbed a z δ T A B X +
        ((a⁻¹ : Rˣ) : R) * z * absorbed a z δ T A B (X.groupTwist A false) := by
  have hd : ∀ g, (X.groupTwist g false).dir = T.dir := fun g => (dir_groupTwist X g false).trans hX
  have hdd : ∀ g g', ((X.groupTwist g false).groupTwist g' false).dir = T.dir := fun g g' =>
    (dir_groupTwist _ g' false).trans (hd g)
  rw [absorbed_congr hT (hdd k A) (hdd A k) (value_groupTwist_comm hδ hT.group hX k A false),
    absorbed_groupTwist hT hδ (hd A) k]
  exact absorbed_comb hT (hdd A A) hX (hd A) (value_groupTwist_twice hδ hT.group hX A)

/-- Invariance passes to linear combinations. -/
theorem turnFixed_comb (hτ : IsAdjointable a z δ T.dir τ) {c c' : R}
    (hX : X.dir = T.dir) (hY : Y.dir = T.dir) (hZ : Z.dir = T.dir)
    (e : ∀ U, value a z δ X U = c * value a z δ Y U + c' * value a z δ Z U)
    (hy : TurnFixed a z δ T A B τ Y) (hz : TurnFixed a z δ T A B τ Z) :
    TurnFixed a z δ T A B τ X := by
  have hA := hT.adjointable A false
  refine ⟨?_, ?_⟩
  · rw [absorbed_comb hT hX hY hZ e, absorbed_comb hT (hτ.dir_eq _ hX) (hτ.dir_eq _ hY)
      (hτ.dir_eq _ hZ) (hτ.value_comb hX hY hZ e), hy.1, hz.1]
  · have e' := hA.value_comb hX hY hZ e
    rw [absorbed_comb hT (hA.dir_eq _ hX) (hA.dir_eq _ hY) (hA.dir_eq _ hZ) e',
      absorbed_comb hT (hτ.dir_eq _ (hA.dir_eq _ hX)) (hτ.dir_eq _ (hA.dir_eq _ hY))
        (hτ.dir_eq _ (hA.dir_eq _ hZ))
        (hτ.value_comb (hA.dir_eq _ hX) (hA.dir_eq _ hY) (hA.dir_eq _ hZ) e'), hy.2, hz.2]

/-- Invariance passes to equal functionals. -/
theorem turnFixed_congr (hτ : IsAdjointable a z δ T.dir τ) (hX : X.dir = T.dir)
    (hY : Y.dir = T.dir) (e : ∀ U, value a z δ X U = value a z δ Y U)
    (hy : TurnFixed a z δ T A B τ Y) : TurnFixed a z δ T A B τ X :=
  turnFixed_comb hT hτ (c := 1) (c' := 0) hX hY hY
    (fun U => by rw [e, one_mul, zero_mul, add_zero]) hy hy

/-- The turned twist at any group is the twist at `A` of the turned code. -/
theorem absorbed_turned_groupTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hτ : IsAdjointable a z δ T.dir τ)
    (hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((τ W).groupTwist k ov) U = value a z δ (τ (W.groupTwist j ov)) U)
    (hX : X.dir = T.dir) (j : Fin 4) :
    absorbed a z δ T A B (τ (X.groupTwist j false)) =
      absorbed a z δ T A B ((τ X).groupTwist A false) := by
  obtain ⟨k, hk⟩ := hcomm j
  rw [← absorbed_groupTwist hT hδ (hτ.dir_eq X hX) k]
  exact (absorbed_congr hT ((dir_groupTwist _ k false).trans (hτ.dir_eq X hX))
    (hτ.dir_eq _ ((dir_groupTwist X j false).trans hX)) (hk X hX false)).symm

/-- **Invariance passes to positive twists.** -/
theorem turnFixed_groupTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hτ : IsAdjointable a z δ T.dir τ)
    (hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((τ W).groupTwist k ov) U = value a z δ (τ (W.groupTwist j ov)) U)
    (hX : X.dir = T.dir) (j : Fin 4) (h : TurnFixed a z δ T A B τ X) :
    TurnFixed a z δ T A B τ (X.groupTwist j false) := by
  have hXj : (X.groupTwist j false).dir = T.dir := (dir_groupTwist X j false).trans hX
  have hτX := hτ.dir_eq X hX
  have key : absorbed a z δ T A B ((τ X).groupTwist A false) =
      absorbed a z δ T A B (X.groupTwist A false) :=
    (absorbed_turned_groupTwist hT hδ hτ hcomm hX A).symm.trans h.2
  refine ⟨?_, ?_⟩
  · rw [absorbed_turned_groupTwist hT hδ hτ hcomm hX j, key, absorbed_groupTwist hT hδ hX j]
  · rw [absorbed_turned_groupTwist hT hδ hτ hcomm hXj A,
      absorbed_groupTwist_groupTwist hT hδ hX j]
    obtain ⟨k, hk⟩ := hcomm j
    have hkd : ((τ X).groupTwist k false).dir = T.dir := (dir_groupTwist _ k false).trans hτX
    rw [← absorbed_congr hT ((dir_groupTwist _ A false).trans hkd)
        ((dir_groupTwist _ A false).trans (hτ.dir_eq _ hXj))
        ((hT.adjointable A false).value_congr hkd (hτ.dir_eq _ hXj) (hk X hX false)),
      absorbed_groupTwist_groupTwist hT hδ hτX k, h.1, key]

/-- **Invariance passes to twists and back.** -/
theorem turnFixed_groupTwist_iff (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hτ : IsAdjointable a z δ T.dir τ)
    (hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((τ W).groupTwist k ov) U = value a z δ (τ (W.groupTwist j ov)) U)
    (hX : X.dir = T.dir) (j : Fin 4) (ov : Bool) :
    TurnFixed a z δ T A B τ (X.groupTwist j ov) ↔ TurnFixed a z δ T A B τ X := by
  have both : ∀ W : MarkedCode 8, W.dir = T.dir → ∀ b,
      TurnFixed a z δ T A B τ W → TurnFixed a z δ T A B τ (W.groupTwist j b) := by
    intro W hW b hw
    have hp := turnFixed_groupTwist hT hδ hτ hcomm hW j hw
    cases b
    · exact hp
    · exact turnFixed_comb hT hτ ((dir_groupTwist W j true).trans hW)
        ((dir_groupTwist W j false).trans hW) hW (value_groupTwist_true hδ hT.group hW j) hp hw
  refine ⟨fun h => ?_, both X hX ov⟩
  have hd := (dir_groupTwist X j ov).trans hX
  exact turnFixed_congr hT hτ hX ((dir_groupTwist _ j (!ov)).trans hd)
    (fun U => (value_groupTwist_cancel hδ hT.group hX j ov U).symm) (both _ hd (!ov) h)

/-- The absorbed functional gives back the value on codes with one twist at `A` and `B`. -/
theorem absorbed_of_symmetric (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hX : X.dir = T.dir)
    (h1 : value a z δ (X.groupTwist B false) T = value a z δ (X.groupTwist A false) T)
    (h2 : value a z δ ((X.groupTwist A false).groupTwist B false) T =
      value a z δ ((X.groupTwist A false).groupTwist A false) T) :
    ((a⁻¹ : Rˣ) : R) * z * absorbed a z δ T A B X -
        2 * absorbed a z δ T A B (X.groupTwist A false) =
      -((((a ^ 2)⁻¹ : Rˣ) : R) * (z ^ 2 + 4) * value a z δ X T) := by
  have h3 : (((a ^ 2)⁻¹ : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, pow_two, mul_inv]
  unfold absorbed
  rw [h2, h1, value_groupTwist_twice hδ hT.group hX A T, h3]
  ring

/-- **The value does not change under the turn** for a fixed code `X` and a code `Y` that acts as
its turn, both with one twist at `A` and `B`. -/
theorem value_eq_of_turnFixed [IsDomain R] (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hz : z ^ 2 + 4 ≠ 0) (hτ : IsAdjointable a z δ T.dir τ)
    (hX : X.dir = T.dir) (hY : Y.dir = T.dir) (hfix : TurnFixed a z δ T A B τ X)
    (hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((τ W).groupTwist k ov) U = value a z δ (τ (W.groupTwist j ov)) U)
    (hYX : ∀ U, value a z δ Y U = value a z δ (τ X) U)
    (hX₁ : value a z δ (X.groupTwist B false) T = value a z δ (X.groupTwist A false) T)
    (hX₂ : value a z δ ((X.groupTwist A false).groupTwist B false) T =
      value a z δ ((X.groupTwist A false).groupTwist A false) T)
    (hY₁ : value a z δ (Y.groupTwist B false) T = value a z δ (Y.groupTwist A false) T)
    (hY₂ : value a z δ ((Y.groupTwist A false).groupTwist B false) T =
      value a z δ ((Y.groupTwist A false).groupTwist A false) T) :
    value a z δ Y T = value a z δ X T := by
  have hτX := hτ.dir_eq X hX
  have eX := absorbed_of_symmetric hT hδ hX hX₁ hX₂
  have eY := absorbed_of_symmetric hT hδ hY hY₁ hY₂
  have e1 : absorbed a z δ T A B Y = absorbed a z δ T A B X :=
    (absorbed_congr hT hY hτX hYX).trans hfix.1
  have e2 : absorbed a z δ T A B (Y.groupTwist A false) =
      absorbed a z δ T A B (X.groupTwist A false) := by
    rw [absorbed_congr hT ((dir_groupTwist Y A false).trans hY)
      ((dir_groupTwist _ A false).trans hτX) ((hT.adjointable A false).value_congr hY hτX hYX),
      ← absorbed_turned_groupTwist hT hδ hτ hcomm hX A]
    exact hfix.2
  rw [e1, e2, eX] at eY
  have h : (((a ^ 2)⁻¹ : Rˣ) : R) * (z ^ 2 + 4) ≠ 0 := mul_ne_zero (Units.ne_zero _) hz
  exact (mul_left_cancel₀ h (neg_injective eY)).symm

end MarkedCode

end Mutation

end LinkPoly
