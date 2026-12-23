/-
Twists of the four groups of eight marks, as operations on insides.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistCommute
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnTwist

/-!
# Twists of groups

Eight marks form four groups of two neighbours.  If the two marks of each group have one
direction, twists of different groups commute, opposite twists of a group cancel, two positive
twists satisfy the quadratic relation, and a turn of the disc carries twists of groups to twists
of groups.  An operation on insides with given directions is adjointable if its value against
every outside is the value of the inside against some outside; such operations respect linear
relations between insides as functionals on outsides.

## Main definitions

* `LinkPoly.Mutation.groupMark`, `LinkPoly.Mutation.MarkedCode.groupTwist`: groups and twists.
* `LinkPoly.Mutation.MarkedCode.IsAdjointable`: operations that act on outsides.

## Main statements

* `LinkPoly.Mutation.MarkedCode.value_groupTwist_twice`, `value_groupTwist_comm`,
  `value_turnBy_groupTwist`: the relations between twists of groups.
* `LinkPoly.Mutation.MarkedCode.IsAdjointable.value_comb`: linearity.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

/-- The first mark of a group of two. -/
def groupMark (k : Fin 4) : ZMod 8 :=
  ((2 * (k : ℕ) : ℕ) : ZMod 8)

/-- A group has two marks. -/
theorem groupMark_add_one_ne : ∀ k, groupMark k + 1 ≠ groupMark k := by
  decide

/-- Different groups have no common mark. -/
theorem groupMark_disjoint : ∀ k l, k ≠ l → groupMark k ≠ groupMark l ∧
    groupMark k ≠ groupMark l + 1 ∧ groupMark k + 1 ≠ groupMark l := by
  decide

namespace MarkedCode

/-- The twist at the two marks of a group, if they have one direction. -/
def groupTwist (X : MarkedCode 8) (k : Fin 4) (ov : Bool) : MarkedCode 8 :=
  if h : X.dir (groupMark k + 1) = X.dir (groupMark k) then
    X.twist (groupMark k) ov ⟨groupMark_add_one_ne k, h⟩
  else X

variable {X : MarkedCode 8} {d : ZMod 8 → Bool}

/-- The twist of a group with one direction. -/
theorem groupTwist_eq {k : Fin 4} (ov : Bool) (h : X.CanTwist (groupMark k)) :
    X.groupTwist k ov = X.twist (groupMark k) ov h :=
  dif_pos h.dir_eq

/-- Twists of groups keep the directions. -/
theorem dir_groupTwist (X : MarkedCode 8) (k : Fin 4) (ov : Bool) :
    (X.groupTwist k ov).dir = X.dir := by
  unfold groupTwist
  split_ifs with h
  · exact funext fun q => dir_twist ov ⟨groupMark_add_one_ne k, h⟩ q
  · rfl

/-- A code with the directions of groups can be twisted at every group. -/
theorem canTwist_groupMark (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (hX : X.dir = d)
    (k : Fin 4) : X.CanTwist (groupMark k) :=
  ⟨groupMark_add_one_ne k, by rw [hX]; exact hd k⟩

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- A negative twist by a positive one. -/
theorem value_groupTwist_true (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (hX : X.dir = d) (k : Fin 4)
    (U : MarkedCode 8) :
    value a z δ (X.groupTwist k true) U =
      ((a ^ 2 : Rˣ) : R) * value a z δ (X.groupTwist k false) U +
        -((a : R) * z) * value a z δ X U := by
  have h := canTwist_groupMark hd hX k
  rw [groupTwist_eq true h, groupTwist_eq false h, value_negTwist h hδ U]
  ring

/-- **The quadratic relation at a group.** -/
theorem value_groupTwist_twice (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (hX : X.dir = d) (k : Fin 4)
    (U : MarkedCode 8) :
    value a z δ ((X.groupTwist k false).groupTwist k false) U =
      (((a ^ 2)⁻¹ : Rˣ) : R) * value a z δ X U +
        ((a⁻¹ : Rˣ) : R) * z * value a z δ (X.groupTwist k false) U := by
  have h := canTwist_groupMark hd hX k
  rw [groupTwist_eq false h, groupTwist_eq false (CanTwist.twist false h h)]
  exact value_twist_twist_pos h hδ U

/-- Opposite twists of a group cancel. -/
theorem value_groupTwist_cancel (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (hX : X.dir = d) (k : Fin 4) (ov : Bool)
    (U : MarkedCode 8) :
    value a z δ ((X.groupTwist k ov).groupTwist k (!ov)) U = value a z δ X U := by
  have h := canTwist_groupMark hd hX k
  rw [groupTwist_eq ov h, groupTwist_eq (!ov) (CanTwist.twist ov h h)]
  exact value_twist_twist ov h hδ U

/-- **Twists of groups commute.** -/
theorem value_groupTwist_comm (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (hX : X.dir = d) (k l : Fin 4) (ov : Bool)
    (U : MarkedCode 8) :
    value a z δ ((X.groupTwist k ov).groupTwist l ov) U =
      value a z δ ((X.groupTwist l ov).groupTwist k ov) U := by
  rcases eq_or_ne l k with rfl | hkl
  · rfl
  have hk := canTwist_groupMark hd hX k
  have hl := canTwist_groupMark hd hX l
  rw [groupTwist_eq ov hk, groupTwist_eq ov hl, groupTwist_eq ov (CanTwist.twist ov hk hl),
    groupTwist_eq ov (CanTwist.twist ov hl hk)]
  obtain ⟨h1, h2, h3⟩ := groupMark_disjoint l k hkl
  exact value_twist_comm ov ov hk hl hδ h1 h2 h3 U

/-- **A turn carries twists of groups to twists of groups.** -/
theorem value_turnBy_groupTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (t : Fin 3) (v : Bool) (j : Fin 4) :
    ∃ k, ∀ X : MarkedCode 8, X.dir = d → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((X.turnBy t v).groupTwist k ov) U =
        value a z δ ((X.groupTwist j ov).turnBy t v) U := by
  obtain ⟨k, h0, h1⟩ := exists_group_turnPoint t j
  refine ⟨k, fun X hX ov U => ?_⟩
  have hT := canTwist_groupMark hd hX j
  rw [groupTwist_eq ov hT, groupTwist_eq ov (X.canTwist_turnBy t v hT h0 h1)]
  exact value_turnBy_twist X t v hδ ov hT h0 h1 U

/-- An operation on insides with the directions `d` that keeps them and acts on outsides. -/
structure IsAdjointable (a : Rˣ) (z δ : R) (d : ZMod 8 → Bool)
    (op : MarkedCode 8 → MarkedCode 8) : Prop where
  /-- The directions are kept. -/
  dir_eq : ∀ X, X.dir = d → (op X).dir = d
  /-- The value against an outside is a value against another one. -/
  adjoint : ∀ U, ∃ U', ∀ X, X.dir = d → value a z δ (op X) U = value a z δ X U'

variable {op op' : MarkedCode 8 → MarkedCode 8}

/-- Composites are adjointable. -/
theorem IsAdjointable.comp (h : IsAdjointable a z δ d op) (h' : IsAdjointable a z δ d op') :
    IsAdjointable a z δ d (op ∘ op') := by
  refine ⟨fun Y hY => h.dir_eq _ (h'.dir_eq Y hY), fun U => ?_⟩
  obtain ⟨U₁, h₁⟩ := h.adjoint U
  obtain ⟨U₂, h₂⟩ := h'.adjoint U₁
  exact ⟨U₂, fun Y hY => (h₁ _ (h'.dir_eq Y hY)).trans (h₂ Y hY)⟩

/-- Equal functionals have equal images. -/
theorem IsAdjointable.value_congr (h : IsAdjointable a z δ d op) {Y : MarkedCode 8}
    (hX : X.dir = d) (hY : Y.dir = d) (e : ∀ U, value a z δ X U = value a z δ Y U)
    (U : MarkedCode 8) : value a z δ (op X) U = value a z δ (op Y) U := by
  obtain ⟨U', hU'⟩ := h.adjoint U
  rw [hU' X hX, hU' Y hY, e]

/-- **Adjointable operations are linear.** -/
theorem IsAdjointable.value_comb (h : IsAdjointable a z δ d op) {Y Z : MarkedCode 8} {c c' : R}
    (hX : X.dir = d) (hY : Y.dir = d) (hZ : Z.dir = d)
    (e : ∀ U, value a z δ X U = c * value a z δ Y U + c' * value a z δ Z U) (U : MarkedCode 8) :
    value a z δ (op X) U = c * value a z δ (op Y) U + c' * value a z δ (op Z) U := by
  obtain ⟨U', hU'⟩ := h.adjoint U
  rw [hU' X hX, hU' Y hY, hU' Z hZ, e]

end MarkedCode

end Mutation

end LinkPoly
