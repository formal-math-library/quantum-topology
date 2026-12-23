import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Option

/-!
# Pushforward of finitely supported functions along a partial map

A partial map `φ` from `α` to `β`, a map to `Option β`, pushes a finitely supported function on
`α` forward to one on `β`: the value at `b` is the sum of the values at the points that `φ`
sends to `b`, and the values at the points where `φ` is not defined are dropped.

* `Finsupp.mapPartial φ z`: the pushforward.
* `Finsupp.mapPartial_some`, `Finsupp.mapPartial_bind`: it is functorial in the partial map.
* `Finsupp.mapPartial_apply_congr`: its value at `b` depends only on the values at the points
  that `φ` sends to `b`.
* `Finsupp.mapPartial_apply_of_unique`: its value at a point with exactly one preimage.
-/

namespace Finsupp

variable {α β γ M : Type*} [AddCommMonoid M]

/-- The pushforward of a finitely supported function along a partial map `φ`: its value at `b`
is the sum of the values at the points that `φ` sends to `b`. -/
noncomputable def mapPartial (φ : α → Option β) (z : α →₀ M) : β →₀ M :=
  (mapDomain φ z).some

/-- The pushforward along a partial map of the zero function is zero. -/
theorem mapPartial_zero (φ : α → Option β) : mapPartial φ (0 : α →₀ M) = 0 := by
  rw [mapPartial, mapDomain_zero, some_zero]

/-- The pushforward along a partial map is additive. -/
theorem mapPartial_add (φ : α → Option β) (z z' : α →₀ M) :
    mapPartial φ (z + z') = mapPartial φ z + mapPartial φ z' := by
  rw [mapPartial, mapDomain_add, some_add]
  rfl

/-- The pushforward of a function supported at a point where the partial map is defined. -/
theorem mapPartial_single_of_eq_some {φ : α → Option β} {a : α} {b : β} (h : φ a = Option.some b)
    (m : M) : mapPartial φ (single a m) = single b m := by
  rw [mapPartial, mapDomain_single, h, some_single_some]

/-- The pushforward of a function supported at a point where the partial map is not defined
is zero. -/
theorem mapPartial_single_of_eq_none {φ : α → Option β} {a : α} (h : φ a = none) (m : M) :
    mapPartial φ (single a m) = 0 := by
  rw [mapPartial, mapDomain_single, h, some_single_none]

/-- The pushforward along the partial map that is defined everywhere and is the identity. -/
theorem mapPartial_some (z : α →₀ M) : mapPartial Option.some z = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact mapPartial_zero _
  | add f g hf hg => rw [mapPartial_add, hf, hg]
  | single a m => exact mapPartial_single_of_eq_some rfl m

/-- The pushforward along a composite of partial maps is the composite of the pushforwards. -/
theorem mapPartial_bind (φ : α → Option β) (ψ : β → Option γ) (z : α →₀ M) :
    mapPartial (fun a => (φ a).bind ψ) z = mapPartial ψ (mapPartial φ z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [mapPartial_zero, mapPartial_zero, mapPartial_zero]
  | add f g hf hg => rw [mapPartial_add, mapPartial_add, mapPartial_add, hf, hg]
  | single a m =>
    cases h : φ a with
    | none =>
      rw [mapPartial_single_of_eq_none h, mapPartial_zero,
        mapPartial_single_of_eq_none (by rw [h]; rfl)]
    | some b =>
      rw [mapPartial_single_of_eq_some h]
      cases h' : ψ b with
      | none =>
        rw [mapPartial_single_of_eq_none h', mapPartial_single_of_eq_none (by rw [h]; exact h')]
      | some c =>
        rw [mapPartial_single_of_eq_some h', mapPartial_single_of_eq_some (by rw [h]; exact h')]

/-- The pushforward along a total map, seen as a partial map, is the pushforward. -/
theorem mapPartial_some_comp (r : α → β) (z : α →₀ M) :
    mapPartial (fun a => Option.some (r a)) z = mapDomain r z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [mapPartial_zero, mapDomain_zero]
  | add f g hf hg => rw [mapPartial_add, mapDomain_add, hf, hg]
  | single a m =>
    rw [mapPartial_single_of_eq_some (φ := fun a => Option.some (r a)) rfl, mapDomain_single]

/-- The value at `b` of the pushforward of a function that vanishes at the points sent to
`b` is zero. -/
theorem mapPartial_apply_eq_zero (φ : α → Option β) (b : β) (z : α →₀ M)
    (h : ∀ a, φ a = Option.some b → z a = 0) : mapPartial φ z b = 0 := by
  rw [mapPartial, some_apply, mapDomain, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : φ a = Option.some b
  · rw [h a ha, single_zero]
    rfl
  · exact single_eq_of_ne' ha

/-- The value at `b` of the pushforward along a partial map depends only on the values at the
points sent to `b`. -/
theorem mapPartial_apply_congr (φ : α → Option β) (b : β) (z z' : α →₀ M)
    (h : ∀ a, φ a = Option.some b → z a = z' a) : mapPartial φ z b = mapPartial φ z' b := by
  classical
  have key : ∀ w : α →₀ M, mapPartial φ w b =
      mapPartial φ (w.filter fun a => φ a = Option.some b) b := by
    intro w
    conv_lhs => rw [← filter_add_filter_not w (fun a => φ a = Option.some b)]
    rw [mapPartial_add, add_apply,
      mapPartial_apply_eq_zero φ b (w.filter fun a => ¬ φ a = Option.some b), add_zero]
    intro a ha
    exact filter_apply_neg (fun a => ¬ φ a = Option.some b) w (not_not.2 ha)
  rw [key z, key z']
  congr 2
  ext a
  by_cases ha : φ a = Option.some b
  · rw [filter_apply_pos (fun a => φ a = Option.some b) z ha,
      filter_apply_pos (fun a => φ a = Option.some b) z' ha, h a ha]
  · rw [filter_apply_neg (fun a => φ a = Option.some b) z ha,
      filter_apply_neg (fun a => φ a = Option.some b) z' ha]

/-- The value of the pushforward at a point `b` with exactly one preimage `a` is the value
at `a`. -/
theorem mapPartial_apply_of_unique (φ : α → Option β) {a : α} {b : β} (ha : φ a = Option.some b)
    (hu : ∀ a', φ a' = Option.some b → a' = a) (z : α →₀ M) : mapPartial φ z b = z a := by
  classical
  rw [mapPartial_apply_congr φ b z (single a (z a)) fun a' ha' => by
    rw [hu a' ha', single_eq_same], mapPartial_single_of_eq_some ha, single_eq_same]

end Finsupp
