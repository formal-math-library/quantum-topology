import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Lattice
import Mathlib.Order.CompleteLattice.Basic

/-!
# An operation on sets that commutes with countable unions and not with all unions

On the sets of points of the real line with one point `∗` added there is a commutative monoid
operation with `{∗}` as unit: `∗` acts as a unit on the other set, and two sets that are both
uncountable give every real point in addition.  It is monotone and commutes with countable
unions in each variable.  It does not commute with all unions: the countable sets of real points
are sent to the empty set by the operation with the set of all real points, their union is not.

## Main results

* `FoundationalLemmas.TensorPresentable.Countability`: the ordered commutative monoid.
* `FoundationalLemmas.TensorPresentable.Countability.isLUB_add_of_countable`: it commutes with
  countable least upper bounds.
* `FoundationalLemmas.TensorPresentable.Countability.add_reals_eq_empty`,
  `FoundationalLemmas.TensorPresentable.Countability.reals_add_reals_nonempty`: and not with all.
-/

open Set

noncomputable section

namespace FoundationalLemmas.TensorPresentable

/-- Sets of points of the real line with one point added. -/
def Countability : Type := Set (Option ℝ)

namespace Countability

/-- The underlying set of points. -/
def points (a : Countability) : Set (Option ℝ) := a

/-- A set of points as an element. -/
def of (s : Set (Option ℝ)) : Countability := s

@[simp]
theorem points_of (s : Set (Option ℝ)) : (of s).points = s := rfl

/-- The inclusion of sets. -/
instance : CompleteLattice Countability := inferInstanceAs (CompleteLattice (Set (Option ℝ)))

theorem le_iff {a b : Countability} : a ≤ b ↔ a.points ⊆ b.points := Iff.rfl

@[ext]
theorem ext {a b : Countability} (h : ∀ x, x ∈ a.points ↔ x ∈ b.points) : a = b := Set.ext h

/-- The points other than the added one. -/
def reals : Countability := of {x | x ≠ none}

/-- There are uncountably many real points. -/
theorem not_countable_reals : ¬ reals.points.Countable := fun h =>
  Cardinal.not_countable_real ((h.preimage (Option.some_injective ℝ)).mono fun r _ =>
    Option.some_ne_none r)

/-- The operation: the added point is a unit, and two uncountable sets give all real points. -/
instance : Add Countability :=
  ⟨fun a b => of {x | (none ∈ a.points ∧ x ∈ b.points) ∨ (none ∈ b.points ∧ x ∈ a.points) ∨
    (¬ a.points.Countable ∧ ¬ b.points.Countable ∧ x ≠ none)}⟩

theorem mem_add {a b : Countability} {x : Option ℝ} :
    x ∈ (a + b).points ↔ (none ∈ a.points ∧ x ∈ b.points) ∨ (none ∈ b.points ∧ x ∈ a.points) ∨
      (¬ a.points.Countable ∧ ¬ b.points.Countable ∧ x ≠ none) := Iff.rfl

theorem none_mem_add {a b : Countability} :
    none ∈ (a + b).points ↔ none ∈ a.points ∧ none ∈ b.points := by
  rw [mem_add]
  tauto

theorem not_countable_add {a b : Countability} :
    ¬ (a + b).points.Countable ↔ (none ∈ a.points ∧ ¬ b.points.Countable) ∨
      (none ∈ b.points ∧ ¬ a.points.Countable) ∨
        (¬ a.points.Countable ∧ ¬ b.points.Countable) := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    obtain ⟨h₁, h₂, h₃⟩ := h'
    refine h (Set.Countable.mono (s₂ := {x | none ∈ a.points ∧ x ∈ b.points} ∪
      {x | none ∈ b.points ∧ x ∈ a.points}) ?_ (Set.Countable.union ?_ ?_))
    · rintro x (hx | hx | ⟨ha, hb, -⟩)
      exacts [Or.inl hx, Or.inr hx, absurd (h₃ ha) hb]
    · by_cases ha : none ∈ a.points
      · exact (h₁ ha).mono fun x hx => hx.2
      · exact countable_empty.mono fun x hx => (ha hx.1).elim
    · by_cases hb : none ∈ b.points
      · exact (h₂ hb).mono fun x hx => hx.2
      · exact countable_empty.mono fun x hx => (hb hx.1).elim
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩) hc
    · exact hb (hc.mono fun x hx => Or.inl ⟨ha, hx⟩)
    · exact ha (hc.mono fun x hx => Or.inr (Or.inl ⟨hb, hx⟩))
    · exact not_countable_reals (hc.mono fun x hx => Or.inr (Or.inr ⟨ha, hb, hx⟩))

/-- The unit is the added point alone. -/
instance : Zero Countability := ⟨of {none}⟩

theorem mem_zero {x : Option ℝ} : x ∈ (0 : Countability).points ↔ x = none := Iff.rfl

theorem countable_zero : (0 : Countability).points.Countable := countable_singleton _

protected theorem add_comm (a b : Countability) : a + b = b + a := by
  ext x
  simp only [mem_add]
  tauto

protected theorem add_assoc (a b c : Countability) : a + b + c = a + (b + c) := by
  ext x
  rw [mem_add (a := a + b), mem_add (a := a) (b := b + c), none_mem_add, none_mem_add,
    not_countable_add, not_countable_add, mem_add, mem_add]
  grind

protected theorem zero_add (a : Countability) : 0 + a = a := by
  ext x
  rw [mem_add, mem_zero, mem_zero]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, rfl⟩ | ⟨h, -⟩)
    exacts [h, h, absurd countable_zero h]
  · exact fun h => Or.inl ⟨rfl, h⟩

/-- The commutative monoid. -/
instance : AddCommMonoid Countability where
  add_assoc := Countability.add_assoc
  zero_add := Countability.zero_add
  add_zero a := (Countability.add_comm a 0).trans (Countability.zero_add a)
  add_comm := Countability.add_comm
  nsmul := nsmulRec

/-- The operation is monotone. -/
instance : IsOrderedAddMonoid Countability where
  add_le_add_left a b h c := le_iff.2 fun x hx => by
    rw [mem_add] at hx ⊢
    rcases hx with ⟨ha, hc⟩ | ⟨hc, ha⟩ | ⟨ha, hc, hx⟩
    exacts [Or.inl ⟨h ha, hc⟩, Or.inr (Or.inl ⟨hc, h ha⟩),
      Or.inr (Or.inr ⟨fun hb => ha (hb.mono h), hc, hx⟩)]

/-- A least upper bound is the union. -/
theorem points_eq_iUnion {ι : Type*} {f : ι → Countability} {x : Countability}
    (h : IsLUB (Set.range f) x) : x.points = ⋃ k, (f k).points :=
  Set.Subset.antisymm
    (h.2 (show of (⋃ k, (f k).points) ∈ upperBounds (Set.range f) by
      rintro _ ⟨k, rfl⟩
      exact le_iff.2 (Set.subset_iUnion (fun k => (f k).points) k)))
    (Set.iUnion_subset fun k => le_iff.1 (h.1 ⟨k, rfl⟩))

/-- The operation with a fixed element commutes with countable least upper bounds, the empty one
included. -/
theorem isLUB_add_of_countable {ι : Type*} [Countable ι] {f : ι → Countability}
    {x : Countability} (h : IsLUB (Set.range f) x) (a : Countability) :
    IsLUB (Set.range fun k => f k + a) (x + a) := by
  refine ⟨?_, fun b hb => le_iff.2 fun y hy => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact add_le_add_left (h.1 ⟨k, rfl⟩) a
  · have hb' : ∀ k, (f k + a).points ⊆ b.points := fun k => le_iff.1 (hb ⟨k, rfl⟩)
    have hx := points_eq_iUnion h
    rw [mem_add] at hy
    rcases hy with ⟨hn, hy⟩ | ⟨hn, hy⟩ | ⟨hc, ha, hy⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hx ▸ hn)
      exact hb' k (Or.inl ⟨hk, hy⟩)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hx ▸ hy)
      exact hb' k (Or.inr (Or.inl ⟨hn, hk⟩))
    · obtain ⟨k, hk⟩ : ∃ k, ¬ (f k).points.Countable := by
        by_contra! h'
        exact hc (hx ▸ countable_iUnion h')
      exact hb' k (Or.inr (Or.inr ⟨hk, ha, hy⟩))

/-- A countable set of real points and the set of all of them give the empty set. -/
theorem add_reals_eq_empty {a : Countability} (ha : a.points.Countable)
    (hn : none ∉ a.points) : (a + reals).points = ∅ := by
  ext x
  simp [mem_add, ha, hn, reals]

/-- The real points with themselves give something. -/
theorem reals_add_reals_nonempty : some (0 : ℝ) ∈ (reals + reals).points :=
  Or.inr (Or.inr ⟨not_countable_reals, not_countable_reals, Option.some_ne_none 0⟩)

end Countability

end FoundationalLemmas.TensorPresentable
