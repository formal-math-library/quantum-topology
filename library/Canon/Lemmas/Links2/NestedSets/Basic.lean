import Canon.Published2.NestedSets.Basic
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Examples of nested families of sets

* The half-lines of the integers form a nested family under translations.
* The subsets with one element of a set, and their complements, form a nested family under every
  action.

## Main definitions

* `Published2.NestedSets.halfLines`: the half-lines of the integers.
* `Published2.NestedSets.points X`: the subsets of `X` with one element, and their complements.
-/

open Set
open scoped Pointwise

namespace Published2.NestedSets

variable {X G : Type*} [Group G] [MulAction G X]

/-- Two sets are nested exactly if one of the first set and its complement is contained in one of
the second set and its complement. -/
theorem isNested_iff_subset (A B : Set X) :
    IsNested A B ↔ A ⊆ B ∨ A ⊆ Bᶜ ∨ Aᶜ ⊆ B ∨ Aᶜ ⊆ Bᶜ := by
  have h : (A ∪ B)ᶜ = ∅ ↔ Aᶜ ⊆ B := by
    rw [compl_union, ← sdiff_eq, sdiff_eq_empty]
  rw [IsNested, sdiff_eq_empty, sdiff_eq_empty, h, compl_subset_compl, ← disjoint_iff_inter_eq_empty,
    ← subset_compl_iff_disjoint_right]
  tauto

/-- The family of the translates of a set and their complements is invariant. -/
theorem smul_mem_translates {A B : Set X} (g : G)
    (h : B ∈ translates G A) : g • B ∈ translates G A := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨g * k, Or.inl (mul_smul g k A).symm⟩
  · exact ⟨g * k, Or.inr (by rw [smul_set_compl, mul_smul])⟩

/-- The family of the translates of a set and their complements is closed under complements. -/
theorem compl_mem_translates {A B : Set X}
    (h : B ∈ translates G A) : Bᶜ ∈ translates G A := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, Or.inr rfl⟩
  · exact ⟨k, Or.inl (compl_compl _)⟩

/-- An invariant family of nonempty nested sets and their complements is a nested family if only
finitely many members separate any two points. -/
theorem isNestedFamily_of_separating {E : Set (Set X)} (h₀ : ∀ A ∈ E, A.Nonempty)
    (h₁ : ∀ A ∈ E, Aᶜ ∈ E) (h₂ : ∀ (g : G), ∀ A ∈ E, g • A ∈ E)
    (h₃ : ∀ A ∈ E, ∀ B ∈ E, IsNested A B) (h : ∀ x y, {A ∈ E | x ∈ A ∧ y ∉ A}.Finite) :
    IsNestedFamily G E := by
  refine ⟨h₀, h₁, h₂, h₃, fun A hA B hB => ?_⟩
  obtain ⟨x, hx⟩ := h₀ A hA
  obtain ⟨y, hy⟩ := h₀ _ (h₁ B hB)
  exact (h x y).subset fun C hC => ⟨hC.1, hC.2.1 hx, fun k => hy (hC.2.2 k)⟩

/-- The half-lines of the integers: the sets of the integers up to `n`, and their complements. -/
def halfLines : Set (Set ℤ) :=
  {A | ∃ n, A = Iic n ∨ A = Ioi n}

/-- The translate of a half-line. -/
theorem smul_Iic (g : Multiplicative ℤ) (n : ℤ) : g • Iic n = Iic (g.toAdd + n) := by
  ext m
  rw [mem_smul_set_iff_inv_smul_mem]
  change -g.toAdd + m ≤ n ↔ m ≤ g.toAdd + n
  omega

/-- The half-lines are the translates of one of them, with their complements. -/
theorem translates_Iic : translates (Multiplicative ℤ) (Iic (0 : ℤ)) = halfLines := by
  ext A
  simp only [translates, smul_Iic, add_zero, compl_Iic, halfLines]
  exact ⟨fun ⟨g, h⟩ => ⟨g.toAdd, h⟩, fun ⟨n, h⟩ => ⟨Multiplicative.ofAdd n, h⟩⟩

/-- The half-lines of the integers form a nested family under translations. -/
theorem isNestedFamily_halfLines : IsNestedFamily (Multiplicative ℤ) halfLines := by
  refine isNestedFamily_of_separating ?_ ?_ ?_ ?_ fun x y => ?_
  · rintro _ ⟨n, rfl | rfl⟩
    · exact nonempty_Iic
    · exact nonempty_Ioi
  · rw [← translates_Iic]
    exact fun A => compl_mem_translates
  · rw [← translates_Iic]
    exact fun g A => smul_mem_translates g
  · simp only [isNested_iff_subset]
    rintro _ ⟨n, rfl | rfl⟩ _ ⟨k, rfl | rfl⟩ <;> rcases le_total n k with h | h <;>
      simp only [compl_Iic, compl_Ioi, Iic_subset_Iic, Ioi_subset_Ioi_iff, h, true_or, or_true]
  · refine (((finite_Icc (min x y) (max x y)).image Iic).union
      ((finite_Icc (min x y) (max x y)).image Ioi)).subset ?_
    rintro _ ⟨⟨n, rfl | rfl⟩, h₁, h₂⟩
    · exact Or.inl ⟨n, by simp only [mem_Iic, mem_Icc] at *; omega, rfl⟩
    · exact Or.inr ⟨n, by simp only [mem_Ioi, mem_Icc] at *; omega, rfl⟩

/-- The sets with one element, and their complements. -/
def points (X : Type*) : Set (Set X) :=
  {A | ∃ x, A = {x} ∨ A = {x}ᶜ}

/-- The sets with one element and their complements form a nested family, as soon as there are two
points. -/
theorem isNestedFamily_points [Nontrivial X] : IsNestedFamily G (points X) := by
  refine isNestedFamily_of_separating ?_ ?_ ?_ ?_ fun x y => ?_
  · rintro _ ⟨x, rfl | rfl⟩
    · exact singleton_nonempty x
    · exact exists_ne x
  · rintro _ ⟨x, rfl | rfl⟩
    · exact ⟨x, Or.inr rfl⟩
    · exact ⟨x, Or.inl (compl_compl _)⟩
  · rintro g _ ⟨x, rfl | rfl⟩
    · exact ⟨g • x, Or.inl smul_set_singleton⟩
    · exact ⟨g • x, Or.inr (by rw [smul_set_compl, smul_set_singleton])⟩
  · simp only [isNested_iff_subset]
    rintro _ ⟨x, rfl | rfl⟩ _ ⟨y, rfl | rfl⟩ <;> rcases eq_or_ne x y with rfl | h
    all_goals first | (simp; done) | simp [h, h.symm]
  · refine (toFinite {{x}, {y}ᶜ}).subset ?_
    rintro _ ⟨⟨z, rfl | rfl⟩, h₁, h₂⟩
    · exact Or.inl (congrArg singleton (mem_singleton_iff.1 h₁).symm)
    · exact Or.inr (by rw [mem_singleton_iff, mem_singleton_iff.1 (not_not.1 h₂)])

end Published2.NestedSets
