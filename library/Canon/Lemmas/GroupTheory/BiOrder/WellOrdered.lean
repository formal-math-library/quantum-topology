/-
Well-ordered subsets of bi-ordered groups.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Set.MulAntidiagonal
import Mathlib.Order.WellFoundedSet

/-!
# Well-ordered subsets of a bi-ordered monoid

Mathlib proves these facts for commutative ordered monoids. Here the multiplication need not
commute: products of two well-ordered sets are well ordered with finite fibres, and a well-ordered
set of elements above `1` generates a well-ordered submonoid.
-/

open Set
open scoped Pointwise

namespace Group.BiOrder

variable {M : Type*}

section Preorder

variable [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The product of two well-ordered sets of a bi-ordered monoid is well ordered. -/
theorem isPWO_mul {s t : Set M} (hs : s.IsPWO) (ht : t.IsPWO) : (s * t).IsPWO := by
  rw [← image_mul_prod]
  exact (hs.prod ht).image_of_monotone fun a b h => mul_le_mul' h.1 h.2

/-- A well-ordered set of elements at least `1` generates a well-ordered submonoid. -/
theorem isPWO_submonoid_closure {s : Set M} (hs : s.IsPWO) (h1 : ∀ x ∈ s, 1 ≤ x) :
    (Submonoid.closure s : Set M).IsPWO := by
  rw [Submonoid.closure_eq_image_prod]
  exact (hs.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)).image_of_monotone_on
    fun l₁ _ l₂ hl₂ h => h.prod_le_prod' fun x hx => h1 x (hl₂ x hx)

end Preorder

variable [CancelMonoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- An element is a product from two well-ordered sets in finitely many ways. -/
theorem finite_mulAntidiagonal {s t : Set M} (hs : s.IsPWO) (ht : t.IsPWO) (a : M) :
    (s.mulAntidiagonal t a).Finite := by
  by_contra h
  have hinf : (s.mulAntidiagonal t a).Infinite := h
  let f : ℕ → M × M := fun n => hinf.natEmbedding _ n
  have hf : ∀ n, (f n).1 ∈ s ∧ (f n).2 ∈ t ∧ (f n).1 * (f n).2 = a :=
    fun n => (hinf.natEmbedding _ n).2
  obtain ⟨g, hg⟩ := isPWO_iff_exists_monotone_subseq.mp (hs.prod ht) f
    fun n => ⟨(hf n).1, (hf n).2.1⟩
  have hle : f (g 0) ≤ f (g 1) := hg (Nat.zero_le 1)
  have h₁ : (f (g 0)).1 = (f (g 1)).1 := hle.1.eq_of_not_lt fun hlt =>
    ((mul_lt_mul_left hlt _).trans_le (mul_le_mul_right hle.2 _)).ne
      ((hf (g 0)).2.2.trans (hf (g 1)).2.2.symm)
  have h₂ : (f (g 0)).2 = (f (g 1)).2 := by
    refine mul_left_cancel (a := (f (g 0)).1) ?_
    rw [(hf (g 0)).2.2, h₁, (hf (g 1)).2.2]
  exact zero_ne_one (g.injective ((hinf.natEmbedding _).injective (Subtype.ext (Prod.ext h₁ h₂))))

end Group.BiOrder
