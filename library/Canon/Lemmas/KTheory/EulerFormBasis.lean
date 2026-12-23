import Canon.Lemmas.KTheory.EulerForm
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The Euler form from a homogeneous basis of a corner

For idempotents `e` and `e'` of degree `0` of a graded algebra `A` over a field, the Euler form
of the classes of `A e` and `A e'` is the graded dimension of the corner `e A e'`. When the
corner has a finite basis of homogeneous elements `b j` of degrees `deg j`, the component of
degree `n` of the corner has the `b j` with `deg j = n` as a basis, so its dimension is the
number of these.
-/

universe u v

open CategoryTheory GradedModuleCatB

namespace IdemModule

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {J : Type} [Fintype J]

/-- The component of degree `n` of a homogeneous element of degree `m` is the element itself if
`m = n`, and `0` otherwise. -/
theorem decompose_apply_of_mem {x : A} {m : ℤ} (hx : x ∈ 𝒜 m) (n : ℤ) :
    (DirectSum.decompose 𝒜 x n : A) = if m = n then x else 0 := by
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same 𝒜 hx
  · exact DirectSum.decompose_of_mem_ne 𝒜 hx h

/-- If the corner `e A e'` is spanned by homogeneous elements `b j` of degrees `deg j`, its
component of degree `n` is spanned by the `b j` with `deg j = n`. -/
theorem corner_eq_span (e e' : A) (b : J → A) (deg : J → ℤ)
    (hspan : ∀ x, e * x * e' = x ↔ x ∈ Submodule.span k (Set.range b))
    (hdeg : ∀ j, b j ∈ 𝒜 (deg j)) (n : ℤ) :
    corner 𝒜 e e' n = Submodule.span k (Set.range fun j : {j // deg j = n} => b j) := by
  classical
  apply le_antisymm
  · rintro x ⟨hx, hxn⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((hspan x).1 hx)
    have key : (∑ j, c j • b j) = ∑ j, c j • (if deg j = n then b j else 0) := by
      conv_lhs => rw [← DirectSum.decompose_of_mem_same 𝒜 hxn]
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
        decompose_apply_of_mem (hdeg j)]
    rw [key]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, h⟩, rfl⟩)
    · rw [smul_zero]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, rfl⟩, rfl⟩
    exact ⟨(hspan (b j)).2 (Submodule.subset_span ⟨j, rfl⟩), hdeg j⟩

/-- If the corner `e A e'` has a basis of homogeneous elements `b j` of degrees `deg j`, the
dimension of its component of degree `n` is the number of the `b j` with `deg j = n`. -/
theorem finrank_corner_of_basis (e e' : A) (b : J → A) (deg : J → ℤ)
    (hli : LinearIndependent k b)
    (hspan : ∀ x, e * x * e' = x ↔ x ∈ Submodule.span k (Set.range b))
    (hdeg : ∀ j, b j ∈ 𝒜 (deg j)) (n : ℤ) :
    Module.finrank k (corner 𝒜 e e' n) = (Finset.univ.filter fun j => deg j = n).card := by
  classical
  rw [corner_eq_span e e' b deg hspan hdeg n]
  exact (finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_subtype _)

end IdemModule
