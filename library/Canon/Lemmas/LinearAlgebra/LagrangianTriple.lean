/-
Orthogonals of sums and intersections of three Lagrangian subspaces.
-/
import Canon.LinearAlgebra.Lagrangian
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three Lagrangian subspaces

For an alternating form `β` on a space of finite dimension, which may be degenerate, and three
Lagrangian subspaces `A`, `B`, `C`, the vectors orthogonal to `B ∩ (A + C)` are those of
`B + (A ∩ C)`.
-/

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {β : LinearMap.BilinForm K V}
  {A B C : Submodule K V}

/-- The orthogonal of a sum of two subspaces is the intersection of their orthogonals. -/
theorem orthogonal_sup_eq (β : LinearMap.BilinForm K V) (X Y : Submodule K V) :
    β.orthogonal (X ⊔ Y) = β.orthogonal X ⊓ β.orthogonal Y := by
  refine le_antisymm (le_inf (orthogonal_le le_sup_left) (orthogonal_le le_sup_right)) ?_
  rintro m ⟨hX, hY⟩ n hn
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hn
  have h₁ : β x m = 0 := hX x hx
  have h₂ : β y m = 0 := hY y hy
  change β (x + y) m = 0
  rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- For an alternating form, a Lagrangian subspace contains the kernel of the form. -/
theorem IsLagrangianB.ker_le (hβ : β.IsAlt) (hA : β.IsLagrangianB A) : LinearMap.ker β ≤ A := by
  intro x hx
  refine hA.mem_of_forall_apply_eq_zero hβ fun b _ => ?_
  rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply]

variable [FiniteDimensional K V]

/-- For an alternating form on a space of finite dimension, the dimension of a subspace that
contains the kernel of the form and the dimension of its orthogonal add up to the dimension of the
space plus that of the kernel. -/
theorem finrank_add_finrank_orthogonal_of_ker_le {X : Submodule K V}
    (hX : LinearMap.ker β ≤ X) :
    finrank K X + finrank K (β.orthogonal X) = finrank K V + finrank K (LinearMap.ker β) := by
  have h := finrank_add_finrank_orthogonal' (B := β) X
  rwa [inf_eq_right.2 hX] at h

/-- **Three Lagrangian subspaces.**  For an alternating form on a space of finite dimension and
Lagrangian subspaces `A`, `B`, `C`, the orthogonal of `B ∩ (A + C)` is `B + (A ∩ C)`. -/
theorem IsLagrangianB.orthogonal_inf_sup (hβ : β.IsAlt) (hA : β.IsLagrangianB A)
    (hB : β.IsLagrangianB B) (hC : β.IsLagrangianB C) :
    β.orthogonal (B ⊓ (A ⊔ C)) = B ⊔ (A ⊓ C) := by
  have oA := hβ.isLagrangian_iff_orthogonal_eq.1 hA
  have oB := hβ.isLagrangian_iff_orthogonal_eq.1 hB
  have oC := hβ.isLagrangian_iff_orthogonal_eq.1 hC
  have kA := hA.ker_le hβ
  have kB := hB.ker_le hβ
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · refine sup_le ?_ ?_
    · intro b hb n hn
      exact hB.1 n hn.1 b hb
    · intro x hx n hn
      have h : n ∈ β.orthogonal (A ⊓ C) := by
        have h' : A ⊔ C ≤ β.orthogonal (A ⊓ C) := by
          refine sup_le ?_ ?_
          · intro a ha m hm
            exact hA.1 m hm.1 a ha
          · intro c hc m hm
            exact hC.1 m hm.2 c hc
        exact h' hn.2
      have h'' : β x n = 0 := h x hx
      change β n x = 0
      rw [← hβ.neg_eq, h'', neg_zero]
  · have e₁ := finrank_add_finrank_orthogonal_of_ker_le (β := β) kB
    have e₂ := finrank_add_finrank_orthogonal_of_ker_le (β := β) (kA.trans (le_sup_left (b := C)))
    have e₃ := finrank_add_finrank_orthogonal_of_ker_le (β := β)
      (kB.trans (le_sup_left (b := A ⊔ C)))
    have e₄ := finrank_add_finrank_orthogonal_of_ker_le (β := β)
      (le_inf kB (kA.trans (le_sup_left (b := C))))
    rw [oB] at e₁
    rw [orthogonal_sup_eq, oA, oC] at e₂
    rw [orthogonal_sup_eq, orthogonal_sup_eq, oA, oB, oC] at e₃
    have m₁ := Submodule.finrank_sup_add_finrank_inf_eq B (A ⊔ C)
    have m₂ := Submodule.finrank_sup_add_finrank_inf_eq B (A ⊓ C)
    omega

end LinearMap.BilinForm
