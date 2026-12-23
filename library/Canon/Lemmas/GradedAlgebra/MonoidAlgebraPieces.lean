import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The pieces of a monoid algebra

The monoid algebra `K[π]` over a commutative ring is the direct sum of the submodules `K α` of
the multiples of the elements `α` of `π`. Each of them is free of rank one, the unit lies in
`K 1`, and `K α * K β ⊆ K (α * β)`.
-/

namespace MonoidAlgebra

variable (K : Type*) [CommRing K] (π : Type*)

/-- The projection of `K[π]` onto the multiples of `α`. -/
noncomputable def pieceProj (α : π) : MonoidAlgebra K π →ₗ[K] MonoidAlgebra K π :=
  lsingle α ∘ₗ Finsupp.lapply α ∘ₗ (coeffLinearEquiv K).toLinearMap

variable {K π}

/-- The projection onto the multiples of `α` fixes every multiple of `α`. -/
theorem pieceProj_single_same (α : π) (a : K) : pieceProj K π α (single α a) = single α a := by
  simp [pieceProj]

/-- The projection onto the multiples of `α` sends every multiple of another element `β` to zero. -/
theorem pieceProj_single_of_ne {α β : π} (h : β ≠ α) (a : K) :
    pieceProj K π α (single β a) = 0 := by
  simp [pieceProj, h]

variable (K π)

/-- The submodules `K α` of the monoid algebra are independent. -/
theorem iSupIndep_range_lsingle :
    iSupIndep fun α : π => LinearMap.range (lsingle (R := K) (S := K) α) := by
  rw [iSupIndep_def]
  intro α
  have hfix : ∀ y ∈ LinearMap.range (lsingle (R := K) (S := K) α), pieceProj K π α y = y := by
    rintro _ ⟨a, rfl⟩
    exact pieceProj_single_same α a
  have hkill : (⨆ (β) (_ : β ≠ α), LinearMap.range (lsingle (R := K) (S := K) β)) ≤
      LinearMap.ker (pieceProj K π α) :=
    iSup₂_le fun β hβ => by
      rintro _ ⟨a, rfl⟩
      exact pieceProj_single_of_ne hβ a
  exact Submodule.disjoint_def.2 fun x hx hy => (hfix x hx).symm.trans (hkill hy)

/-- The submodules `K α` span the monoid algebra. -/
theorem iSup_range_lsingle :
    ⨆ α : π, LinearMap.range (lsingle (R := K) (S := K) α) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine induction_linear (motive := fun x =>
    x ∈ ⨆ α : π, LinearMap.range (lsingle (R := K) (S := K) α)) x (zero_mem _)
    (fun x y hx hy => add_mem hx hy) fun α a => Submodule.mem_iSup_of_mem α ⟨a, rfl⟩

/-- The submodule `K α` of the monoid algebra is a copy of `K`. -/
noncomputable def rangeLsingleEquiv (α : π) :
    K ≃ₗ[K] LinearMap.range (lsingle (R := K) (S := K) α) :=
  LinearEquiv.ofInjective _ single_right_injective

/-- The submodule `K α` of the monoid algebra is finitely generated. -/
instance finite_range_lsingle (α : π) :
    Module.Finite K (LinearMap.range (lsingle (R := K) (S := K) α)) :=
  Module.Finite.equiv (rangeLsingleEquiv K π α)

/-- The submodule `K α` of the monoid algebra is projective. -/
instance projective_range_lsingle (α : π) :
    Module.Projective K (LinearMap.range (lsingle (R := K) (S := K) α)) :=
  Module.Projective.of_equiv (rangeLsingleEquiv K π α)

variable {K π}

/-- The product of a multiple of `α` and a multiple of `β` is a multiple of `α * β`. -/
theorem mul_mem_range_lsingle [Mul π] {α β : π} {x y : MonoidAlgebra K π}
    (hx : x ∈ LinearMap.range (lsingle (R := K) (S := K) α))
    (hy : y ∈ LinearMap.range (lsingle (R := K) (S := K) β)) :
    x * y ∈ LinearMap.range (lsingle (R := K) (S := K) (α * β)) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, (single_mul_single α β a b).symm⟩

/-- The unit of the monoid algebra is a multiple of the unit of `π`. -/
theorem one_mem_range_lsingle [One π] :
    (1 : MonoidAlgebra K π) ∈ LinearMap.range (lsingle (R := K) (S := K) (1 : π)) :=
  ⟨1, rfl⟩

end MonoidAlgebra
