import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.TraceForm

/-!
# The Casimir element of a representation of a Lie algebra with non-degenerate Killing form

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form and `V` a
finite-dimensional representation.  The radical `N` of the trace form of `V` is an ideal, its
orthogonal complement `L'` for the Killing form is a complementary ideal, and the trace form of
`V` is non-degenerate on `L'`.  A basis `x` of `L'` and its dual basis `y` for the trace form
give an invariant tensor `∑ i, x i ⊗ y i` whose Casimir operator on `V` has trace `dim L'`; if
`L' = 0` the trace form of `V` vanishes.
-/

open scoped TensorProduct

namespace LieAlgebra.IsKilling

variable (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  [LieAlgebra.IsKilling K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [Module.Finite K V]

omit [Module.Finite K V] in
/-- The Casimir element of a finite-dimensional representation `V`: an invariant tensor
`∑ i, x i ⊗ y i` of `L` whose Casimir operator on `V` has trace the number `n` of its terms,
and such that the trace form of `V` vanishes when `n = 0`. -/
theorem exists_casimir_family :
    ∃ (n : ℕ) (x y : Fin n → L),
      (∀ z : L, ∑ i, (⁅z, x i⁆ ⊗ₜ[K] y i + x i ⊗ₜ[K] ⁅z, y i⁆) = 0) ∧
      LinearMap.trace K V
        (∑ i, LieModule.toEnd K L V (x i) ∘ₗ LieModule.toEnd K L V (y i)) = n ∧
      (n = 0 → LieModule.traceForm K L V = 0) := by
  -- the trace form of `V`, its radical `N` and the Killing complement `L'` of `N`
  have hβinv := LieModule.traceForm_lieInvariant K L V
  have hβsymm := LieModule.traceForm_comm K L V
  set β := LieModule.traceForm K L V with hβ
  let N : LieIdeal K L := LieAlgebra.InvariantForm.orthogonal β hβinv ⊤
  have hN : ∀ {a : L}, a ∈ N ↔ ∀ c, β c a = 0 := fun {a} => by
    rw [LieAlgebra.InvariantForm.mem_orthogonal]
    exact ⟨fun h c => h c trivial, fun h c _ => h c⟩
  let L' : LieIdeal K L := N.killingCompl
  have hc : IsCompl N L' := LieIdeal.isCompl_killingCompl N
  -- the trace form is non-degenerate on `L'`
  let B : LinearMap.BilinForm K L' := β.restrict L'.toSubmodule
  have hBapp : ∀ a b : L', B a b = β a b := fun a b => rfl
  have hBsymm : B.IsSymm := ⟨fun a b => hβsymm a b⟩
  have hB : B.Nondegenerate := by
    refine hBsymm.isRefl.nondegenerate_iff_separatingLeft.mpr fun a ha => ?_
    have haN : (a : L) ∈ N := by
      refine hN.mpr fun c => ?_
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ : ∃ c₁ ∈ N, ∃ c₂ ∈ L', c₁ + c₂ = c := by
        have h : c ∈ N ⊔ L' := by rw [hc.sup_eq_top]; trivial
        exact (LieSubmodule.mem_sup _ _ _).mp h
      have h1 : β c₁ a = 0 := by rw [hβsymm]; exact hN.mp hc₁ a
      have h2 : β c₂ a = 0 := by rw [hβsymm]; exact ha ⟨c₂, hc₂⟩
      rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    have h0 : (a : L) ∈ N ⊓ L' := ⟨haN, a.2⟩
    rw [hc.inf_eq_bot] at h0
    exact Subtype.ext h0
  -- a basis of `L'` and its dual basis for the trace form
  let b : Module.Basis (Fin (Module.finrank K L')) K L' := Module.finBasis K L'
  let d : Module.Basis (Fin (Module.finrank K L')) K L' := B.dualBasis hB b
  have hbd : ∀ i j, β (b i) (d j) = if i = j then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_right hB hBsymm b i j
  have hexp_b : ∀ v : L', (v : L) = ∑ j, β v (d j) • (b j : L) := by
    intro v
    have h1 : ∀ j, b.repr v j = β v (d j) := fun j => by
      have h := LinearMap.BilinForm.dualBasis_repr_apply hB d v j
      rwa [LinearMap.BilinForm.dualBasis_dualBasis hB hBsymm b] at h
    have h2 := congrArg (L'.toSubmodule.subtype) (b.sum_repr v)
    rw [map_sum] at h2
    simp only [map_smul, h1] at h2
    exact h2.symm
  have hexp_d : ∀ v : L', (v : L) = ∑ j, β (b j) v • (d j : L) := by
    intro v
    have h1 : ∀ j, d.repr v j = β (b j) v := fun j => by
      rw [hβsymm]
      exact LinearMap.BilinForm.dualBasis_repr_apply hB b v j
    have h2 := congrArg (L'.toSubmodule.subtype) (d.sum_repr v)
    rw [map_sum] at h2
    simp only [map_smul, h1] at h2
    exact h2.symm
  refine ⟨Module.finrank K L', fun i => b i, fun i => d i, fun z => ?_, ?_, fun h0 => ?_⟩
  · -- invariance: expand the brackets in the two bases
    have hx : ∀ i, ⁅z, (b i : L)⁆ = ∑ j, β ⁅z, (b i : L)⁆ (d j) • (b j : L) := fun i =>
      hexp_b ⟨⁅z, (b i : L)⁆, lie_mem_right K L L' z _ (b i).2⟩
    have hy : ∀ i, ⁅z, (d i : L)⁆ = ∑ j, β (b j) ⁅z, (d i : L)⁆ • (d j : L) := fun i =>
      hexp_d ⟨⁅z, (d i : L)⁆, lie_mem_right K L L' z _ (d i).2⟩
    have hrel : ∀ i j, β ⁅z, (b i : L)⁆ (d j) + β (b i) ⁅z, (d j : L)⁆ = 0 := fun i j => by
      rw [hβinv z (b i) (d j), neg_add_cancel]
    have e1 : ∀ i, ⁅z, (b i : L)⁆ ⊗ₜ[K] (d i : L) =
        ∑ j, β ⁅z, (b i : L)⁆ (d j) • ((b j : L) ⊗ₜ[K] (d i : L)) := fun i => by
      conv_lhs => rw [hx i]
      rw [TensorProduct.sum_tmul]
      simp only [TensorProduct.smul_tmul']
    have e2 : ∀ i, (b i : L) ⊗ₜ[K] ⁅z, (d i : L)⁆ =
        ∑ j, β (b j) ⁅z, (d i : L)⁆ • ((b i : L) ⊗ₜ[K] (d j : L)) := fun i => by
      conv_lhs => rw [hy i]
      rw [TensorProduct.tmul_sum]
      simp only [TensorProduct.tmul_smul]
    have hS : ∑ i, ∑ j, β (b j) ⁅z, (d i : L)⁆ • ((b i : L) ⊗ₜ[K] (d j : L)) =
        ∑ i, ∑ j, β (b i) ⁅z, (d j : L)⁆ • ((b j : L) ⊗ₜ[K] (d i : L)) := Finset.sum_comm
    simp only [e1, e2]
    rw [Finset.sum_add_distrib, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← add_smul, hrel, zero_smul]
  · -- the trace
    rw [map_sum]
    have h1 : ∀ i, LinearMap.trace K V
        (LieModule.toEnd K L V (b i : L) ∘ₗ LieModule.toEnd K L V (d i : L)) = 1 := fun i => by
      rw [← LieModule.traceForm_apply_apply, ← hβ, hbd, if_pos rfl]
    simp [h1]
  · -- if `L'` is zero the trace form vanishes
    have hsub : Subsingleton L' := Module.finrank_zero_iff.mp h0
    ext a c
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ : ∃ c₁ ∈ N, ∃ c₂ ∈ L', c₁ + c₂ = c := by
      have h : c ∈ N ⊔ L' := by rw [hc.sup_eq_top]; trivial
      exact (LieSubmodule.mem_sup _ _ _).mp h
    have h2 : c₂ = 0 := congrArg Subtype.val (Subsingleton.elim (⟨c₂, hc₂⟩ : L') 0)
    rw [h2, add_zero]
    exact hN.mp hc₁ a

end LieAlgebra.IsKilling
