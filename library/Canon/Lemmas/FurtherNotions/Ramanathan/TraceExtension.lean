/-
Trace forms and nilpotent subalgebras after an extension of the field.
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Engel
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace

/-!
# Orthogonals and nilpotent subalgebras after an extension of the field

A representation of a Lie algebra over a field `F` gives one over every larger field `Ω`.  The
elements over `Ω` that are orthogonal to a subspace over `F` for the trace form are combinations of
elements over `F` with this property, and the combinations of elements of a subalgebra of nilpotent
endomorphisms are nilpotent.

## Main results

* `LieHom.exists_baseChange`: the representation.
* `LieHom.mem_span_of_forall_trace_eq_zero`: orthogonals.
* `LieHom.isNilpotent_of_mem_span`: nilpotent subalgebras.
-/

open TensorProduct Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieHom

variable {F L V : Type*} [Field F] [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V]
  {f : L →ₗ⁅F⁆ Module.End F V} {Ω : Type*} [Field Ω] [Algebra F Ω]

variable (f Ω) in
/-- A representation after an extension of the field. -/
theorem exists_baseChange : ∃ f' : Ω ⊗[F] L →ₗ⁅Ω⁆ Module.End Ω (Ω ⊗[F] V),
    ∀ x, f' (1 ⊗ₜ x) = (f x).baseChange Ω := by
  let _ := LieRingModule.compLieHom V f
  have := LieModule.compLieHom V f
  exact ⟨LieModule.toEnd Ω (Ω ⊗[F] L) (Ω ⊗[F] V), fun x ↦ LieModule.toEnd_baseChange F Ω L V x⟩

omit [LieRing L] [LieAlgebra F L] in
/-- A pure tensor as a multiple of an element over the smaller field. -/
private theorem tmul_eq_smul [AddCommGroup L] [Module F L] (c : Ω) (x : L) :
    c ⊗ₜ[F] x = c • (1 : Ω) ⊗ₜ[F] x := by
  simp [smul_tmul']

variable {f' : Ω ⊗[F] L →ₗ⁅Ω⁆ Module.End Ω (Ω ⊗[F] V)}
  (hf' : ∀ x, f' (1 ⊗ₜ x) = (f x).baseChange Ω)

include hf'

/-- **Orthogonals for the trace form** after an extension of the field. -/
theorem mem_span_of_forall_trace_eq_zero [FiniteDimensional F V] {W : Set L} {x : Ω ⊗[F] L}
    (hx : ∀ y ∈ W, LinearMap.trace Ω (Ω ⊗[F] V) (f' x * f' (1 ⊗ₜ y)) = 0) :
    x ∈ Submodule.span Ω ((fun z ↦ (1 : Ω) ⊗ₜ[F] z) ''
      {z | ∀ y ∈ W, LinearMap.trace F V (f z * f y) = 0}) := by
  classical
  let B := Basis.ofVectorSpace F Ω
  have key (i) (y : L) : LinearMap.trace F V (f (TensorProduct.lid F L ((B.coord i).rTensor L x)) *
      f y) = B.coord i (LinearMap.trace Ω (Ω ⊗[F] V) (f' x * f' (1 ⊗ₜ y))) := by
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, add_mul, hx, hz]
    | tmul c z =>
      have h : f' (c ⊗ₜ z) * f' (1 ⊗ₜ y) = c • (f z * f y).baseChange Ω := by
        rw [tmul_eq_smul, map_smul, hf', hf', smul_mul_assoc, LinearMap.baseChange_mul]
      rw [h, map_smul, LinearMap.trace_baseChange, smul_eq_mul, mul_comm, ← Algebra.smul_def,
        map_smul]
      simp [mul_comm]
  rw [← (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply x,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  beta_reduce
  rw [tmul_eq_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun y hy ↦ ?_, rfl⟩)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, key, hx y hy, map_zero]

/-- **Combinations of elements of a nilpotent subalgebra** over a larger field are nilpotent. -/
theorem isNilpotent_of_mem_span [FiniteDimensional F L] [FiniteDimensional F V]
    {n : LieSubalgebra F L} (hn : ∀ x ∈ n, IsNilpotent (f x)) {x : Ω ⊗[F] L}
    (hx : x ∈ Submodule.span Ω ((fun z ↦ (1 : Ω) ⊗ₜ[F] z) '' (n : Set L))) :
    IsNilpotent (f' x) := by
  let _ := LieRingModule.compLieHom V (f.comp n.incl)
  have := LieModule.compLieHom V (f.comp n.incl)
  have : LieModule.IsNilpotent n V :=
    (LieModule.isNilpotent_iff_forall (R := F)).2 fun x ↦ hn x x.2
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent F n V
  let U (i : ℕ) : Submodule Ω (Ω ⊗[F] V) :=
    (LieModule.lowerCentralSeries F n V i).toSubmodule.baseChange Ω
  have hU (i : ℕ) {v : Ω ⊗[F] V} (hv : v ∈ U i) : f' x v ∈ U (i + 1) := by
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      beta_reduce
      rw [hf']
      change v ∈ Submodule.baseChange _ _ at hv
      rw [Submodule.baseChange_eq_span] at hv
      induction hv using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
      | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
      | mem v hv =>
        obtain ⟨w, hw, rfl⟩ := hv
        refine Submodule.tmul_mem_baseChange_of_mem 1 ?_
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (x := (⟨z, hz⟩ : n)) (LieSubmodule.mem_top _) hw
  refine ⟨N, LinearMap.ext fun v ↦ ?_⟩
  have key (i : ℕ) : (f' x ^ i) v ∈ U i := by
    induction i with
    | zero =>
      change v ∈ Submodule.baseChange _ _
      rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule, Submodule.baseChange_top]
      exact Submodule.mem_top
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hU i ih
  have h : (f' x ^ N) v ∈ Submodule.baseChange _ _ := key N
  rwa [hN, LieSubmodule.bot_toSubmodule, Submodule.baseChange_bot, Submodule.mem_bot] at h

end LieHom
