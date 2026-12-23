/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Sl2.lean
  Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Projection
import Canon.Lemmas.Lie.CartanWeightSpace

/-!
# The weight decomposition of a module of a Lie algebra with Chevalley generators

Let `b` be a `LieAlgebra.Basis` of a Lie algebra `L` over a field of characteristic zero:
Chevalley generators `h i`, `e i`, `f i`, with Cartan subalgebra `H` spanned by the `h i`. For an
`L`-module `V` the weight spaces `V_μ`, `μ` a linear form on `H`, are independent. When they span
`V`, each of them has the sum of the others as a complement, and when `V` has finite dimension
its weights are integral.

## Main results

* `IsSl2Triple.exists_int_of_lie_h_eq_smul`: in a module of finite dimension the element `h` of
  an `sl₂`-triple has integer eigenvalues only.
* `LieAlgebra.Basis.exists_int_of_lieWeightSpace_ne_bot`: the weights of a module of finite
  dimension take integer values on the `h i`.
* `LieAlgebra.Basis.iSupIndep_lieWeightSpace`: the weight spaces are independent.
* `LieAlgebra.Basis.isCompl_lieWeightSpace`: in a module spanned by its weight spaces, a weight
  space and the sum of the others are complements.
* `LieAlgebra.Basis.finite_lieWeightSpace_ne_bot`: a module of finite dimension has finitely many
  weights.
* `LieAlgebra.Basis.span_integral_weightVectors`: a module of finite dimension spanned by its
  weight spaces is spanned by its vectors of integral weight.
-/

namespace IsSl2Triple

open LieModule Set

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {h e f : L}

/-- In a Noetherian module of a Lie algebra with an `sl₂`-triple `(h, e, f)` the element `h` has
integer eigenvalues only: if `h` multiplies a nonzero vector by `μ`, then `μ` is an integer. -/
theorem exists_int_of_lie_h_eq_smul [IsDomain R] [CharZero R] [IsNoetherian R M]
    [Module.IsTorsionFree R M] (t : IsSl2Triple h e f) {m : M} (hm : m ≠ 0) {μ : R}
    (hμ : ⁅h, m⁆ = μ • m) : ∃ z : ℤ, μ = z := by
  let evals (n : ℕ) : R := μ + 2 * (n : R)
  let e_vecs (n : ℕ) : M := ((toEnd R L M e) ^ n) m
  have h_exists_zero : ∃ k, e_vecs k = 0 := by
    by_contra! contra
    have h_inj : Function.Injective evals := fun a b hab ↦ by
      simpa [evals, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : range evals) : (toEnd R L M h).HasEigenvector ν (e_vecs ν.property.choose) := by
      set n := ν.property.choose
      refine ⟨?_, contra n⟩
      rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, ← ν.property.choose_spec]
      exact t.lie_h_pow_toEnd_e hμ n
    have _i := ((toEnd R L M h).eigenvectors_linearIndependent (range evals) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨n, hn_ne, hn_zero⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hm h_exists_zero
  have hP : t.HasPrimitiveVectorWith (e_vecs n) (evals n) :=
    { ne_zero := hn_ne
      lie_h := t.lie_h_pow_toEnd_e hμ n
      lie_e := by rwa [lie_e_pow_toEnd_e n] }
  obtain ⟨N, hN⟩ := hP.exists_nat
  refine ⟨(N : ℤ) - 2 * (n : ℤ), ?_⟩
  have h1 : μ = (N : R) - 2 * (n : R) := by rw [← hN]; simp [evals]
  rw [h1]
  push_cast
  ring

end IsSl2Triple

namespace LieAlgebra

namespace Basis

variable {ι R L : Type*} [Finite ι] [Field R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

variable {V} in
/-- The weights of a module of finite dimension are integral: a linear form `μ` on the Cartan
subalgebra with a nonzero weight space takes integer values on the simple coroots `h i`. -/
theorem exists_int_of_lieWeightSpace_ne_bot [CharZero R] [FiniteDimensional R V]
    {μ : Module.Dual R H}
    (hμ : LieModule.weightSpace V μ ≠ ⊥) : ∃ x : ι → ℤ, ∀ i, μ (b.h' i) = x i := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ LieModule.weightSpace V μ, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hμ ((LieSubmodule.eq_bot_iff _).2 hcon)
  have h1 := (b.mem_lieWeightSpace_iff μ v).1 hv
  choose x hx using fun i => (b.sl2 i).exists_int_of_lie_h_eq_smul hv0 (h1 i)
  exact ⟨x, hx⟩

include b in
/-- The weight spaces of a module, for the linear forms on the Cartan subalgebra, are
independent. -/
theorem iSupIndep_lieWeightSpace :
    iSupIndep fun μ : Module.Dual R H => (LieModule.weightSpace V μ).toSubmodule := by
  have := b.isLieAbelian_cartan
  rw [LieSubmodule.iSupIndep_toSubmodule]
  exact ((LieModule.iSupIndep_genWeightSpace R H V).comp
    (f := fun μ : Module.Dual R H => (μ : H → R)) DFunLike.coe_injective).mono
      fun μ => LieModule.weightSpace_le_genWeightSpace V μ

include b in
/-- In a module `V` that is the sum of its weight spaces for the Cartan subalgebra, every weight
space `V_μ` has the sum of the other weight spaces as a complement. -/
theorem isCompl_lieWeightSpace
    (hV : ⨆ μ : Module.Dual R H, (LieModule.weightSpace V μ).toSubmodule = ⊤)
    (μ : Module.Dual R H) :
    IsCompl (LieModule.weightSpace V μ).toSubmodule
      (⨆ ν : Module.Dual R H, ⨆ _ : ν ≠ μ, (LieModule.weightSpace V ν).toSubmodule) := by
  refine ⟨b.iSupIndep_lieWeightSpace V μ, codisjoint_iff.2 ?_⟩
  rw [← hV, iSup_split_single (fun ν : Module.Dual R H =>
    (LieModule.weightSpace V ν).toSubmodule) μ]

include b in
/-- A module of finite dimension has finitely many weights. -/
theorem finite_lieWeightSpace_ne_bot [FiniteDimensional R V] :
    {μ : Module.Dual R H | LieModule.weightSpace V μ ≠ ⊥}.Finite := by
  have h := WellFoundedGT.finite_ne_bot_of_iSupIndep (b.iSupIndep_lieWeightSpace V)
  refine h.subset fun μ hμ => ?_
  exact fun h0 => hμ ((LieSubmodule.toSubmodule_eq_bot _).1 h0)

/-- A module of finite dimension that is the sum of its weight spaces is spanned by its vectors
of integral weight, the vectors on which every `h i` acts by an integer. -/
theorem span_integral_weightVectors [CharZero R] [FiniteDimensional R V]
    (hV : ⨆ μ : Module.Dual R H, (LieModule.weightSpace V μ).toSubmodule = ⊤) :
    Submodule.span R {v : V | ∃ x : ι → ℤ, ∀ i, ⁅b.h i, v⁆ = (x i : R) • v} = ⊤ := by
  rw [eq_top_iff, ← hV]
  refine iSup_le fun μ v hv => ?_
  by_cases hμ : LieModule.weightSpace V μ = ⊥
  · rw [hμ] at hv
    rw [(Submodule.mem_bot R).1 hv]
    exact zero_mem _
  · obtain ⟨x, hx⟩ := b.exists_int_of_lieWeightSpace_ne_bot hμ
    refine Submodule.subset_span ⟨x, fun i => ?_⟩
    rw [← hx i]
    exact (b.mem_lieWeightSpace_iff μ v).1 hv i

end Basis

end LieAlgebra
