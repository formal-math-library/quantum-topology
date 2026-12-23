import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Determinant
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Determinants and extension of scalars

A semilinear map of modules induces a map of exterior algebras; for an extension of scalars of a
finite projective module the images of the determinant generate the determinant.

## Main results

* `LanglandsStatement.RelativeDet.span_exteriorMap`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R R' M M' : Type u} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R' M']

section

variable {σ : R →+* R'} (f : M →ₛₗ[σ] M')

theorem exteriorMap_smul (r : R) (x : ExteriorAlgebra R M) :
    exteriorMap f (r • x) = σ r • exteriorMap f x := by
  rw [Algebra.smul_def, map_mul, exteriorMap_algebraMap, Algebra.smul_def]

theorem exteriorMap_mem (hf : Submodule.span R' (Set.range f) = ⊤) {x : ExteriorAlgebra R M}
    (hx : x ∈ determinant R M) : exteriorMap f x ∈ determinant R' M' := fun v => by
  induction hf.ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨v, rfl⟩ := hv
    rw [← exteriorMap_ι, ← map_mul, hx, map_zero]
  | zero => rw [map_zero, zero_mul]
  | add v w _ _ hv hw => rw [map_add, add_mul, hv, hw, add_zero]
  | smul r v _ hv => rw [map_smul, smul_mul_assoc, hv, smul_zero]

end

variable [Algebra R R'] {f : M →ₛₗ[algebraMap R R'] M'} (Λ : R' ⊗[R] M →ₗ[R'] M')
  (hΛ : Function.Bijective Λ) (hΛf : ∀ v, Λ (1 ⊗ₜ v) = f v)

include hΛ hΛf in
/-- A functional on an exterior algebra extends over new scalars. -/
theorem exists_functional_baseChange (h : ExteriorAlgebra R M →ₗ[R] R) :
    ∃ h' : ExteriorAlgebra R' M' →ₗ[R'] R', ∀ x, h' (exteriorMap f x) = algebraMap R R' (h x) := by
  let j : R' ⊗[R] M →ₗ[R'] R' ⊗[R] ExteriorAlgebra R M := (ι R).baseChange R'
  have hj (a b : R' ⊗[R] M) : j a * j b + j b * j a = 0 := by
    induction a with
    | zero => simp
    | add a a' ha ha' => rw [map_add, add_mul, mul_add, add_add_add_comm, ha, ha', add_zero]
    | tmul r v =>
      induction b with
      | zero => simp
      | add b b' hb hb' => rw [map_add, add_mul, mul_add, add_add_add_comm, hb, hb', add_zero]
      | tmul s w =>
        simp only [j, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [mul_comm s, ← TensorProduct.tmul_add, ι_add_mul_swap, TensorProduct.tmul_zero]
  have hj' (a : R' ⊗[R] M) : j a * j a = 0 := by
    induction a with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, mul_add, mul_add, ha, hb, zero_add, add_zero, hj]
    | tmul r v => simp [j, Algebra.TensorProduct.tmul_mul_tmul]
  let e := LinearEquiv.ofBijective Λ hΛ
  let Θ : ExteriorAlgebra R' M' →ₐ[R'] R' ⊗[R] ExteriorAlgebra R M :=
    lift R' ⟨j ∘ₗ e.symm.toLinearMap, fun v => hj' _⟩
  have hΘ x : Θ (exteriorMap f x) = 1 ⊗ₜ x := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      refine (congrArg Θ (exteriorMap_algebraMap f r)).trans ((Θ.commutes _).trans ?_)
      exact (Algebra.TensorProduct.algebraMap_apply _).trans
        (Algebra.TensorProduct.tmul_one_eq_one_tmul r)
    | ι v =>
      refine (congrArg Θ (exteriorMap_ι f v)).trans ((lift_ι_apply R' _ _ _).trans ?_)
      rw [← hΛf]
      exact (congrArg j (e.symm_apply_apply (1 ⊗ₜ v))).trans (LinearMap.baseChange_tmul _ _ _)
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, TensorProduct.tmul_add]
  refine ⟨(TensorProduct.AlgebraTensorModule.rid R R' R').toLinearMap ∘ₗ h.baseChange R' ∘ₗ
    Θ.toLinearMap, fun x => ?_⟩
  simp [hΘ, Algebra.algebraMap_eq_smul_one]

include hΛ hΛf in
theorem span_range_eq_top : Submodule.span R' (Set.range f) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨z, rfl⟩ := hΛ.2 v
  induction z with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | tmul r v =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, hΛf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

include hΛ hΛf in
/-- Determinants commute with extension of scalars: the images generate. -/
theorem span_exteriorMap [Module.Finite R M] [Module.Projective R M] :
    Submodule.span R' (exteriorMap f '' determinant R M) = determinant R' M' := by
  have hf := span_range_eq_top Λ hΛ hΛf
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact exteriorMap_mem f hf hx
  obtain ⟨n, a, h, hah⟩ := exists_frame R M
  choose h' hh' using fun s => exists_functional_baseChange Λ hΛ hΛf (h s)
  have e : ∑ s, h' s (exteriorMap f (a s)) = 1 := by
    simp only [hh']
    rw [← map_sum, hah, map_one]
  have hy' : y = _ := (congrArg Subtype.val (sum_apply_smul (R := R')
    (a := fun s => ⟨_, exteriorMap_mem f hf (a s).2⟩) (h := h') e ⟨y, hy⟩)).symm
  rw [hy', AddSubmonoidClass.coe_finsetSum]
  exact sum_mem fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (a s).2, rfl⟩)

end LanglandsStatement.RelativeDet
