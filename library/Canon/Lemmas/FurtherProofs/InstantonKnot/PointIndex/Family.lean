/-
Finite families of Fredholm operators.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Finite families of Fredholm operators

A finite family of Fredholm operators is a Fredholm operator between the products of the spaces, and
the indices add up.

## Main result

* `FurtherProofs.InstantonKnot.isFredholm_piMap`: the index of a family.
-/

open Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {X Y : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)] [∀ i, CompleteSpace (Y i)]

/-- **The index of a finite family** of Fredholm operators. -/
theorem isFredholm_piMap {D : ∀ i, X i →L[𝕜] Y i} (h : ∀ i, IsFredholm (D i)) :
    IsFredholm (ContinuousLinearMap.piMap D) ∧
      (ContinuousLinearMap.piMap D).toLinearMap.index = ∑ i, (D i).toLinearMap.index := by
  classical
  have hk (i) : FiniteDimensional 𝕜 (D i).ker := (h i).finite_ker
  have hc (i) : FiniteDimensional 𝕜 (Y i ⧸ (D i).range) := (h i).finite_coker
  have hkr (x : ∀ i, X i) : x ∈ (ContinuousLinearMap.piMap D).ker ↔ ∀ i, x i ∈ (D i).ker :=
    LinearMap.mem_ker.trans (funext_iff.trans (forall_congr' fun _ => LinearMap.mem_ker.symm))
  have hrg : (ContinuousLinearMap.piMap D).range = Submodule.pi Set.univ fun i => (D i).range := by
    ext y
    refine ⟨fun ⟨x, hx⟩ i _ => ⟨x i, congrFun hx i⟩, fun hy => ?_⟩
    choose x hx using fun i => hy i (Set.mem_univ i)
    exact ⟨x, funext hx⟩
  let ek : (ContinuousLinearMap.piMap D).ker ≃ₗ[𝕜] ∀ i, (D i).ker :=
    { toFun := fun x i => ⟨x.1 i, (hkr x.1).1 x.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨fun i => (x i).1, (hkr _).2 fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let er : ((∀ i, Y i) ⧸ (ContinuousLinearMap.piMap D).range) ≃ₗ[𝕜] ∀ i, Y i ⧸ (D i).range :=
    (Submodule.quotEquivOfEq _ _ hrg).trans (Submodule.quotientPi _)
  refine ⟨FloerAnalysis.isFredholm_of_semiFredholm ek.symm.finiteDimensional ?_
    er.symm.finiteDimensional, ?_⟩
  · rw [hrg]
    exact isClosed_set_pi fun i _ => (h i).isClosed_range
  · simp only [LinearMap.index]
    rw [ek.finrank_eq, er.finrank_eq, finrank_pi_fintype, finrank_pi_fintype,
      Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

end FurtherProofs.InstantonKnot
