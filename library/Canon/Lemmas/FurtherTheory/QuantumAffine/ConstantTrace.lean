/-
Traces of the quasi-R-matrix over one-dimensional modules.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalSimple
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Transfer.Trace
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix

/-!
# Traces over one-dimensional modules

On the simple module of a constant ℓ-weight `λ̄` only the constant term of the quasi-R-matrix has a
trace, and only in the weight `λ`.

## Main statements

* `QuantumAffine.weightTrace_one_of_constant`, `QuantumAffine.weightTrace_quasiRMatrix_of_constant`.
-/

namespace QuantumGroup.QuantumAffine

open GarsideBaxter GarsideBaxter.Transfer TensorProduct
open scoped ModuleCat

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {V : ModuleCat.{0} (borel C q)} {y₀ : I → ℤ}
  (hV : Borel.IsSimpleOfLWeight C q V (Borel.constantLWeight (Borel.weightCharacter C q y₀)))

include hC hind hq hV

/-- The whole module has the weight `λ`. -/
theorem weightSpace_of_constant :
    Borel.weightSpace C q V (Borel.weightCharacter C q y₀) = ⊤ := by
  have h1 := Baxter.finrank_eq_one_of_constant hC hind hq hV
  have := Module.finite_of_finrank_eq_succ h1
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
    (h1.le.trans (Submodule.one_le_finrank_iff.2 (Baxter.weightSpace_ne_bot_of_constant hV))))

/-- The trace of the identity. -/
theorem weightTrace_one_of_constant (y : I → ℤ) :
    weightTrace C q V y 1 = if y = y₀ then 1 else 0 := by
  have htop := weightSpace_of_constant hC hind hq hV
  have hind' := GarsideBaxter.Borel.iSupIndep_weightSpace C q V
  split_ifs with hy
  · subst hy
    have h1 : (⨆ ω, Borel.weightSpace C q V ω) = ⊤ := eq_top_iff.2 (htop ▸ le_iSup _ _)
    have h2 : componentProjection (Borel.weightSpace C q V) (Borel.weightCharacter C q y) ∘ₗ
        Algebra.lsmul ℂ ℂ V (1 : borel C q) ∘ₗ
        (Borel.weightSpace C q V (Borel.weightCharacter C q y)).subtype = LinearMap.id :=
      LinearMap.ext fun w => Subtype.ext (by
        simpa using Transfer.componentProjection_apply_of_mem hind' h1 w.2)
    have h3 := Baxter.finrank_eq_one_of_constant hC hind hq hV
    have := Module.finite_of_finrank_eq_succ h3
    change LinearMap.trace ℂ _ _ = _
    rw [h2, LinearMap.trace_id, htop, finrank_top, h3, Nat.cast_one]
  · rw [Transfer.weightTrace_eq, Transfer.spaceTrace_eq_zero, LinearMap.zero_apply]
    have h1 := hind'.pairwiseDisjoint fun h => hy (weightCharacter_injective (C := C) hq h)
    rw [Function.onFun, htop, disjoint_top] at h1
    exact h1

/-- Among the traces of the components of the quasi-R-matrix only that of the constant term over the
weight `λ` is not zero. -/
theorem weightTrace_quasiRMatrix_of_constant (y : I → ℤ) (m : ℕ) :
    (weightTrace C q V y).rTensor (QuantumLoop C q) (quasiRMatrix C q (imaginaryDegree C m)) =
      if y = y₀ ∧ m = 0 then 1 ⊗ₜ 1 else 0 := by
  obtain ⟨e₀, f₀, h0⟩ := exists_isRaisingIntertwiner_quasiRMatrix
    (existsUnique_quasiRMatrix hC hind hq).exists
  rcases eq_or_ne m 0 with rfl | hm
  · have h1 : imaginaryDegree C 0 = 0 := funext fun o => by cases o <;> simp [imaginaryDegree]
    rw [h1, h0.2.1, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
      weightTrace_one_of_constant hC hind hq hV]
    simp only [and_true]
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ _
  rw [if_neg fun e => hm e.2]
  refine (Submodule.span_le
    (p := LinearMap.ker ((weightTrace C q V y).rTensor (QuantumLoop C q)))).2 ?_
      (h0.2.2.1 (imaginaryDegree C m))
  rintro _ ⟨l, l', hl, -, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.rTensor_tmul]
  suffices h : Algebra.lsmul ℂ ℂ V (l.map (nodeE C q e₀)).prod = 0 by
    have h1 : weightTrace C q V y (l.map (nodeE C q e₀)).prod = 0 := by
      change LinearMap.trace ℂ _ (_ ∘ₗ Algebra.lsmul ℂ ℂ V _ ∘ₗ _) = 0
      rw [h, LinearMap.zero_comp, LinearMap.comp_zero, map_zero]
    rw [h1, TensorProduct.zero_tmul]
  obtain ⟨i⟩ := hind.1
  have hi : 1 ≤ C.highestRoot i := by
    simpa using (hC.isGreatest_highestRoot hind).2 (C.single_mem_roots i) i
  have hmem : some i ∈ l := List.count_pos_iff.1 (by
    rw [hl (some i), imaginaryDegree]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hm) (by omega))
  have hV0 := Baxter.finrank_eq_one_of_constant hC hind hq hV
  obtain ⟨v, hv⟩ := @exists_ne V (Module.nontrivial_of_finrank_eq_succ hV0) 0
  have he : Algebra.lsmul ℂ ℂ V (nodeE C q e₀ (some i)) = 0 := LinearMap.ext fun w => by
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hV0 w
    rw [map_smul]
    exact (congrArg (c • ·) (Baxter.e_smul_eq_zero_of_finrank_eq_one hq hV0 hv
      (weightSpace_of_constant hC hind hq hV ▸ Submodule.mem_top) i)).trans (smul_zero c)
  rw [map_list_prod, List.map_map]
  exact List.prod_eq_zero (List.mem_map.2 ⟨some i, hmem, he⟩)

end QuantumGroup.QuantumAffine
