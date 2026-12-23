import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict

/-!
# The q-character of a restriction

When the `φ^+_{i,m}` lie in the Borel algebra, the ℓ-weight spaces of the restriction of a type 1
module are the eigenspaces of its modes at zero. So the q-character of the restriction is the
q-character of the module with each monomial replaced by its ℓ-weight.

## Main statements

* `GarsideBaxter.Baxter.lWeightSpace_restrict`
* `GarsideBaxter.Baxter.qCharacter_restrict`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lClass)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (V : TypeOneModule C q) (hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
include hφ

/-- The generalised eigenspaces of `φ^+_{i,m}` on the restriction are those on the module. -/
theorem mem_genEigenspace_restrict (i : I) (m : ℕ) (c : ℂ) (p : ℕ) (v : V) :
    toRestrict V v ∈ End.genEigenspace (Algebra.lsmul ℂ ℂ (QuantumAffine.Borel.restrict C q V)
        (⟨_, hφ i m⟩ : borel C q)) c p ↔
      v ∈ End.genEigenspace (phiMode C q V 1 i m) c p := by
  rw [End.mem_genEigenspace_nat, End.mem_genEigenspace_nat, LinearMap.mem_ker, LinearMap.mem_ker]
  have h : ∀ (p : ℕ), ((Algebra.lsmul ℂ ℂ (QuantumAffine.Borel.restrict C q V)
      (⟨_, hφ i m⟩ : borel C q) - c • 1) ^ p) (toRestrict V v) =
        toRestrict V (((phiMode C q V 1 i m - c • 1) ^ p) v) := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih, LinearMap.sub_apply,
        LinearMap.sub_apply, map_sub, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        End.one_apply, End.one_apply]
      congr 1
      rw [phiMode, Units.val_one, one_mul]
      exact smul_toRestrict V _ _ _
  rw [h, LinearEquiv.map_eq_zero_iff]

/-- **The ℓ-weight spaces of a restriction** are the eigenspaces of the modes at zero. -/
theorem lWeightSpace_restrict (Ψ : I → PowerSeries ℂ) :
    Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V) Ψ =
      (plusSpace C q V Ψ).map (toRestrict V : V →ₗ[ℂ] QuantumAffine.Borel.restrict C q V) := by
  ext w
  obtain ⟨v, rfl⟩ := (toRestrict V).surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Borel.lWeightSpace,
    Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab => ?_)]
  · simp only [iSup_pos (hφ _ _), plusSpace, Submodule.mem_iInf,
      mem_genEigenspace_restrict V hφ]
    refine ⟨fun ⟨p, hp⟩ x => (End.genEigenspace _ _).monotone le_top (hp x.1 x.2),
      fun h => ⟨finrank ℂ V, fun i m =>
        End.genEigenspace_le_genEigenspace_finrank _ _ ⊤ (h (i, m))⟩⟩
  · exact iInf_mono fun i => iInf_mono fun m => iSup_mono fun h =>
      (End.genEigenspace _ _).monotone (Nat.cast_le.2 hab)

/-- **The q-character of a restriction** is the q-character with each monomial replaced by its
ℓ-weight. -/
theorem qCharacter_restrict (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Borel.qCharacter C q (QuantumAffine.Borel.restrict C q V) =
      ∑ m ∈ (QuantumAffine.qCharacter C q V).coeff.support,
        (QuantumAffine.qCharacter C q V).coeff m • lClass (monomialLWeight C q m) := by
  classical
  funext Ψ
  rw [Borel.qCharacter, lWeightSpace_restrict V hφ,
    LinearEquiv.finrank_map_eq (toRestrict V), Finset.sum_apply]
  simp only [Pi.smul_apply, Borel.lClass, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : ∃ m, Ψ = monomialLWeight C q m
  · obtain ⟨m, rfl⟩ := hm
    rw [finrank_plusSpace_monomialLWeight hC V.typeOne hq,
      Finset.sum_eq_single m
        (fun b _ hb => if_neg fun h => hb (monomialLWeight_injective hq h).symm)
        fun h => by simp [Finsupp.notMem_support_iff.1 h], if_pos rfl]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h => hm ⟨b, h⟩]
    by_contra h
    refine hm (exists_monomial_of_plusSpace_ne_bot hC V.typeOne hq fun h0 => h ?_)
    rw [h0, finrank_bot, Nat.cast_zero]

end GarsideBaxter.Baxter
