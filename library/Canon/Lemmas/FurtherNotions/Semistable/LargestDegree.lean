/-
The largest subbundle of largest degree of a vector bundle on a curve.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Action

/-!
# Subbundles of largest degree

The degree of a subbundle of a vector bundle on a curve minus a multiple of its rank has a largest
value, and among the subbundles with this value one contains all others. On a finite extension the
largest value grows by the degree of the extension only.

## Main results

* `FurtherNotions.Semistable.exists_largest`
* `FurtherNotions.Semistable.bundleDegree_restrict_pull_le`
-/

open AlgebraicSet CurveField Module

universe u

namespace FurtherNotions.Semistable

section Largest

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
  {L : Place k K → Submodule k V}

/-- **The largest subbundle** for the degree minus a multiple of the rank. -/
theorem exists_largest (hL : IsLatticeFamily L) (μ : ℚ) : ∃ U : Submodule K V, ∀ W : Submodule K V,
    (bundleDegree (restrict L W) : ℚ) - μ * finrank K W ≤
        bundleDegree (restrict L U) - μ * finrank K U ∧
      ((bundleDegree (restrict L W) : ℚ) - μ * finrank K W =
        bundleDegree (restrict L U) - μ * finrank K U → W ≤ U) := by
  let n := finrank K V
  let g (W : Submodule K V) : ℤ := μ.den * bundleDegree (restrict L W) - μ.num * finrank K W
  have hg (W : Submodule K V) :
      (g W : ℚ) = μ.den * ((bundleDegree (restrict L W) : ℚ) - μ * finrank K W) := by
    have h := μ.den_mul_eq_num
    simp only [g]
    push_cast
    rw [← h]
    ring
  have hden : (0 : ℚ) < μ.den := Nat.cast_pos.2 μ.den_pos
  obtain ⟨C, hC⟩ := exists_forall_bundleDegree_restrict_le hL
  obtain ⟨_, ⟨U, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z ↦ ∃ W : Submodule K V, g W * (n + 1) + finrank K W = z)
    ⟨(μ.den * |C| + |μ.num| * n) * (n + 1) + n, by
      rintro _ ⟨W, rfl⟩
      have h1 : (finrank K W : ℤ) ≤ n := mod_cast W.finrank_le
      have h2 : (μ.den : ℤ) * bundleDegree (restrict L W) ≤ μ.den * |C| :=
        mul_le_mul_of_nonneg_left ((hC W).trans (le_abs_self C)) (Nat.cast_nonneg _)
      have h3 : -(μ.num * finrank K W : ℤ) ≤ |μ.num| * n :=
        (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          (by rwa [Nat.abs_cast]) (abs_nonneg _)))
      exact add_le_add (mul_le_mul_of_nonneg_right (by simp only [g]; linarith) (by positivity)) h1⟩
    ⟨_, ⊤, rfl⟩
  have h0 (W) : g W * (n + 1) + finrank K W ≤ g U * (n + 1) + finrank K U := hmax _ ⟨W, rfl⟩
  have h1 (W) : g W ≤ g U := by
    by_contra! h
    have h2 : (finrank K U : ℤ) ≤ n := mod_cast U.finrank_le
    have h3 := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 h) (by positivity : (0 : ℤ) ≤ n + 1)
    have h4 := h0 W
    have h5 : (0 : ℤ) ≤ finrank K W := Nat.cast_nonneg _
    linarith
  refine ⟨U, fun W ↦ ⟨?_, fun hW ↦ ?_⟩⟩
  · refine le_of_mul_le_mul_left ?_ hden
    rw [← hg, ← hg]
    exact_mod_cast h1 W
  have hW' : g W = g U := by
    have h := congrArg (μ.den * · : ℚ → ℚ) hW
    simp only [← hg] at h
    exact_mod_cast h
  have h3 := bundleDegree_add_le hL W U
  have h4 : (finrank K ↥(W ⊔ U) : ℤ) + finrank K ↥(W ⊓ U) = finrank K W + finrank K U :=
    mod_cast Submodule.finrank_sup_add_finrank_inf_eq W U
  have h5 : g (W ⊔ U) = g U := le_antisymm (h1 _) <| by
    have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg μ.den : (0 : ℤ) ≤ _)
    have h7 := congrArg (μ.num * ·) h4
    have h8 := h1 (W ⊓ U)
    simp only [g, mul_add] at h6 h7 h8 hW' ⊢
    linarith
  have h6 := h0 (W ⊔ U)
  rw [h5, add_le_add_iff_left, Nat.cast_le] at h6
  exact (Submodule.eq_of_le_of_finrank_le (le_sup_right : U ≤ W ⊔ U) h6).symm ▸ le_sup_left

end Largest

section Galois

variable {k K K' V n : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [Fintype n]
  {L : Place k K → Submodule k V}

/-- The largest value on a Galois extension. -/
theorem bundleDegree_restrict_pull_coordMap_le [CharZero k] [FiniteDimensional K V] [IsGalois K K']
    (hL : IsLatticeFamily L) (b : Basis n K V) {μ c : ℚ}
    (h : ∀ W : Submodule K V, (bundleDegree (restrict L W) : ℚ) ≤ c + μ * finrank K W)
    (U : Submodule K' (n → K')) :
    (bundleDegree (restrict (pull (coordMap K' b) L) U) : ℚ) ≤
      finrank K K' * (c + μ * finrank K' U) := by
  have := isCurveField_of_finiteDimensional k K K'
  have hι := isBaseChange_coordMap K' b
  obtain ⟨X, hX⟩ := exists_largest (hL.pull hι) (finrank K K' * μ)
  have hX' (σ : K' ≃ₐ[K] K') (u) (hu : u ∈ X) : σ ∘ u ∈ X := by
    obtain ⟨h1, h2⟩ := bundleDegree_restrict_conjugate hL b σ.symm X
    refine (hX _).2 (by rw [h1, h2]) (mem_conjugate.2 ?_)
    rwa [show σ.symm ∘ σ ∘ u = u from funext fun i => σ.symm_apply_apply _]
  set W := (X.restrictScalars K).comap (coordMap K' b)
  have h1 := bundleDegree_restrict_pull hL hι W
  have h2 : finrank K' (Submodule.span K' (coordMap K' b '' W)) = finrank K W := by
    simpa using finrank_eq_card_basis ((isBaseChange_subspaceMap hι W).basis (finBasis K W))
  rw [span_image_comap b hX'] at h1 h2
  have h3 := (hX U).1
  have h4 := mul_le_mul_of_nonneg_left (h W) (Nat.cast_nonneg (finrank K K') : (0 : ℚ) ≤ _)
  rw [h1, h2] at h3
  push_cast at h3
  linarith

end Galois

section Cover

variable {k K : Type*} {K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [FiniteDimensional K K'] [IsCurveField k K] [IsAlgClosed k]
  {V V' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [AddCommGroup V']
  [Module k V'] [Module K V'] [Module K' V'] [IsScalarTower k K' V'] [IsScalarTower K K' V']
  [FiniteDimensional K V] {L : Place k K → Submodule k V} {ι : V →ₗ[K] V'}

/-- **The largest value on a finite extension.** -/
theorem bundleDegree_restrict_pull_le [CharZero k] (hL : IsLatticeFamily L)
    (hι : IsBaseChange K' ι) {μ c : ℚ}
    (h : ∀ W : Submodule K V, (bundleDegree (restrict L W) : ℚ) ≤ c + μ * finrank K W)
    (U : Submodule K' V') :
    (bundleDegree (restrict (pull ι L : Place k K' → Submodule k V') U) : ℚ) ≤
      finrank K K' * (c + μ * finrank K' U) := by
  have := isCurveField_of_finiteDimensional k K K'
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨K'', _, _, _, _, _, _, _, _, _⟩ := exists_isGalois k K K'
  have : FiniteDimensional K' K'' := .right K K' K''
  let b := finBasis K V
  have hι' := isBaseChange_coordMap K'' (hι.basis b)
  have h1 : (pull (coordMap K'' (hι.basis b)) (pull ι L) : Place k K'' → Submodule k _) =
      pull (coordMap K'' b) L := by
    rw [pull_pull]
    congr 1
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, coordMap_apply,
      hι.basis_repr_comp_apply, ← IsScalarTower.algebraMap_apply, coordMap_apply]
  have : FiniteDimensional K' V' := Module.Finite.equiv hι.equiv
  have h2 := bundleDegree_restrict_pull (hL.pull hι) hι' U
  have h3 := bundleDegree_restrict_pull_coordMap_le (K' := K'') hL b h
    (Submodule.span K'' (coordMap K'' (hι.basis b) '' U))
  have h4 : finrank K'' (Submodule.span K'' (coordMap K'' (hι.basis b) '' U)) = finrank K' U := by
    simpa using finrank_eq_card_basis ((isBaseChange_subspaceMap hι' U).basis (finBasis K' U))
  rw [← h1, h2, h4, ← finrank_mul_finrank K K' K''] at h3
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 finrank_pos : (0 : ℚ) < finrank K' K'')
  push_cast at h3
  linarith

end Cover

end FurtherNotions.Semistable
