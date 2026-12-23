/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ExteriorMonomials

/-!
# Levels in an exterior algebra

If each vector of a basis has a level, then the sums of the levels filter the exterior algebra.

## Main definitions

* `FurtherNotions.OblomkovRozansky.vectorLevel`: the vectors with at least a given level.
* `FurtherNotions.OblomkovRozansky.exteriorLevel`: the elements of the exterior algebra with at least a
  given level.
-/

noncomputable section

open FurtherTheory.ExteriorMonomial

namespace FurtherNotions.OblomkovRozansky

variable {M I : Type*} [AddCommGroup M] [Module ℂ M]

/-- The combinations of the vectors of a basis with at least a given level. -/
def vectorLevel (b : Module.Basis I ℂ M) (ℓ : I → ℤ) (j : ℤ) : Submodule ℂ M :=
  Submodule.span ℂ (b '' {a | j ≤ ℓ a})

theorem basis_mem_vectorLevel {b : Module.Basis I ℂ M} {ℓ : I → ℤ} {j : ℤ} {a : I} (h : j ≤ ℓ a) :
    b a ∈ vectorLevel b ℓ j :=
  Submodule.subset_span ⟨a, h, rfl⟩

theorem mem_vectorLevel {b : Module.Basis I ℂ M} {ℓ : I → ℤ} {j : ℤ} {v : M}
    (h : ∀ a, b.repr v a ≠ 0 → j ≤ ℓ a) : v ∈ vectorLevel b ℓ j :=
  (Module.Basis.mem_span_image _).2 fun a ha => h a (Finsupp.mem_support_iff.1 ha)

/-- The sum of the absolute values of the levels. -/
def levelBound [Fintype I] (ℓ : I → ℤ) : ℕ :=
  ∑ a, (ℓ a).natAbs

theorem abs_sum_le_levelBound [Fintype I] (ℓ : I → ℤ) (A : Finset I) :
    |∑ a ∈ A, ℓ a| ≤ levelBound ℓ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [levelBound, Nat.cast_sum]
  simp only [Int.natCast_natAbs]
  exact Finset.sum_le_univ_sum_of_nonneg fun a => abs_nonneg _

variable [LinearOrder I]

/-- The combinations of the monomials whose levels have at least a given sum. -/
def exteriorLevel (b : Module.Basis I ℂ M) (ℓ : I → ℤ) (k : ℤ) :
    Submodule ℂ (ExteriorAlgebra ℂ M) :=
  Submodule.span ℂ (b.ExteriorAlgebra '' {A | k ≤ ∑ a ∈ A, ℓ a})

variable {b : Module.Basis I ℂ M} {ℓ : I → ℤ} {j k : ℤ}

theorem basis_mem_exteriorLevel {A : Finset I} (h : k ≤ ∑ a ∈ A, ℓ a) :
    b.ExteriorAlgebra A ∈ exteriorLevel b ℓ k :=
  Submodule.subset_span ⟨A, h, rfl⟩

theorem le_sum_of_mem_exteriorLevel {w : ExteriorAlgebra ℂ M} (hw : w ∈ exteriorLevel b ℓ k)
    {A : Finset I} (hA : b.ExteriorAlgebra.repr w A ≠ 0) : k ≤ ∑ a ∈ A, ℓ a :=
  (Module.Basis.mem_span_image _).1 hw (Finsupp.mem_support_iff.2 hA)

theorem exteriorLevel_anti (h : j ≤ k) : exteriorLevel b ℓ k ≤ exteriorLevel b ℓ j :=
  Submodule.span_mono (Set.image_mono fun _ hA => h.trans hA)

theorem exteriorLevel_eq_top [Fintype I] (h : k ≤ -levelBound ℓ) : exteriorLevel b ℓ k = ⊤ := by
  refine top_le_iff.1 (b.ExteriorAlgebra.span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨A, rfl⟩
  exact ⟨A, h.trans (abs_le.1 (abs_sum_le_levelBound ℓ A)).1, rfl⟩

theorem exteriorLevel_eq_bot [Fintype I] (h : levelBound ℓ < k) : exteriorLevel b ℓ k = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨A, hA, rfl⟩
  exact absurd (h.trans_le hA) (not_lt.2 (abs_le.1 (abs_sum_le_levelBound ℓ A)).2)

/-- A linear map that raises the levels of the monomials raises all levels. -/
theorem apply_mem_exteriorLevel {f : ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M}
    (hf : ∀ A, f (b.ExteriorAlgebra A) ∈ exteriorLevel b ℓ (j + ∑ a ∈ A, ℓ a))
    {w : ExteriorAlgebra ℂ M} (hw : w ∈ exteriorLevel b ℓ k) : f w ∈ exteriorLevel b ℓ (j + k) := by
  have h : exteriorLevel b ℓ k ≤ (exteriorLevel b ℓ (j + k)).comap f := Submodule.span_le.2 <| by
    rintro _ ⟨A, hA, rfl⟩
    exact exteriorLevel_anti (add_le_add_right hA j) (hf A)
  exact h hw

/-- The multiplication by a vector adds its level. -/
theorem ι_mul_mem_exteriorLevel {v : M} (hv : v ∈ vectorLevel b ℓ j) {w : ExteriorAlgebra ℂ M}
    (hw : w ∈ exteriorLevel b ℓ k) : ExteriorAlgebra.ι ℂ v * w ∈ exteriorLevel b ℓ (j + k) := by
  refine apply_mem_exteriorLevel (f := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)) (fun A => ?_) hw
  have h : vectorLevel b ℓ j ≤ (exteriorLevel b ℓ (j + ∑ a ∈ A, ℓ a)).comap
      (LinearMap.mulRight ℂ (b.ExteriorAlgebra A) ∘ₗ ExteriorAlgebra.ι ℂ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    show ExteriorAlgebra.ι ℂ (b a) * b.ExteriorAlgebra A ∈ exteriorLevel b ℓ (j + ∑ a ∈ A, ℓ a)
    rw [ι_mul_basis]
    split_ifs with h
    · exact zero_mem _
    · refine Submodule.smul_mem _ _ (basis_mem_exteriorLevel ?_)
      rw [Finset.sum_insert h]
      exact add_le_add_left ha _
  exact h hv

/-- The contraction with a linear form subtracts the levels of the vectors on which it does not
vanish. -/
theorem contractLeft_mem_exteriorLevel [Fintype I] {φ : Module.Dual ℂ M}
    (hφ : ∀ a, φ (b a) ≠ 0 → ℓ a ≤ -j) {w : ExteriorAlgebra ℂ M} (hw : w ∈ exteriorLevel b ℓ k) :
    CliffordAlgebra.contractLeft φ w ∈ exteriorLevel b ℓ (j + k) := by
  refine apply_mem_exteriorLevel (f := CliffordAlgebra.contractLeft φ) (fun A => ?_) hw
  rw [← b.sum_dual_apply_smul_coord φ, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, contractLeft_basis]
  by_cases h : φ (b a) = 0
  · rw [h, zero_smul]
    exact zero_mem _
  · split_ifs with ha
    · refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (basis_mem_exteriorLevel ?_))
      have h1 := Finset.add_sum_erase A ℓ ha
      have h2 := hφ a h
      omega
    · rw [smul_zero]
      exact zero_mem _

/-- The sign of the exterior degree keeps the level. -/
theorem involute_mem_exteriorLevel {w : ExteriorAlgebra ℂ M} (hw : w ∈ exteriorLevel b ℓ k) :
    CliffordAlgebra.involute w ∈ exteriorLevel b ℓ k := by
  have h := apply_mem_exteriorLevel (j := 0) (f := CliffordAlgebra.involute.toLinearMap)
    (fun A => ?_) hw
  · rwa [zero_add] at h
  · rw [AlgHom.toLinearMap_apply, involute_basis, zero_add]
    exact Submodule.smul_mem _ _ (basis_mem_exteriorLevel le_rfl)

/-- A map that keeps the levels of the vectors keeps those of the exterior algebra. -/
theorem map_mem_exteriorLevel {g : M →ₗ[ℂ] M} (hg : ∀ a, g (b a) ∈ vectorLevel b ℓ (ℓ a))
    {w : ExteriorAlgebra ℂ M} (hw : w ∈ exteriorLevel b ℓ k) :
    ExteriorAlgebra.map g w ∈ exteriorLevel b ℓ k := by
  have h := apply_mem_exteriorLevel (j := 0) (f := (ExteriorAlgebra.map g).toLinearMap)
    (fun A => ?_) hw
  · rwa [zero_add] at h
  · rw [AlgHom.toLinearMap_apply, zero_add]
    induction A using Finset.induction_on_min with
    | empty =>
      rw [basis_empty, map_one, ← basis_empty b]
      exact basis_mem_exteriorLevel le_rfl
    | insert a A ha ih =>
      rw [basis_insert_min b ha, map_mul, ExteriorAlgebra.map_apply_ι,
        Finset.sum_insert fun h => lt_irrefl _ (ha a h)]
      exact ι_mul_mem_exteriorLevel (hg a) ih

/-- A map that is the identity on the vectors up to higher levels is so on the exterior algebra. -/
theorem map_sub_mem_exteriorLevel {g : M →ₗ[ℂ] M}
    (hg : ∀ a, g (b a) - b a ∈ vectorLevel b ℓ (1 + ℓ a)) {w : ExteriorAlgebra ℂ M}
    (hw : w ∈ exteriorLevel b ℓ k) : ExteriorAlgebra.map g w - w ∈ exteriorLevel b ℓ (1 + k) := by
  refine apply_mem_exteriorLevel (f := (ExteriorAlgebra.map g).toLinearMap - LinearMap.id)
    (fun A => ?_) hw
  rw [LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
  induction A using Finset.induction_on_min with
  | empty =>
    rw [basis_empty, map_one, sub_self]
    exact zero_mem _
  | insert a A ha ih =>
    have h1 := Finset.sum_insert (f := ℓ) fun h => lt_irrefl _ (ha a h)
    have h2 : ExteriorAlgebra.map g (b.ExteriorAlgebra A) ∈ exteriorLevel b ℓ (∑ a ∈ A, ℓ a) := by
      rw [← sub_add_cancel (ExteriorAlgebra.map g _) (b.ExteriorAlgebra A)]
      exact add_mem (exteriorLevel_anti (by omega) ih) (basis_mem_exteriorLevel le_rfl)
    rw [basis_insert_min b ha, map_mul, ExteriorAlgebra.map_apply_ι, h1]
    have h3 : ExteriorAlgebra.ι ℂ (g (b a)) * ExteriorAlgebra.map g (b.ExteriorAlgebra A) -
        ExteriorAlgebra.ι ℂ (b a) * b.ExteriorAlgebra A =
      ExteriorAlgebra.ι ℂ (g (b a) - b a) * ExteriorAlgebra.map g (b.ExteriorAlgebra A) +
        ExteriorAlgebra.ι ℂ (b a) *
          (ExteriorAlgebra.map g (b.ExteriorAlgebra A) - b.ExteriorAlgebra A) := by
      rw [map_sub, sub_mul, mul_sub]
      abel
    rw [h3, ← add_assoc]
    refine add_mem (ι_mul_mem_exteriorLevel (hg a) h2) ?_
    rw [add_comm 1, add_assoc]
    exact ι_mul_mem_exteriorLevel (basis_mem_vectorLevel le_rfl) ih

end FurtherNotions.OblomkovRozansky
