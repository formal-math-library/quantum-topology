/-
Filtered complexes: the differential zero and a complex concentrated in one degree.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Grid.FilteredGraded
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Filtered complexes: small examples

* `Grid.IsFilteredComplex.zero_differential`: a filtered complex stays one when its differential
  is replaced by zero.
* `Grid.isFilteredComplex_concentrated`: a module over the polynomial ring in no variables,
  placed in degree `0`, with all levels equal to the whole module and the differential zero, is a
  filtered complex.
* `Grid.not_finite_finsupp_nat`: the free module on countably many generators is not finitely
  generated.
-/

universe u v w w'

namespace Grid

section Complex

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ k) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ k) M} {d : M →ₗ[MvPolynomial σ k] M}

/-- A filtered complex stays a filtered complex when its differential is replaced by zero. -/
theorem IsFilteredComplex.zero_differential (h : IsFilteredComplex g grade level d) :
    IsFilteredComplex g grade level 0 where
  weight_nonneg := h.weight_nonneg
  grade_isInternal := h.grade_isInternal
  C_smul_mem_grade := h.C_smul_mem_grade
  X_smul_mem_grade := h.X_smul_mem_grade
  level_mono := h.level_mono
  X_smul_mem_level := h.X_smul_mem_level
  exists_level_eq_top := h.exists_level_eq_top
  level_le_iSup_inf_grade := h.level_le_iSup_inf_grade
  d_mem_level s m _ := by
    rw [LinearMap.zero_apply]
    exact zero_mem _
  d_mem_grade e m _ := by
    rw [LinearMap.zero_apply]
    exact zero_mem _
  d_comp_d := by rw [LinearMap.zero_comp]

end Complex

section Concentrated

variable {k : Type u} [CommRing k] {ι : Type w'}

/-- A module over the polynomial ring in no variables, placed in degree `0`, with every level
equal to the whole module and the differential zero, is a filtered complex. -/
theorem isFilteredComplex_concentrated (M : Type v) [AddCommGroup M]
    [Module (MvPolynomial Empty k) M] (g : Empty → ι → ℚ) :
    IsFilteredComplex g (fun e : ℤ => if e = 0 then (⊤ : AddSubgroup M) else ⊥)
      (fun _ => (⊤ : Submodule (MvPolynomial Empty k) M)) 0 where
  weight_nonneg i := i.elim
  grade_isInternal := isInternal_ite_top M 0
  C_smul_mem_grade a e m hm := by
    by_cases he : e = 0
    · simp [he]
    · simp only [he, if_false, AddSubgroup.mem_bot] at hm ⊢
      rw [hm, smul_zero]
  X_smul_mem_grade i := i.elim
  level_mono _ _ _ := le_rfl
  X_smul_mem_level i := i.elim
  exists_level_eq_top := ⟨0, fun _ _ => rfl⟩
  level_le_iSup_inf_grade s := by
    refine le_trans ?_ (le_iSup _ 0)
    simp
  d_mem_level _ _ _ := trivial
  d_mem_grade e m _ := by
    rw [LinearMap.zero_apply]
    exact zero_mem _
  d_comp_d := by rw [LinearMap.zero_comp]

/-- The free module on countably many generators over a non-zero ring is not finitely
generated. -/
theorem not_finite_finsupp_nat (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Module.Finite R (ℕ →₀ R) :=
  Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := R) (ι := ℕ))

end Concentrated

end Grid
