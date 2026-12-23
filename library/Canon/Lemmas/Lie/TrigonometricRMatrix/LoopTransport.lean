import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley
import Mathlib.Algebra.Lie.Killing

/-!
# Transport of graded Cayley families

An automorphism of the Lie algebra carries a graded Cayley family for an invariant form that it
preserves to another one, and the generalised eigenspaces of each degree to those of the image.
A nonzero multiple of the form has the same families.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.map`: the family of an automorphism.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.smul`: the family for a multiple of the form.
-/

noncomputable section

open Module Module.End Submodule

namespace LieAlgebra.BelavinDrinfeld

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L} {F : ℤ → Module.End K L}

/-- The image of a grading under an automorphism. -/
def mapGrading (φ : L ≃ₗ⁅K⁆ L) (V : ℤ → Submodule K L) (n : ℤ) : Submodule K L :=
  (V n).map φ.toLinearEquiv.toLinearMap

/-- The conjugate of a family of operators by an automorphism. -/
def conjFamily (φ : L ≃ₗ⁅K⁆ L) (F : ℤ → Module.End K L) (n : ℤ) : Module.End K L :=
  φ.toLinearEquiv.conj (F n)

theorem mem_mapGrading {φ : L ≃ₗ⁅K⁆ L} {n : ℤ} {x : L} :
    x ∈ mapGrading φ V n ↔ φ.symm x ∈ V n := by
  rw [mapGrading, Submodule.mem_map_equiv]
  rfl

theorem conjFamily_apply (φ : L ≃ₗ⁅K⁆ L) (n : ℤ) (x : L) :
    conjFamily φ F n x = φ (F n (φ.symm x)) := rfl

theorem mem_loopEigen_map {φ : L ≃ₗ⁅K⁆ L} {a : K} {n : ℤ} {x : L} :
    x ∈ loopEigen (mapGrading φ V) (conjFamily φ F) a n ↔ φ.symm x ∈ loopEigen V F a n := by
  have hpow : ∀ (k : ℕ) (y : L),
      ((conjFamily φ F n - a • 1) ^ k) y = φ (((F n - a • 1) ^ k) (φ.symm y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      congr 2
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
        map_smul, conjFamily_apply, LieEquiv.symm_apply_apply]
  simp only [loopEigen, Submodule.mem_inf, mem_mapGrading, mem_maxGenEigenspace, hpow,
    map_eq_zero_iff φ φ.injective]

theorem mem_loopOne_map {φ : L ≃ₗ⁅K⁆ L} {n : ℤ} {x : L} :
    x ∈ loopOne (mapGrading φ V) (conjFamily φ F) n ↔ φ.symm x ∈ loopOne V F n :=
  mem_loopEigen_map

theorem mem_loopUpper_map {φ : L ≃ₗ⁅K⁆ L} {n : ℤ} {x : L} :
    x ∈ loopUpper (mapGrading φ V) (conjFamily φ F) n ↔ φ.symm x ∈ loopUpper V F n := by
  have key : loopUpper (mapGrading φ V) (conjFamily φ F) n =
      (loopUpper V F n).map φ.toLinearEquiv.toLinearMap := by
    rw [loopUpper, loopUpper, Submodule.map_iSup]
    congr 1
    funext a
    ext y
    rw [mem_loopEigen_map, Submodule.mem_map_equiv]
    rfl
  rw [key, Submodule.mem_map_equiv]
  rfl

namespace IsLoopCayley

theorem map (hF : IsLoopCayley B N V F) (φ : L ≃ₗ⁅K⁆ L) (hφ : ∀ x y, B (φ x) (φ y) = B x y) :
    IsLoopCayley B N (mapGrading φ V) (conjFamily φ F) where
  grading :=
    { ne_zero := hF.grading.ne_zero
      add_period n := by rw [mapGrading, mapGrading, hF.grading.add_period]
      iSup_eq_top := by
        simp only [mapGrading, ← Submodule.map_iSup, hF.grading.iSup_eq_top, Submodule.map_top,
          LinearEquiv.range]
      lie_mem {m n x y} hx hy := by
        rw [mem_mapGrading] at hx hy ⊢
        rw [LieEquiv.map_lie]
        exact hF.grading.lie_mem hx hy
      form_eq_zero {m n x y} hd hx hy := by
        rw [mem_mapGrading] at hx hy
        rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, hφ]
        exact hF.grading.form_eq_zero hd hx hy }
  map_mem {n x} hx := by
    rw [mem_mapGrading] at hx ⊢
    simpa [conjFamily_apply] using hF.map_mem hx
  lie_map {m n x y} hx hy := by
    rw [mem_mapGrading] at hx hy
    simp only [conjFamily_apply, ← LieEquiv.map_lie, hF.lie_map hx hy]
    congr 1
    simp only [map_add, map_sub, LieEquiv.map_lie, LieEquiv.symm_apply_apply]
  form_map {n x y} hx hy := by
    rw [mem_mapGrading] at hx hy
    have h := hF.form_map hx hy
    rw [← hφ (F n _), ← hφ (φ.symm x) (F (-n) _), ← hφ (φ.symm x) (φ.symm y),
      φ.apply_symm_apply, φ.apply_symm_apply] at h
    simpa [conjFamily_apply] using h
  eventually := by
    obtain ⟨D, hD⟩ := hF.eventually
    refine ⟨D, fun n x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    all_goals rw [mem_mapGrading] at hx
    · rw [conjFamily_apply, (hD n _ hx).1 h, φ.apply_symm_apply]
    · rw [conjFamily_apply, (hD n _ hx).2 h, map_zero]

theorem smul (hF : IsLoopCayley B N V F) (c : K) : IsLoopCayley (c • B) N V F where
  grading :=
    { hF.grading with
      form_eq_zero := fun hd hx hy ↦ by simp [hF.grading.form_eq_zero hd hx hy] }
  map_mem := hF.map_mem
  lie_map := hF.lie_map
  form_map hx hy := by simp [← mul_add, hF.form_map hx hy]
  eventually := hF.eventually

end IsLoopCayley

end LieAlgebra.BelavinDrinfeld

end
