/-
The restriction of a Spin^c structure to a boundary piece with the reversed orientation.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.LinearAlgebra.Orientation

/-!
# Restrictions and the reversal of the orientation of a boundary piece

The complex tangencies along a boundary piece are oriented by the almost complex structure, so
reversing the orientation of the piece reverses their positive normal, and a structure that
restricts to `t` restricts to the conjugate of `t` for the reversed orientation.  This is what
turning a cobordism upside down does to its ends.

## Main results

* `FloerAnalysis.IsPositiveNormal.neg`: the normal for the reversed orientation.
* `FloerAnalysis.RestrictsTo.neg`: the restriction for the reversed orientation.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- The negative of a positive normal is a positive normal for the reversed orientation. -/
theorem IsPositiveNormal.neg
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {v : ∀ y : Y, TangentSpace (𝓡 3) y} (h : IsPositiveNormal oY j J v) :
    IsPositiveNormal (-oY) j J fun y => -v y := by
  intro y
  obtain ⟨h1, h2⟩ := h y
  refine ⟨fun w hw => h1 (-w) ?_, fun b hb0 hb => ?_⟩
  · rw [map_neg, ← hw, map_neg, map_neg, neg_neg]
  · set b' := b.unitsSMul fun i => if i = 0 then (-1 : ℝˣ) else 1 with hb'
    have e0 : b' 0 = v y := by
      rw [hb', Basis.unitsSMul_apply, if_pos rfl, hb0]
      simp
    have e : ∀ i : Fin 3, i ≠ 0 → b' i = b i := fun i hi => by
      rw [hb', Basis.unitsSMul_apply, if_neg hi, one_smul]
    have h3 := h2 b' e0 (by rw [e 1 (by decide), e 2 (by decide)]; exact hb)
    have hr : b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) =
        (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).unitsSMul
          fun i => if (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).symm i = (0 : Fin 3) then -1
            else 1 := by
      refine Basis.eq_of_apply_eq fun i => ?_
      simp [hb', Basis.unitsSMul_apply, Basis.reindex_apply]
    rw [hr, Basis.orientation_unitsSMul] at h3
    have hprod : ∀ {n : ℕ} (hn : n = 3), (∏ i : Fin n,
        if (finCongr hn.symm).symm i = (0 : Fin 3) then (-1 : ℝˣ) else 1)⁻¹ = -1 := by
      rintro n rfl
      simp
    rw [hprod (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)), Module.Ray.units_smul_of_neg _ (by norm_num)] at h3
    rw [Manifold.Orientation.neg_toFun, ← h3]
    exact (_root_.Orientation.neg_neg_eq _).symm

/-- **The restriction for the reversed orientation is the conjugate one.** -/
theorem RestrictsTo.neg [TopologicalSpace.MetrizableSpace Y] {s : SpinCStructure oX}
    {t : Manifold.VectorFieldClass (𝓡 3) Y} (h : RestrictsTo oY j s t) :
    RestrictsTo (-oY) j s (SmoothEulerStructure.conj t) := by
  obtain ⟨hj, S, hS, v, hv, hn, rfl⟩ := h
  exact ⟨hj, S, hS, fun y => -v y, hv.neg, hn.neg,
    (SmoothEulerStructure.conj_mk_eq_mk_neg hv).symm⟩

end FloerAnalysis

end
