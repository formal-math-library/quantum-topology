/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WittenVolume.MatrixAverage
import Mathlib.Analysis.Matrix.Order

/-!
# Compact groups of linear maps act by isometries

## Main results

* `KTheory.exists_isometric_coordinates`: coordinates in which a compact group acts by isometries.
-/

open Matrix MeasureTheory Topology
open scoped ComplexOrder MatrixOrder

namespace KTheory

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]

/-- **A compact group of linear maps acts by isometries** in suitable coordinates. -/
theorem exists_isometric_coordinates (hK : ∀ k : K, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v) {n : ℕ}
    (e : V ≃L[ℝ] (Fin n → ℝ)) :
    ∃ e' : V ≃L[ℝ] (Fin n → ℝ), ∀ (k : K) v, e' (k • v) ⬝ᵥ e' (k • v) = e' v ⬝ᵥ e' v := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : IsProbabilityMeasure (Measure.haarMeasure (G := K) ⊤) := ⟨Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure (Measure.haarMeasure (G := K) ⊤).inv := ⟨by simp⟩
  choose f hf using hK
  let r (k : K) : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ f k ∘ₗ e.symm.toLinearMap)
  have hr (k : K) (v : V) : r k *ᵥ e v = e (k • v) := by
    rw [LinearMap.toMatrix'_mulVec]
    simp [hf]
  have hext {M N : Matrix (Fin n) (Fin n) ℝ} (h : ∀ v, M *ᵥ e v = N *ᵥ e v) : M = N :=
    Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h (e.symm x))
  let π : K →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun k => (r k).map Complex.ofRealHom
      map_one' := by
        rw [show r 1 = 1 from hext fun v => by rw [hr, one_smul, one_mulVec],
          Matrix.map_one _ (map_zero _) (map_one _)]
      map_mul' := fun k l => by
        rw [show r (k * l) = r k * r l from hext fun v => by
          rw [hr, mul_smul, ← mulVec_mulVec, hr, hr], Matrix.map_mul] }
  have hπ : Continuous π := by
    refine continuous_matrix fun i j => Complex.continuous_ofReal.comp ?_
    have h : (fun k => r k i j) = fun k => e (k • e.symm (Pi.single j 1)) i := funext fun k => by
      rw [← hr, e.apply_symm_apply, mulVec_single_one, col_apply]
    rw [h]
    exact (continuous_apply i).comp (e.continuous.comp (continuous_id.smul continuous_const))
  obtain ⟨H, hH, hHi⟩ := WittenVolume.exists_invariant_form (Measure.haarMeasure ⊤).inv hπ
  -- the real part of the invariant form
  let R : Matrix (Fin n) (Fin n) ℝ := H.map Complex.reCLM
  let c (x : Fin n → ℝ) : Fin n → ℂ := fun i => x i
  have hR (x : Fin n → ℝ) : x ⬝ᵥ R *ᵥ x = (star (c x) ⬝ᵥ H *ᵥ c x).re := by
    simp [R, c, dotProduct, mulVec, Finset.mul_sum]
  have hRp : R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      have h := congrArg Complex.re (congrFun (congrFun hH.isHermitian i) j)
      simpa [R] using h
    · have h := hH.dotProduct_mulVec_pos (x := c x) fun h => hx (funext fun i => by
        simpa [c] using congrFun h i)
      rw [star_trivial, hR]
      exact (Complex.pos_iff.1 h).1
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hRp.posSemidef.nonneg
  have hBu : IsUnit B := by
    have h := hRp.isUnit
    rw [hB, Matrix.isUnit_iff_isUnit_det, det_mul] at h
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h)
  have hq (x : Fin n → ℝ) : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = (star (c x) ⬝ᵥ H *ᵥ c x).re := by
    rw [← hR, hB, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, ← mulVec_mulVec]
    rfl
  refine ⟨e.trans (B.toLinearEquiv' hBu.invertible).toContinuousLinearEquiv, fun k v => ?_⟩
  have hc : c (e (k • v)) = π k *ᵥ c (e v) := by
    rw [← hr]
    funext i
    simp [c, π, mulVec, dotProduct]
  refine (hq (e (k • v))).trans (Eq.trans ?_ (hq (e v)).symm)
  rw [hc, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hHi]

end KTheory
