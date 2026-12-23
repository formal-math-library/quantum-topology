/-
A tubular neighbourhood of a knot of the 3-sphere of half the radius.
-/
import Canon.Knot.Quandle
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Half a tubular neighbourhood

Halving the disc coordinate of an oriented tubular neighbourhood of a knot gives another one.

## Main results

* `Published3.halve ν`: the map `(z, w) ↦ ν (z, w/2)`.
* `Published3.isOrientedNeighbourhood_halve`: it is an oriented tubular neighbourhood if `ν` is one.
-/

open Metric Set Knot

noncomputable section

namespace Published3

/-- The map `(z, w) ↦ ν (z, w/2)`. -/
def halve {M : Type*} (ν : Circle × ℂ → M) (p : Circle × ℂ) : M := ν (p.1, p.2 / 2)

/-- The linear map of `ℝ⁴` that halves the last two coordinates. -/
def halveLast : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ
    Matrix.toLin' (Matrix.diagonal ![1, 1, 1 / 2, 1 / 2]) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.symm.toLinearMap)

theorem det_halveLast : halveLast.det = 1 / 4 := by
  rw [halveLast, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_conj,
    LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_four]
  change (1 * 1 * (1 / 2) * (1 / 2) : ℝ) = 1 / 4
  norm_num

theorem halveLast_apply (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    halveLast v i = (![1, 1, 1 / 2, 1 / 2] : Fin 4 → ℝ) i * v i := by
  change (Matrix.toLin' _ (WithLp.ofLp v)) i = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

theorem isOrientedNeighbourhood_halve (h : IsOrientedNeighbourhood k ν) :
    IsOrientedNeighbourhood k (halve ν) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulRight₀ (2 : ℂ)⁻¹ (by simp))).isOpenEmbedding
  core z := by simp [halve, h.core]
  preservesOrientation u h0 hu := by
    have e0 (v) : halveLast v 0 = v 0 := (halveLast_apply v 0).trans (one_mul _)
    have e1 (v) : halveLast v 1 = v 1 := (halveLast_apply v 1).trans (one_mul _)
    have e2 (v) : halveLast v 2 = 1 / 2 * v 2 := halveLast_apply v 2
    have e3 (v) : halveLast v 3 = 1 / 2 * v 3 := halveLast_apply v 3
    have hu' : (halveLast u) 2 ^ 2 + (halveLast u) 3 ^ 2 < 1 := by
      rw [e2, e3]
      nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
    have key := (h.preservesOrientation (halveLast u) (by rwa [e0]) hu').comp
      (ContinuousLinearMap.isOrientationPreservingAt_of_det_pos halveLast
        (by rw [det_halveLast]; norm_num) u)
    refine key.congr ?_
    have hopen : {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} ∈ nhds u :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hu
    filter_upwards [hopen] with v hv
    have hn (w : ℂ) (hw : w.re ^ 2 + w.im ^ 2 < 1) :
        ((discPoint w : closedBall (0 : ℂ) 1) : ℂ) = w := by
      have : ‖w‖ ≤ 1 := by
        rw [← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      simp [discPoint, max_eq_left this]
    have hv' : (1 / 2 * v 2) ^ 2 + (1 / 2 * v 3) ^ 2 < 1 := by
      nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), show v 2 ^ 2 + v 3 ^ 2 < 1 from hv]
    simp only [Function.comp_apply, e0, e1, e2, e3, halve]
    rw [hn _ hv', hn _ hv]
    congr 4
    apply Complex.ext <;> simp <;> ring

end Published3
