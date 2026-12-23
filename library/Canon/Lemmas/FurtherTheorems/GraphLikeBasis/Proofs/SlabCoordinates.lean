/-
Coordinates of the plane as coordinates of space.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding

/-!
# Coordinates of the plane on space

A smooth injective map of the plane with positive Jacobian, together with the heights, makes
positive coordinates of space.  So do scalings along the axes with factors of positive product.

## Main results

* `FurtherTheorems.GraphLikeBasis.isPositiveEmbedding_slabMap`
* `FurtherTheorems.GraphLikeBasis.isPositiveEmbedding_scale`
-/

noncomputable section

open Function Module
open Canon.BHMVPlanar (slabMap)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open FurtherTheorems.IntegralForm (isPositiveEmbedding_iff)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

section Slab

variable {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)

/-- The place in the plane under a point of space. -/
def planePlace : Space →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- A map of the plane on space, written along the axes. -/
theorem slabMap_eq_sum (G : ℝ × ℝ → ℝ × ℝ) : slabMap G = fun p : Space =>
    (G (planePlace p)).1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (G (planePlace p)).2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (1 / 2 + 2 * p 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext p k
  fin_cases k <;> simp [slabMap, planePlace]

include hG

/-- A smooth map of the plane gives a smooth map of space. -/
theorem contDiff_slabMap : ContDiff ℝ ∞ (slabMap G) := by
  have h := hG.comp planePlace.contDiff
  rw [slabMap_eq_sum]
  exact ((h.fst.smul contDiff_const).add (h.snd.smul contDiff_const)).add
    ((contDiff_const.add (contDiff_const.mul
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff)).smul contDiff_const)

/-- The derivative is that of the map of the plane, and doubles the heights. -/
theorem fderiv_slabMap (p v : Space) : fderiv ℝ (slabMap G) p v =
    (fderiv ℝ G (planePlace p) (planePlace v)).1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (fderiv ℝ G (planePlace p) (planePlace v)).2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (2 * v 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have h := (hG.differentiable (by simp) (planePlace p)).hasFDerivAt.comp p planePlace.hasFDerivAt
  have h2 := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt (x := p)).const_mul 2
  have key := ((h.fst.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h.snd.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      ((h2.const_add (1 / 2)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [slabMap_eq_sum]
  exact (congrArg (fun A : Space →L[ℝ] Space => A v) key.fderiv).trans (by simp)

/-- **Positive coordinates of the plane** make positive coordinates of space. -/
theorem isPositiveEmbedding_slabMap (hi : Injective G)
    (hd : ∀ x, 0 < (fderiv ℝ G x (1, 0)).1 * (fderiv ℝ G x (0, 1)).2 -
      (fderiv ℝ G x (0, 1)).1 * (fderiv ℝ G x (1, 0)).2) :
    IsPositiveEmbedding (Canon.standardOrientation 3) (slabMap G) := by
  rw [← Manifold.Orientation.toOther_euclidean]
  refine isPositiveEmbedding_iff.2 ⟨(contDiff_slabMap hG).contMDiff, fun p q h => ?_, fun x => ?_⟩
  · have hk : ∀ k : Fin 3, slabMap G p k = slabMap G q k := fun k => by rw [h]
    have e := hi (Prod.ext (hk 0) (hk 1) : G (p 0, p 1) = G (q 0, q 1))
    ext k
    fin_cases k
    exacts [congrArg Prod.fst e, congrArg Prod.snd e, by simpa [slabMap] using hk 2]
  · refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, fderiv_slabMap hG]
    have := hd (planePlace x)
    simp [planePlace] at this ⊢
    linarith

end Slab

/-- Space scaled along the axes by factors of positive product, and moved, is positively
embedded. -/
theorem isPositiveEmbedding_scale {s : Fin 3 → ℝ} (hs : 0 < s 0 * s 1 * s 2) {ψ : Space → Space}
    {c : Fin 3 → ℝ} (hψ : ∀ p k, ψ p k = c k + s k * p k) :
    IsPositiveEmbedding (Canon.standardOrientation 3) ψ := by
  have e : ψ = fun p : Space => WithLp.toLp 2 c +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal s) p := funext fun p => by
    ext k
    simp [hψ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  have hd : ∀ x, fderiv ℝ ψ x = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal s) := fun x => by
    rw [e]
    exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal s)).hasFDerivAt (x := x)).const_add
      _).fderiv
  have h0 : ∀ k, s k ≠ 0 := fun k hk => hs.ne' (by fin_cases k <;> simp_all)
  rw [← Manifold.Orientation.toOther_euclidean]
  refine isPositiveEmbedding_iff.2 ⟨?_, fun p q h => ?_, fun x => ?_⟩
  · rw [e]
    exact (contDiff_const.add (ContinuousLinearMap.contDiff _)).contMDiff
  · ext k
    have := congrArg (fun z : Space => z k) h
    simpa [hψ, h0 k] using this
  · refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    rw [hd, Basis.det_apply, Matrix.det_fin_three]
    simpa [Basis.toMatrix_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal] using hs

end FurtherTheorems.GraphLikeBasis

end
