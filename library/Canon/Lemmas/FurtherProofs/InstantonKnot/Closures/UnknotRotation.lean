/-
The rotation of the three-sphere about the unknot.
-/
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry.Tubes

/-!
# The rotation about the unknot

In the complex coordinates `(z, w)` of the three-sphere the unknot is the circle `w = 0`.  The
rotation of `w` fixes it and turns its tubes.

## Main definitions and results

* `InstantonKnot.turnSphere`: the rotation.
* `InstantonKnot.turnSphere_narrowTube`: the rotation of a tube.
-/

open scoped Manifold ContDiff
open Set Knot Knot.SphereTube SeibergWitten.TorsionSide.Unknot

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The rotation of the second complex coordinate. -/
private def turnPair (c : ℂ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1, (c * wCoord x).re, (c * wCoord x).im]

private theorem turnPair_mem (c : Circle) (x : S3) :
    turnPair c x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h1 := norm_sq_add_norm_sq x
  have h2 : ‖(c : ℂ) * wCoord x‖ ^ 2 = ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  rw [← h2, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  refine Eq.trans ?_ h1
  simp only [Real.norm_eq_abs, sq_abs, zCoord, turnPair]
  simp
  ring

/-- The rotation of the three-sphere about the unknot. -/
def turnSphere (c : Circle) (x : S3) : S3 := ⟨turnPair c x, turnPair_mem c x⟩

theorem zCoord_turnSphere (c : Circle) (x : S3) :
    zCoord (turnSphere c x : EuclideanSpace ℝ (Fin 4)) = zCoord x := rfl

theorem wCoord_turnSphere (c : Circle) (x : S3) :
    wCoord (turnSphere c x : EuclideanSpace ℝ (Fin 4)) = c * wCoord x := rfl

theorem turnSphere_one (x : S3) : turnSphere 1 x = x := ext_coord rfl (one_mul _)

theorem turnSphere_mul (b c : Circle) (x : S3) :
    turnSphere (b * c) x = turnSphere b (turnSphere c x) := ext_coord rfl (mul_assoc _ _ _)

private theorem contDiff_wCoord : ContDiff ℝ ∞ wCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)

/-- The second complex coordinate is smooth. -/
theorem contMDiff_wCoord :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : S3 => wCoord (x : EuclideanSpace ℝ (Fin 4)) :=
  contDiff_wCoord.contMDiff.comp contMDiff_coe_sphere

/-- The rotation is smooth. -/
theorem contMDiff_turnSphere :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × S3 => turnSphere p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => turnPair q.1 q.2 := by
    have hw : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.1 * wCoord q.2 :=
      contDiff_fst.mul (contDiff_wCoord.comp contDiff_snd)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd
    · exact Complex.reCLM.contDiff.comp hw
    · exact Complex.imCLM.contDiff.comp hw
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 4)) ∞
      fun p : Circle × S3 => ((p.1 : ℂ), (p.2 : EuclideanSpace ℝ (Fin 4))) :=
    (Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd)
  exact (h1.contMDiff.comp h2).codRestrict_sphere fun p => turnPair_mem p.1 p.2

/-- The rotation of a tube of the unknot. -/
theorem turnSphere_narrowTube (c : Circle) (i : Fin 1) (t : ℝ) (w : ℂ) :
    turnSphere c (narrowTube i (t, w)) = narrowTube i (t, c * w) := by
  have h1 : radialShrink 4 (c * w) = c * radialShrink 4 w := by
    rw [radialShrink, radialShrink, Complex.normSq_mul, Complex.normSq_eq_norm_sq (c : ℂ),
      Circle.norm_coe, one_pow, one_mul, mul_smul_comm]
  rw [narrowTube_apply, narrowTube_apply, h1]
  refine ext_coord ?_ ?_
  · rw [zCoord_turnSphere, zCoord_tubeMap, zCoord_tubeMap, norm_mul, Circle.norm_coe, one_mul]
  · rw [wCoord_turnSphere, wCoord_tubeMap, wCoord_tubeMap, norm_mul, Circle.norm_coe, one_mul,
      mul_left_comm]

/-- The unknot is the circle `w = 0`. -/
theorem mem_carrier_unknot_iff (x : S3) :
    x ∈ Knot.unknot.toSphere.carrier ↔ wCoord (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  rw [OpenBook.carrier_unknot_toSphere, wCoord, Complex.mk_eq_add_mul_I]
  exact Iff.rfl

end FurtherProofs.InstantonKnot

end
