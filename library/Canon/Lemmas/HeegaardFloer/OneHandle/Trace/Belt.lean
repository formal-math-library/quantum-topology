/-
The belt sphere of the one-handle on the three-sphere, and the outgoing end of its cobordism.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Orientation

/-!
# The belt sphere and the outgoing end

The sphere of `S² × S¹` over the point `1` is the belt sphere of the handle, and a point of the
outgoing end of the cobordism lies at the top of the cylinder or on the free side of the handle.

## Main results

* `FloerAnalysis.OneHandleTrace.isBeltSphere_belt`: the belt sphere.
* `FloerAnalysis.OneHandleTrace.sidePoint_eq_cyl`,
  `FloerAnalysis.OneHandleTrace.sidePoint_eq_handle`: the places of the points of the outgoing end.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)
open Schoenflies (sphereRetraction)

noncomputable section

namespace FloerAnalysis.OneHandleTrace

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The handle of `S² × S¹` about the belt. -/
def beltMap (q : E1 × sphere (0 : E3) 1) : Space := ofCoords neg (q.1 0, q.2)

theorem sidePoint_beltMap (q : E1 × sphere (0 : E3) 1) :
    sidePoint (beltMap q) = chart neg (handleVec (q.1, q.2.1)) :=
  sidePoint_ofCoords neg _

theorem contMDiff_beltMap : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ beltMap := by
  have := finrank_real_complex_fact'
  refine SphereCircleModel.contMDiff_ofProd.comp (contMDiff_snd.prodMk ?_)
  exact ContMDiff.codRestrict_sphere (E := ℂ) (n := 1) (((contDiff_circleVec _).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contMDiff.comp contMDiff_fst) _

/-- The coordinates about the belt. -/
def southVec (y : Space) : E1 × E3 := handleVec.symm (chartInv neg (sidePoint y))

theorem southVec_beltMap (q : E1 × sphere (0 : E3) 1) : southVec (beltMap q) = (q.1, q.2.1) := by
  rw [southVec, sidePoint_beltMap, chartInv_chart, handleVec.symm_apply_apply]

theorem injective_beltMap : Function.Injective beltMap := fun q q' h => by
  have e := (southVec_beltMap q).symm.trans ((congrArg southVec h).trans (southVec_beltMap q'))
  exact Prod.ext (Prod.ext_iff.1 e).1 (Subtype.ext (Prod.ext_iff.1 e).2)

theorem bijective_mfderiv_beltMap (q : E1 × sphere (0 : E3) 1) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) beltMap q) := by
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E1 × E3) southVec (beltMap q) := by
    refine handleVec.symm.differentiableAt.mdifferentiableAt.comp _
      (((contMDiffAt_chartInv neg ?_).comp _ (contMDiff_sidePoint _)).mdifferentiableAt (by simp))
    rw [sidePoint_beltMap]
    exact one_sub_mul_re_ne_zero _ _
  have hi := UnknotTrace.injective_mfderiv_of_leftInverse
    ((contMDiff_beltMap q).mdifferentiableAt (by simp)) hs
    (Eventually.of_forall southVec_beltMap)
    (UnknotTrace.injective_mfderiv_prodVec (f := fun u : E1 => u) mdifferentiableAt_id
      (by
        show Function.Injective (mfderiv (𝓡 1) (𝓡 1) id q.1)
        rw [mfderiv_id]
        exact fun v w h => h)
      (Manifold.mdifferentiableAt_coe_sphere (n := 2) q.2)
      (Manifold.injective_mfderiv_coe_sphere (m := 2) q.2))
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) beltMap q).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hi⟩

theorem belt_eq_image_beltMap : belt = beltMap '' ({0} ×ˢ univ) := by
  have h0 : circleVec neg.1 0 = 1 := by
    apply Complex.ext <;> simp [circleVec, neg]
  refine Subset.antisymm (fun y hy => ?_) ?_
  · refine ⟨(0, y.1), ⟨rfl, mem_univ _⟩, Prod.ext rfl (Circle.ext ?_)⟩
    have hs := re_sq_add_im_sq (sidePoint y)
    rw [circ_sidePoint, show (y.2 : ℂ).re = 1 from hy] at hs
    refine h0.trans (Complex.ext (show (y.2 : ℂ).re = 1 from hy).symm ?_)
    rw [Complex.one_im, eq_comm]
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · rintro _ ⟨⟨a, v⟩, ⟨rfl : a = 0, -⟩, rfl⟩
    show (circleVec neg.1 0).re = 1
    rw [h0, Complex.one_re]

/-- Off the belt the coordinates about it are those about the opposite sphere, inverted. -/
theorem topVec_ofCoords_neg {a : ℝ} (ha : a ≠ 0) (v : sphere (0 : E3) 1) :
    ofCoords neg (a, v) ∉ belt ∧ topVec (ofCoords neg (a, v)) = split.symm (a⁻¹, v.1) := by
  have h : ofCoords neg (a, v) = ofCoords pos (a⁻¹, v) := by
    refine Prod.ext rfl (Circle.ext ?_)
    have h := congrArg circ (chart_neg_inv (inv_ne_zero ha) v.1)
    rw [circ_chart, circ_chart, split.apply_symm_apply, split.apply_symm_apply, inv_inv] at h
    exact h
  rw [h]
  exact ⟨ofCoords_notMem_belt _, topVec_ofCoords _⟩

/-- The surgery map glues the handle by the feet. -/
theorem surgeryMap_beltMap (u : sphere (0 : E1) 1) (v : sphere (0 : E3) 1) {θ : ℝ} (hθ : 0 < θ) :
    surgeryMap (beltMap (θ • u.1, v)) = footMap (u, θ • v.1) := by
  have hu := sq_apply_zero u
  have hu0 : u.1 0 ≠ 0 := fun h => by norm_num [h] at hu
  have hinv : (u.1 0)⁻¹ = u.1 0 := inv_eq_of_mul_eq_one_left (by rw [← sq, hu])
  have h : θ • topVec (beltMap (θ • u.1, v)) = handleVec (u.1, θ • v.1) := by
    rw [beltMap, (topVec_ofCoords_neg (a := (θ • u.1) 0) (mul_ne_zero hθ.ne' hu0) v).2,
      handleVec_apply, ← map_smul]
    congr 1
    refine Prod.ext ?_ rfl
    show θ * (θ * u.1 0)⁻¹ = u.1 0
    rw [mul_inv, hinv, mul_inv_cancel_left₀ hθ.ne']
  rw [footMap, ← h, Schoenflies.sphereRetraction_smul hθ]
  rfl

/-- **The belt is the belt sphere of the handle** on the feet. -/
theorem isBeltSphere_belt : feet.IsBeltSphere surgeryMap belt := by
  refine ⟨beltMap, injective_beltMap.injOn, contMDiff_beltMap.contMDiffOn,
    fun q _ => bijective_mfderiv_beltMap q, belt_eq_image_beltMap, fun u v w θ hθ hw => ?_⟩
  rw [surgeryMap_beltMap u v hθ.1]
  show _ = footMap (u, w.1)
  rw [hw]

/-- A point of the cylinder that is not a corner is a smooth point. -/
theorem not_corner {z : S3 × unitInterval}
    (hz : ¬(z.2 = 1 ∧ ∃ p : sphere (0 : E1) 1 × closedBall (0 : E3) 1,
      ‖(p.2 : E3)‖ = 1 ∧ feet.toFun p = z.1)) :
    ¬((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0) := by
  rintro ⟨h1, hb⟩
  have he : ‖(split z.1.1).2‖ = |(split z.1.1).1| := by
    unfold balance at hb
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
    linarith
  obtain ⟨p, hp, hv⟩ := exists_feet_eq he.le
  refine hz ⟨Subtype.ext h1, p, ?_, hp⟩
  rw [hv, he, div_self]
  intro h0
  have hs := norm_sq_eq z.1.1
  rw [norm_eq_of_mem_sphere, abs_eq_zero.1 h0, he, h0] at hs
  norm_num at hs

/-- Off the belt and the feet a point of the outgoing end is at the top of the cylinder. -/
theorem sidePoint_eq_cyl {y : Space} (hy : y ∉ belt) (hS : surgeryMap y ∉ range feet.toFun) :
    sidePoint y = (cyl (surgeryMap y, 1) : Ambient) := by
  have hv : ‖(split (topVec y)).2‖ = 1 := by
    rw [split_topVec]
    exact norm_eq_of_mem_sphere y.1
  have ha : (split (topVec y)).1 ^ 2 ≤ 1 := by
    refine not_lt.1 fun h => hS ?_
    obtain ⟨p, hp, -⟩ := exists_feet_eq (x := surgeryMap y) (by
      rw [surgeryMap, Schoenflies.coe_sphereRetraction (topVec_ne_zero y), map_smul,
        Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, hv]
      exact mul_le_mul_of_nonneg_left ((one_le_sq_iff_one_le_abs _).1 h.le) (abs_nonneg _))
    exact ⟨p, hp⟩
  rw [val_cyl, surgeryMap, cylVec_sphereRetraction, chart_topVec hy]
  rw [norm_sq_eq, balance, hv, abs_of_nonpos (by linarith)]
  ring

/-- The outgoing end over the feet is the free side of the handle. -/
theorem sidePoint_eq_handle {y : Space} (hy : y ∉ belt)
    (p : sphere (0 : E1) 1 × closedBall (0 : E3) 1) (hp : feet.toFun p = surgeryMap y) :
    sidePoint y = (handle (‖(p.2 : E3)‖ • p.1.1, ‖(p.2 : E3)‖⁻¹ • p.2.1) : Ambient) := by
  obtain ⟨u, v⟩ := p
  have hvle : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  have hv : 0 < ‖v.1‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have h1 : surgeryMap y ∈ feet.coreᶜ := by
      rw [core_feet]
      exact split_surgeryMap_ne_zero y
    exact h1 ⟨u, by rw [← hp]; exact congrArg (fun w => feet.toFun (u, w)) (Subtype.ext h0.symm)⟩
  let w : sphere (0 : E3) 1 := ⟨‖v.1‖⁻¹ • v.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne'])⟩
  have hw : ‖v.1‖ • w.1 = v.1 := by
    rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have hu := sq_apply_zero u
  have hu0 : u.1 0 ≠ 0 := fun h => by norm_num [h] at hu
  have hnot : beltMap (‖v.1‖ • u.1, w) ∉ belt :=
    (topVec_ofCoords_neg (a := (‖v.1‖ • u.1) 0) (mul_ne_zero hv.ne' hu0) w).1
  have he : y = beltMap (‖v.1‖ • u.1, w) := injOn_surgeryMap hy hnot (by
    rw [surgeryMap_beltMap u w hv, hw]
    exact hp.symm)
  have hbox : (‖v.1‖ • u.1, ‖v.1‖⁻¹ • v.1) ∈ handleBox :=
    ⟨mem_closedBall_zero_iff.2 (by rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
                                   exact hvle),
      mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere w).le⟩
  rw [he, sidePoint_beltMap]
  exact (val_handle hbox).symm

end FloerAnalysis.OneHandleTrace
