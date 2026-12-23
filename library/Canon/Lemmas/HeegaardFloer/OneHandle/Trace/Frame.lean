/-
The balls about the two poles of the three-sphere as a framed sphere of dimension zero.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Handle
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.SphereRetraction
import Canon.Manifold.Surgery

/-!
# The feet of the handle

The balls about the two poles of the three-sphere, with the coordinates of central projection, are
a framed sphere of dimension zero.

## Main definitions

* `FloerAnalysis.OneHandleTrace.feet`: the framed sphere.

## Main results

* `FloerAnalysis.OneHandleTrace.preservesAt_footMap`: it reverses orientation.
* `FloerAnalysis.OneHandleTrace.exists_feet_eq`: the points that it reaches.
* `FloerAnalysis.OneHandleTrace.core_feet`: its core is the pair of poles.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Schoenflies (sphereRetraction)

noncomputable section

namespace FloerAnalysis.OneHandleTrace

/-- The ball about one pole. -/
def ballMap (r : ℝ) (w : E3) : S3 := sphereRetraction 3 (split.symm (r, w))

/-- The vector behind it is not zero. -/
theorem split_symm_ne_zero {r : ℝ} (hr : r ≠ 0) (w : E3) : split.symm (r, w) ≠ 0 := fun h =>
  hr (Prod.ext_iff.1 (split.symm.injective (h.trans (map_zero _).symm))).1

/-- The ball is smooth. -/
theorem contMDiff_ballMap {r : ℝ} (hr : r ≠ 0) : ContMDiff (𝓡 3) (𝓡 3) ∞ (ballMap r) := fun w =>
  (Manifold.contMDiffAt_sphereRetraction (split_symm_ne_zero hr w)).comp w
    (split.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt

/-- The coordinates of the vector recovered from a point of the ball. -/
theorem split_ballMap {r : ℝ} (hr : r ≠ 0) (w : E3) :
    (r * (split (ballMap r w).1).1⁻¹) • (split (ballMap r w).1).2 = w := by
  have h0 := norm_ne_zero_iff.2 (split_symm_ne_zero hr w)
  rw [ballMap, Schoenflies.coe_sphereRetraction (split_symm_ne_zero hr w), map_smul,
    split.apply_symm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
  convert one_smul ℝ w
  field_simp

/-- The ball has bijective differentials. -/
theorem bijective_mfderiv_ballMap {r : ℝ} (hr : r ≠ 0) (w : E3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (ballMap r) w) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : (split (ballMap r w).1).1 ≠ 0 := by
    rw [ballMap, Schoenflies.coe_sphereRetraction (split_symm_ne_zero hr w), map_smul,
      split.apply_symm_apply]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (split_symm_ne_zero hr w))) hr
  have hs : DifferentiableAt ℝ (fun x : E4 => split x) (ballMap r w).1 := split.differentiableAt
  have h2 : DifferentiableAt ℝ (fun x : E4 => (r * (split x).1⁻¹) • (split x).2) (ballMap r w).1 :=
    ((hs.fst.inv h1).const_mul r).smul hs.snd
  exact Manifold.bijective_mfderiv_of_leftInverse
    (g := fun x : S3 => (r * (split x.1).1⁻¹) • (split x.1).2)
    ((contMDiff_ballMap hr w).mdifferentiableAt (by simp))
    (h2.mdifferentiableAt.comp _ (Manifold.mdifferentiableAt_coe_sphere (n := 3) _))
    (Eventually.of_forall (split_ballMap hr)) rfl

/-- The ball preserves orientation exactly about the lower pole. -/
theorem preservesAt_ballMap_iff {r : ℝ} (hr : r ≠ 0) (w : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) (ballMap r) w ↔
      r < 0 := by
  let e : Basis (Fin (finrank ℝ E3)) ℝ E3 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have he : e.orientation = (Manifold.Orientation.euclidean 3).toFun w :=
    Basis.orientation_reindex _ _
  have hf : HasFDerivAt (fun w : E3 => split.symm (r, w))
      ((split.symm : ℝ × E3 →L[ℝ] E4).comp (ContinuousLinearMap.inr ℝ ℝ E3)) w :=
    split.symm.hasFDerivAt.comp w (hasFDerivAt_prodMk_right r w)
  refine (Manifold.Orientation.preservesAt_sphereRetraction_iff (n := 3)
    finrank_euclideanSpace_fin hf.differentiableAt.mdifferentiableAt (split_symm_ne_zero hr w) e
    he).trans ?_
  have h : ∀ j : Fin 3, (mfderiv (𝓡 3) (𝓡 4) (fun w : E3 => split.symm (r, w)) w
      (e (Fin.cast finrank_euclideanSpace_fin.symm j)) : E4) =
      ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 2 (-1),
        EuclideanSpace.single 1 (-1)] j := fun j => by
    rw [mfderiv_eq_fderiv, hf.fderiv, Basis.reindex_apply]
    show split.symm (0, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j) = _
    rw [split_symm_apply]
    ext i
    fin_cases j <;> fin_cases i <;> simp
  refine (iff_of_eq (congrArg (fun v : Fin 3 → E4 => 0 < (EuclideanSpace.basisFun (Fin 4)
    ℝ).toBasis.det (Fin.cons (split.symm (r, w)) v)) (funext h))).trans ?_
  rw [Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove,
    split_symm_apply]

/-- The balls about the poles are smooth. -/
theorem contMDiff_footMap : ContMDiff ((𝓡 0).prod (𝓡 3)) (𝓡 3) ∞ footMap := fun p => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  exact (Manifold.contMDiffAt_sphereRetraction (handleVec_ne_zero p.1 p.2)).comp p
    ((handleVec.contDiff.contMDiff.comp (((contMDiff_coe_sphere (n := 0)).comp
      contMDiff_fst).prodMk_space contMDiff_snd)) p)

/-- The balls about the poles reverse orientation. -/
theorem preservesAt_footMap (p : sphere (0 : E1) 1 × E3) :
    ((Manifold.sphereOrientation 0).prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (-Manifold.sphereOrientation 3) footMap p := by
  have : DiscreteTopology (sphere (0 : E1) 1) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  have hr : p.1.1 0 ≠ 0 := fun h => by simpa [h] using sq_apply_zero p.1
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (ballMap (p.1.1 0)) p.2 :=
    (contMDiff_ballMap hr p.2).mdifferentiableAt (by simp)
  have hev : ballMap (p.1.1 0) ∘ Prod.snd =ᶠ[𝓝 p] footMap := by
    filter_upwards [(continuous_fst.isOpen_preimage _ (isOpen_discrete {p.1})).mem_nhds rfl] with
      q hq
    rw [← (hq : q.1 = p.1)]
    rfl
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev
  have hs := preservesAt_ballMap_iff hr p.2
  rcases Manifold.coe_sphere_zero_apply_eq_one_or p.1 with h | h
  · refine (((Manifold.Orientation.preservesAt_or_neg _ _
      (bijective_mfderiv_ballMap hr p.2)).resolve_left fun h' => ?_).comp
        (Manifold.Orientation.preservesAt_snd_of_unique (Manifold.sphereOrientation 0)
          (Manifold.Orientation.euclidean 3) p
          (Manifold.sphereOrientation_zero_toFun_of_pos p.1 (by rw [h]; norm_num)))
      hd mdifferentiableAt_snd)
    have := hs.1 h'
    rw [h] at this
    norm_num at this
  · have h' := Manifold.Orientation.preservesAt_snd_of_unique (-Manifold.sphereOrientation 0)
      (Manifold.Orientation.euclidean 3) p
        (Manifold.neg_sphereOrientation_zero_toFun_of_neg p.1 (by rw [h]; norm_num))
    rw [Manifold.Orientation.neg_prod] at h'
    exact (hs.2 (by rw [h]; norm_num)).neg_neg.comp h'.of_neg_left hd mdifferentiableAt_snd

/-- The vector behind a point of the balls, recovered from the point. -/
theorem inv_abs_smul_footMap (q : sphere (0 : E1) 1 × E3) :
    |(split (footMap q).1).1|⁻¹ • (footMap q).1 = handleVec (q.1.1, q.2) := by
  have h0 := handleVec_ne_zero q.1 q.2
  have hp := norm_pos_iff.2 h0
  have h1 : |q.1.1 0| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq_apply_zero, one_pow]
  rw [footMap, Schoenflies.coe_sphereRetraction h0, map_smul, split_handleVec, Prod.smul_fst,
    smul_eq_mul, abs_mul, h1, mul_one, abs_of_pos (inv_pos.2 hp), inv_inv, smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]

/-- The balls about the poles are injective. -/
theorem injective_footMap : Function.Injective footMap := fun q q' h => by
  have e := handleVec.injective ((inv_abs_smul_footMap q).symm.trans
    ((congrArg (fun x : S3 => |(split x.1).1|⁻¹ • x.1) h).trans (inv_abs_smul_footMap q')))
  exact Prod.ext (Subtype.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

/-- **The feet of the handle.** -/
def feet : Manifold.FramedSphere.Embedding (Manifold.sphereOrientation 3) 0 3 where
  toFun p := footMap (p.1, p.2.1)
  injective' _ _ h := Prod.ext (Prod.ext_iff.1 (injective_footMap h)).1
    (Subtype.ext (Prod.ext_iff.1 (injective_footMap h)).2)
  exists_extension' :=
    ⟨footMap, contMDiff_footMap, fun _ => rfl, fun p => preservesAt_footMap (p.1, p.2.1)⟩

/-- A point of the three-sphere nearer the poles than the equator lies in the feet. -/
theorem exists_feet_eq {x : S3} (hx : ‖(split x.1).2‖ ≤ |(split x.1).1|) :
    ∃ p, feet.toFun p = x ∧ ‖(p.2 : E3)‖ = ‖(split x.1).2‖ / |(split x.1).1| := by
  have hs := norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere, one_pow] at hs
  have hz : 0 < |(split x.1).1| := by
    rcases (abs_nonneg (split x.1).1).lt_or_eq with h | h
    · exact h
    · have h1 : (split x.1).1 = 0 := abs_eq_zero.1 h.symm
      rw [← h] at hx
      nlinarith [norm_nonneg (split x.1).2]
  let q : E1 × E3 := handleVec.symm (|(split x.1).1|⁻¹ • x.1)
  have hq : handleVec q = |(split x.1).1|⁻¹ • x.1 := handleVec.apply_symm_apply _
  have hsq := split_handleVec q
  rw [hq, map_smul] at hsq
  have hu : ‖q.1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_line_sq,
      show q.1 0 = |(split x.1).1|⁻¹ * (split x.1).1 from (congrArg Prod.fst hsq).symm, mul_pow,
      inv_pow, sq_abs, one_pow, inv_mul_cancel₀ (pow_ne_zero 2 (abs_pos.1 hz))]
  have hv : ‖q.2‖ = ‖(split x.1).2‖ / |(split x.1).1| := by
    rw [show q.2 = |(split x.1).1|⁻¹ • (split x.1).2 from (congrArg Prod.snd hsq).symm, norm_smul,
      norm_inv, Real.norm_eq_abs, abs_abs, inv_mul_eq_div]
  refine ⟨(⟨q.1, mem_sphere_zero_iff_norm.2 hu⟩, ⟨q.2, mem_closedBall_zero_iff.2 (hv.le.trans
    ((div_le_one hz).2 hx))⟩), ?_, hv⟩
  show sphereRetraction 3 (handleVec q) = x
  rw [hq, Schoenflies.sphereRetraction_smul (inv_pos.2 hz), Schoenflies.sphereRetraction_coe]

/-- The core of the feet is the pair of poles. -/
theorem core_feet : feet.coreᶜ = {x : S3 | (split x.1).2 ≠ 0} := by
  ext x
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_iff_not]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨u, rfl⟩
    show (split (footMap (u, 0)).1).2 = 0
    rw [footMap, Schoenflies.coe_sphereRetraction (handleVec_ne_zero u 0), map_smul,
      split_handleVec, Prod.smul_snd, smul_zero]
  · obtain ⟨⟨u, v⟩, hp, hv⟩ := exists_feet_eq (x := x) (by rw [h, norm_zero]; exact abs_nonneg _)
    rw [h, norm_zero, zero_div, norm_eq_zero] at hv
    obtain rfl : v = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv
    exact ⟨u, hp⟩

end FloerAnalysis.OneHandleTrace
