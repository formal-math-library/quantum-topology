/-
A thickened annulus between two heights.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularStrand
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FramedCircle

/-!
# A thickened annulus between two heights

Coordinates on an annulus in the plane and a function of the height give coordinates on a thickened
annulus in space, in which vertical vectors are vertical. The annulus is the one about `(0, -1)`
that a full twist turns, and its lines of constant angle are the images of a vertical line of the
plane under rotations.

## Main definitions

* `Canon.PlatModel.levelMap`: a map of space that moves the points in the planes and in the height.
* `Canon.PlatModel.edgeDist`, `Canon.PlatModel.annulusPoint`: the coordinates of the annulus.

## Main results

* `Canon.PlatModel.isAnnularChart_levelMap`: the thickened annulus, moved by a plane diffeomorphism.
* `Canon.PlatModel.planeTwist_annulusPoint`: full twists in these coordinates.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### Maps that keep the horizontal planes -/

variable {G : ℝ × ℝ → ℝ × ℝ} {ψ : ℝ → ℝ}

/-- The map of space that moves the points by `G` in the horizontal planes and by `ψ` in the height.
-/
def levelMap (G : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(G (q 0, q 1)).1, (G (q 0, q 1)).2, ψ (q 2)]

theorem contDiff_levelMap (hG : ContDiff ℝ ∞ G) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (levelMap G ψ) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [levelMap] <;> fun_prop

/-- The differential of a map that moves the points in the planes and in the height. -/
theorem fderiv_levelMap (hG : ContDiff ℝ ∞ G) (hψ : ContDiff ℝ ∞ ψ)
    (q v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (levelMap G ψ) q v =
      levelMap (fderiv ℝ G (q 0, q 1)) (fun z => z * deriv ψ (q 2)) v := by
  have hu : ∀ j : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) q := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h := (hG.differentiable (by simp) (q 0, q 1)).hasFDerivAt.comp q ((hu 0).prodMk (hu 1))
  have h' := (hψ.differentiable (by simp) (q 2)).hasDerivAt.comp_hasFDerivAt q (hu 2)
  ext i
  refine (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
    ((contDiff_levelMap hG hψ).differentiable (by simp) q).hasFDerivAt).fderiv v).symm.trans ?_
  fin_cases i
  · exact DFunLike.congr_fun h.fst.fderiv v
  · exact DFunLike.congr_fun h.snd.fderiv v
  · exact (DFunLike.congr_fun h'.fderiv v).trans (mul_comm _ _)

/-- A map that preserves the orientations of the plane and of the height preserves that of space. -/
theorem isOrientationPreserving_levelMap (hG : ContDiff ℝ ∞ G) (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ p, 0 < (fderiv ℝ G p).det) (h' : ∀ z, 0 < deriv ψ z) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (levelMap G ψ) := by
  intro q
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have h2 := h (q 0, q 1)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two] at h2
  simp [LinearMap.toMatrix_apply] at h2
  simp [LinearMap.toMatrix_apply, fderiv_levelMap hG hψ, levelMap]
  nlinarith [h' (q 2)]

/-- A vertical framing stays vertical. -/
theorem tangentMap_levelMap (hG : ContDiff ℝ ∞ G) (hψ : ContDiff ℝ ∞ ψ)
    (q : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (levelMap G ψ) (spaceFramedPoint q (a • vertical)) =
      spaceFramedPoint (levelMap G ψ q) ((a * deriv ψ (q 2)) • vertical) := by
  rw [tangentMap_spaceFramedPoint, fderiv_levelMap hG hψ]
  congr 1
  ext i
  fin_cases i <;> simp [levelMap, vertical, Prod.mk_zero_zero]

/-! ### The annulus that a full twist turns -/

/-- The distance of the position `s` across the annulus from the line `y = -1`. -/
def edgeDist (s : ℝ) : ℝ := 3 / 4 - arctan (2 * s) / π

/-- The point of the annulus about `(0, -1)` at the angle `x` and the position `s`, if the line
`x = ξ` of the plane has the angle zero. -/
def annulusPoint (ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos (2 * π * p.1) * ξ - sin (2 * π * p.1) * edgeDist p.2,
    -1 + (sin (2 * π * p.1) * ξ + cos (2 * π * p.1) * edgeDist p.2))

theorem edgeDist_mem (s : ℝ) : edgeDist s ∈ Ioo (1 / 4 : ℝ) (5 / 4) := by
  have h1 : arctan (2 * s) / π < 1 / 2 := by
    rw [div_lt_iff₀ pi_pos]
    linarith [arctan_lt_pi_div_two (2 * s)]
  have h2 : -(1 / 2) < arctan (2 * s) / π := by
    rw [lt_div_iff₀ pi_pos]
    linarith [neg_pi_div_two_lt_arctan (2 * s)]
  constructor <;> rw [edgeDist] <;> linarith

theorem contDiff_edgeDist : ContDiff ℝ ∞ edgeDist :=
  contDiff_const.sub ((contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _)

theorem strictAnti_edgeDist : StrictAnti edgeDist := fun s t h =>
  sub_lt_sub_left (div_lt_div_of_pos_right (arctan_strictMono (by linarith)) pi_pos) _

theorem edgeDist_half : edgeDist (1 / 2) = 1 / 2 := by
  rw [edgeDist, show (2 * (1 / 2) : ℝ) = 1 by norm_num, arctan_one]
  field_simp
  norm_num

theorem edgeDist_neg_half : edgeDist (-(1 / 2)) = 1 := by
  rw [edgeDist, show (2 * -(1 / 2) : ℝ) = -1 by norm_num, arctan_neg, arctan_one]
  field_simp
  norm_num

theorem exists_hasDerivAt_edgeDist (s : ℝ) : ∃ d < 0, HasDerivAt edgeDist d s :=
  ⟨_, by have := pi_pos; simp; positivity,
    (((hasDerivAt_id s).const_mul 2).arctan.div_const π).const_sub (3 / 4)⟩

theorem contDiff_annulusPoint (ξ : ℝ) : ContDiff ℝ ∞ (annulusPoint ξ) := by
  have := contDiff_edgeDist
  unfold annulusPoint
  fun_prop

/-- The square of the distance from the centre of the annulus. -/
theorem annulusPoint_sq (ξ : ℝ) (p : ℝ × ℝ) :
    (annulusPoint ξ p).1 ^ 2 + ((annulusPoint ξ p).2 + 1) ^ 2 = ξ ^ 2 + edgeDist p.2 ^ 2 := by
  simp only [annulusPoint]
  linear_combination (ξ ^ 2 + edgeDist p.2 ^ 2) * sin_sq_add_cos_sq (2 * π * p.1)

/-- The coordinates of the annulus preserve the orientation. -/
theorem det_fderiv_annulusPoint_pos (ξ : ℝ) (p : ℝ × ℝ) :
    0 < (fderiv ℝ (annulusPoint ξ) p).det := by
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_edgeDist p.2
  have hθ := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * π)
  have he := hd'.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h : HasFDerivAt (annulusPoint ξ) _ p := ((hθ.cos.mul_const ξ).sub (hθ.sin.mul he)).prodMk
    (((hθ.sin.mul_const ξ).add (hθ.cos.mul he)).const_add (-1))
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  have h0 : 0 < 2 * π * -d * edgeDist p.2 :=
    mul_pos (mul_pos two_pi_pos (neg_pos.2 hd)) (by linarith [(edgeDist_mem p.2).1])
  refine h0.trans_eq ?_
  simp [LinearMap.toMatrix_apply]
  linear_combination 2 * π * d * edgeDist p.2 * sin_sq_add_cos_sq (2 * π * p.1)

/-- The coordinates of the annulus are injective, the angle modulo one. -/
theorem eq_of_annulusPoint_eq {ξ : ℝ} {p q : ℝ × ℝ} (h : annulusPoint ξ p = annulusPoint ξ q) :
    p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have hp := (edgeDist_mem p.2).1
  have hq := (edgeDist_mem q.2).1
  have h1 := annulusPoint_sq ξ p
  rw [h, annulusPoint_sq] at h1
  have h2 : p.2 = q.2 :=
    strictAnti_edgeDist.injective ((sq_eq_sq₀ (by linarith) (by linarith)).1 (by linarith))
  refine ⟨h2, ?_⟩
  have h3 := congrArg Prod.fst h
  have h4 := congrArg Prod.snd h
  simp only [annulusPoint, ← h2] at h3 h4
  have h5 : ξ ^ 2 + edgeDist p.2 ^ 2 ≠ 0 := by positivity
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (θ := 2 * π * p.1) (ψ := 2 * π * q.1)
    (mul_left_cancel₀ h5 (by linear_combination ξ * h3 + edgeDist p.2 * h4))
    (mul_left_cancel₀ h5 (by linear_combination ξ * h4 - edgeDist p.2 * h3)))
  exact ⟨-n, by push_cast; nlinarith [pi_pos]⟩

/-- The thickened annulus about `(0, -1)` near the height `h`, moved by a plane diffeomorphism. -/
theorem isAnnularChart_levelMap {g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hg : ∀ p, 0 < (fderiv ℝ g p).det)
    (ξ h : ℝ) {ε : ℝ} (hε : 0 < ε) : IsAnnularChart (standardOrientation 3)
      (levelMap (g ∘ annulusPoint ξ) fun z => h + ε * arctan z) := by
  have hG : ContDiff ℝ ∞ (g ∘ annulusPoint ξ) := g.contDiff.comp (contDiff_annulusPoint ξ)
  have hψ : ContDiff ℝ ∞ fun z => h + ε * arctan z :=
    contDiff_const.add (contDiff_const.mul contDiff_arctan)
  refine ⟨(contDiff_levelMap hG hψ).contMDiff, isOrientationPreserving_levelMap hG hψ (fun p => ?_)
    fun z => ?_, fun q => ?_, fun p q e => ?_⟩
  · rw [fderiv_comp _ (g.contDiff.differentiable (by simp) _)
      ((contDiff_annulusPoint ξ).differentiable (by simp) _)]
    have : ((fderiv ℝ g (annulusPoint ξ p)).comp (fderiv ℝ (annulusPoint ξ) p)).det =
        (fderiv ℝ g (annulusPoint ξ p)).det * (fderiv ℝ (annulusPoint ξ) p).det := by
      simp [ContinuousLinearMap.det]
    rw [this]
    exact mul_pos (hg _) (det_fderiv_annulusPoint_pos ξ p)
  · rw [(((hasDerivAt_arctan z).const_mul ε).const_add h).deriv]
    positivity
  · simp [levelMap, annulusPoint, mul_add]
  · obtain ⟨h1, k, hk⟩ := eq_of_annulusPoint_eq (g.injective (Prod.ext
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e)))
    have h2 : h + ε * arctan (p 2) = h + ε * arctan (q 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    have h3 : p 2 = q 2 := arctan_injective (mul_left_cancel₀ hε.ne' (by linarith))
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    exacts [by simpa using hk, by simpa using h1.symm, by simpa using h3.symm]

/-- The cut-off of a full twist across the annulus. -/
theorem twistCutoff_edgeDist : ContDiff ℝ ∞ (fun s => twistCutoff (1 + edgeDist s ^ 2)) ∧
    (∀ s ≤ -(1 / 2), twistCutoff (1 + edgeDist s ^ 2) = 0) ∧
      ∀ s, 1 / 2 ≤ s → twistCutoff (1 + edgeDist s ^ 2) = 1 := by
  refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
  · have := contDiff_edgeDist
    exact smoothTransition.contDiff.comp (by fun_prop)
  · have h := strictAnti_edgeDist.antitone hs
    rw [edgeDist_neg_half] at h
    refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
    nlinarith
  · have h := strictAnti_edgeDist.antitone hs
    rw [edgeDist_half] at h
    refine smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 ?_)
    nlinarith [(edgeDist_mem s).1]

/-- Full twists turn the annulus. -/
theorem planeTwist_annulusPoint (ξ x s : ℝ) (j : ℤ) :
    planeTwist (0, -1) (2 * j) (annulusPoint ξ (x, s)) =
      annulusPoint ξ (x + j * twistCutoff (ξ ^ 2 + edgeDist s ^ 2), s) := by
  have h := annulusPoint_sq ξ (x, s)
  have e : 2 * π * (x + j * twistCutoff (ξ ^ 2 + edgeDist s ^ 2)) =
      2 * π * x + ((2 * j : ℤ) : ℝ) * π * twistCutoff (ξ ^ 2 + edgeDist s ^ 2) := by
    push_cast
    ring
  simp only [planeTwist_apply, twistFun, sub_zero, sub_neg_eq_add, h]
  simp only [annulusPoint, e, cos_add, sin_add]
  ext <;> ring

end Canon.PlatModel

end
