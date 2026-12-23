/-
The annulus with two marked points of the proofs, and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.PlanarSurface.Plane
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Other.Proofs.Lemmas.Manifold.Marked.Annulus
import Canon.Published2.PlanarSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The annulus with two marked points

The annulus of the proofs (`Canon.SmoothAnnulus`) is the circle times the unit interval, the
official one is the domain `1 ≤ |z| ≤ 2` of the plane.  The map which sends the angle `θ`
(measured in full turns) at height `h` to `(2 - h) e^{-2πiθ}` is an orientation-preserving
diffeomorphism between them, and it carries the two marked points of the proofs onto the official
ones.
-/

noncomputable section

open Set Filter Topology Module Real
open scoped Manifold ContDiff
open Surface.CircleDomain (planeEquiv)
open Surface.AnnulusModel (annulus Annulus)
open Canon (SmoothAnnulus planePoint planePoint_zero contDiffAt_planePoint det_plane plane_ext)
open Canon.SmoothDisc
open Canon.SmoothAnnulus

namespace Published2.Links.PlanarSurface

/-- The point `(2 - h) e^{-2πiθ}` in the coordinates of a chart of the annulus. -/
def polar (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint ((2 - fromEnd b (w 0)) * cos (2 * π * (sign b * w 1)))
    (-((2 - fromEnd b (w 0)) * sin (2 * π * (sign b * w 1))))

theorem contDiff_polar (b : Bool) : ContDiff ℝ ∞ (polar b) := by
  have h₀ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 := contDiff_piLp_apply 2
  have h₁ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 := contDiff_piLp_apply 2
  have hf : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => fromEnd b (v 0) := by
    cases b
    · exact h₀
    · exact contDiff_const.sub h₀
  refine contDiff_iff_contDiffAt.2 fun w => contDiffAt_planePoint ?_ ?_
  · exact ((contDiff_const.sub hf).mul (contDiff_const.mul (contDiff_const.mul h₁)).cos).contDiffAt
  · exact ((contDiff_const.sub hf).mul
      (contDiff_const.mul (contDiff_const.mul h₁)).sin).neg.contDiffAt

/-- The Jacobian determinant of the polar coordinates is `2π` times the distance from the
origin. -/
theorem det_fderiv_polar (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (polar b) w : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = 2 * π * (2 - fromEnd b (w 0)) := by
  set L := fderiv ℝ (polar b) w
  have hL : HasFDerivAt (polar b) L w :=
    ((contDiff_polar b).differentiable (by simp) w).hasFDerivAt
  have p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp w hL
  have p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp w hL
  have q₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)
  have q₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)
  have r : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => 2 - fromEnd b (v 0))
      (-(sign b • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) w := by
    cases b
    · simpa [fromEnd, sign] using q₀.const_sub 2
    · simpa [fromEnd, sign] using (q₀.const_sub 1).const_sub 2
  have a : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => 2 * π * (sign b * v 1))
      ((2 * π) • (sign b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) w :=
    (q₁.const_mul (sign b)).const_mul (2 * π)
  have e₀ := p₀.unique (r.mul (HasFDerivAt.cos a))
  have e₁ := p₁.unique (r.mul (HasFDerivAt.sin a)).neg
  rw [det_plane]
  have a₀ := DFunLike.congr_fun e₀ (planePoint 1 0)
  have a₁ := DFunLike.congr_fun e₁ (planePoint 1 0)
  have b₀ := DFunLike.congr_fun e₀ (planePoint 0 1)
  have b₁ := DFunLike.congr_fun e₁ (planePoint 0 1)
  simp at a₀ a₁ b₀ b₁ ⊢
  rw [a₀, a₁, b₀, b₁]
  linear_combination (2 * π * (2 - fromEnd b (w 0)) * sign b ^ 2) *
    sin_sq_add_cos_sq (2 * π * (sign b * w 1)) +
    2 * π * (2 - fromEnd b (w 0)) * SmoothAnnulus.sign_mul_self b

/-- The point `(2 - h) e^{-2πiθ}` of the plane, for the point of the annulus with angle `θ` and
height `h`. -/
def annulusPoint (z : SmoothAnnulus) : ℂ :=
  (2 - height z : ℝ) * (AddCircle.toCircle (-angle z) : ℂ)

theorem norm_annulusPoint (z : SmoothAnnulus) : ‖annulusPoint z‖ = 2 - height z := by
  rw [annulusPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [(height_mem z).2])]

/-- The point of the plane in terms of a lift of the angle. -/
theorem planeEquiv_annulusPoint {z : SmoothAnnulus} {t : ℝ} (ht : (t : UnitAddCircle) = angle z) :
    planeEquiv (annulusPoint z) =
      planePoint ((2 - height z) * cos (2 * π * t)) (-((2 - height z) * sin (2 * π * t))) := by
  have h : annulusPoint z = ((2 - height z) * cos (2 * π * t) : ℝ) +
      (-((2 - height z) * sin (2 * π * t)) : ℝ) * Complex.I := by
    rw [annulusPoint, ← ht, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, div_one, mul_neg, cos_neg,
      sin_neg]
    push_cast
    ring
  have key : ∀ x y : ℝ, planeEquiv (x + y * Complex.I) = planePoint x y := fun x y =>
    plane_ext (by simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply])
      (by simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply])
  rw [h]
  exact key _ _

/-- In a chart of the annulus the points are given by polar coordinates. -/
theorem eventuallyEq_polar (z : SmoothAnnulus) :
    (fun w => planeEquiv (annulusPoint ((extChartAt (𝓡∂ 2) z).symm w)))
      =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) z z] polar (chartIndex z).1 := by
  have h1 : extChartAt (𝓡∂ 2) z z 0 < 1 := by
    rw [coe_extChartAt_self, planePoint_zero]
    exact (mem_chart_source z).2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds h1)] with w hw hw1
  rw [range_modelWithCornersEuclideanHalfSpace] at hw
  have hv : ((𝓡∂ 2).symm w).1 = w := symm_val hw
  have ha : ((sign (chartIndex z).1 * w 1 : ℝ) : UnitAddCircle) =
      angle ((extChartAt (𝓡∂ 2) z).symm w) := by
    show _ = ((sign (chartIndex z).1 * ((𝓡∂ 2).symm w).1 1 : ℝ) : UnitAddCircle)
    rw [hv]
  have hh : height ((extChartAt (𝓡∂ 2) z).symm w) = fromEnd (chartIndex z).1 (w 0) := by
    show ((Set.projIcc (0 : ℝ) 1 zero_le_one
      (fromEnd (chartIndex z).1 (((𝓡∂ 2).symm w).1 0)) : Icc (0 : ℝ) 1) : ℝ) = _
    rw [hv, Set.projIcc_of_mem _ (fromEnd_mem ⟨hw, hw1.le⟩)]
  rw [planeEquiv_annulusPoint ha, hh]
  rfl

/-- The map from the annulus to the plane is smooth. -/
theorem contMDiff_annulusPoint : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun z => planeEquiv (annulusPoint z) := by
  intro z
  refine contMDiffAt_iff_source.2 (contMDiffWithinAt_iff_contDiffWithinAt.2 ?_)
  have hI := extChartAt_target_subset_range (I := 𝓡∂ 2) z (mem_extChartAt_target z)
  exact (contDiff_polar _).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq (eventuallyEq_polar z)
    ((eventuallyEq_polar z).self_of_nhdsWithin hI)

/-- The differential of the map from the annulus to the plane, in the preferred chart. -/
theorem differential_annulusPoint (z : SmoothAnnulus) :
    Canon.differential (𝓡∂ 2) (𝓡 2) (fun z => planeEquiv (annulusPoint z)) z =
      fderiv ℝ (polar (chartIndex z).1) (extChartAt (𝓡∂ 2) z z) := by
  have hI := extChartAt_target_subset_range (I := 𝓡∂ 2) z (mem_extChartAt_target z)
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (fun z => planeEquiv (annulusPoint z)) z :=
    contMDiff_annulusPoint.contMDiffAt.mdifferentiableAt (by simp)
  rw [Canon.differential, hd.mfderiv]
  exact ((eventuallyEq_polar z).fderivWithin_eq_of_mem hI).trans
    (((contDiff_polar _).differentiable (by simp) _).fderivWithin
      ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt hI))

/-- The map from the annulus to the plane preserves orientation. -/
theorem preserves_annulusPoint : (Manifold.Orientation.ofOther SmoothAnnulus.orientation).Preserves
    (Manifold.Orientation.euclidean 2) fun z => planeEquiv (annulusPoint z) := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean]
  intro z
  show Canon.PreservesOrientation
    (Canon.differential (𝓡∂ 2) (𝓡 2) (fun z => planeEquiv (annulusPoint z)) z).toLinearMap
    (Canon.euclideanOrientation 2) (Canon.euclideanOrientation 2)
  rw [Canon.preservesOrientation_self_iff_det_pos, differential_annulusPoint, det_fderiv_polar,
    coe_extChartAt_self, planePoint_zero, fromEnd_fromEnd]
  have := (height_mem z).2
  have := pi_pos
  nlinarith

/-- The point `(2 - h) e^{-2πiθ}` of the annulus `1 ≤ |z| ≤ 2`. -/
def toAnnulus (z : SmoothAnnulus) : Annulus :=
  ⟨annulusPoint z, Surface.AnnulusModel.mem_carrier.2 <| by
    rw [norm_annulusPoint]
    constructor <;> linarith [(height_mem z).1, (height_mem z).2]⟩

theorem contMDiff_toAnnulus : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ toAnnulus := fun z =>
  Manifold.contMDiffAt_of_comp_val_halfPlaneChartedSpace annulus.charts (𝓡∂ 2) toAnnulus z <| by
    have h := (planeEquiv.symm.contDiff.contMDiff.comp contMDiff_annulusPoint) z
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (planeEquiv.symm_apply_apply _).symm

theorem preserves_toAnnulus : (Manifold.Orientation.ofOther SmoothAnnulus.orientation).Preserves
    annulus.orientation toAnnulus :=
  preserves_of_plane (contMDiff_toAnnulus.of_le (by simp)) preserves_annulusPoint

theorem bijective_toAnnulus : Function.Bijective toAnnulus := by
  refine ⟨fun z w h => ?_, fun p => ?_⟩
  · have h' : annulusPoint z = annulusPoint w := congrArg Subtype.val h
    have hn := congrArg norm h'
    rw [norm_annulusPoint, norm_annulusPoint] at hn
    have hh : height z = height w := by linarith
    have h2 : ((2 - height w : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [(height_mem w).2])
    rw [annulusPoint, annulusPoint, hh] at h'
    exact Prod.ext (neg_injective (AddCircle.injective_toCircle one_ne_zero
      (Subtype.ext (mul_left_cancel₀ h2 h')))) (Subtype.ext hh)
  · have hp := Surface.AnnulusModel.mem_carrier.1 p.2
    refine ⟨SmoothAnnulus.point (-(Complex.arg p / (2 * π)))
      ⟨2 - ‖(p : ℂ)‖, by linarith [hp.2], by linarith [hp.1]⟩, Subtype.ext ?_⟩
    show ((2 - (2 - ‖(p : ℂ)‖) : ℝ) : ℂ) *
      (AddCircle.toCircle (-((-(Complex.arg p / (2 * π)) : ℝ) : UnitAddCircle)) : ℂ) = p
    rw [← AddCircle.coe_neg, neg_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp, sub_sub_cancel,
      div_one, mul_div_cancel₀ _ two_pi_pos.ne']
    exact Complex.norm_mul_exp_arg_mul_I p

theorem isLocalDiffeomorph_toAnnulus : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ toAnnulus := by
  intro z
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary contMDiff_toAnnulus ?_ ?_
  · obtain ⟨e, he, -⟩ := preserves_toAnnulus z
    have : ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) toAnnulus z) = e := funext fun v => (he v).symm
    rw [this]
    exact e.bijective
  · refine Eventually.of_forall fun w hw => Surface.AnnulusModel.mem_boundary.2 ?_
    show ‖annulusPoint w‖ = 1 ∨ ‖annulusPoint w‖ = 2
    rw [norm_annulusPoint]
    rcases SmoothAnnulus.mem_boundary_iff.1 hw with h | h <;> rw [h] <;> norm_num

/-- The annulus of the proofs and the official one. -/
def annulusDiffeomorph : SmoothAnnulus ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Annulus :=
  isLocalDiffeomorph_toAnnulus.diffeomorphOfBijective bijective_toAnnulus

/-- The marked points of the proofs go to the points `2` and `-2`. -/
theorem toAnnulus_mem_marked_iff (z : SmoothAnnulus) :
    toAnnulus z ∈ Published2.PlanarSurface.markedAnnulus.marked ↔
      z ∈ Canon.markedAnnulus.marked := by
  classical
  have h1 : toAnnulus (SmoothAnnulus.point 0 ⟨0, by norm_num⟩) =
      ⟨2, Surface.AnnulusModel.mem_carrier.2 (by simp)⟩ := Subtype.ext <| by
    show ((2 - 0 : ℝ) : ℂ) * (AddCircle.toCircle (-((0 : ℝ) : UnitAddCircle)) : ℂ) = 2
    simp
  have h2 : toAnnulus (SmoothAnnulus.point (1 / 2) ⟨0, by norm_num⟩) =
      ⟨-2, Surface.AnnulusModel.mem_carrier.2 (by simp)⟩ := Subtype.ext <| by
    show ((2 - 0 : ℝ) : ℂ) * (AddCircle.toCircle (-((1 / 2 : ℝ) : UnitAddCircle)) : ℂ) = -2
    rw [← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show 2 * π / 1 * -(1 / 2) = -π by ring]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h3 : z ∈ Canon.markedAnnulus.marked ↔ z = SmoothAnnulus.point 0 ⟨0, by norm_num⟩ ∨
      z = SmoothAnnulus.point (1 / 2) ⟨0, by norm_num⟩ := by
    simp only [Canon.markedAnnulus]
    exact Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)
  refine (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).trans ?_
  rw [h3, ← h1, ← h2, bijective_toAnnulus.1.eq_iff, bijective_toAnnulus.1.eq_iff]

/-- **The annulus with two marked points of the proofs is the official one.**  The diffeomorphism
`annulusDiffeomorph` preserves orientation, and carries the marked points of one onto those of the
other. -/
theorem markedAnnulus_iso_markedAnnulus :
    (Manifold.Orientation.ofOther Canon.markedAnnulus.orientation).Preserves
      Published2.PlanarSurface.markedAnnulus.orientation annulusDiffeomorph ∧
    Canon.markedAnnulus.marked.map annulusDiffeomorph.toEquiv.toEmbedding =
      Published2.PlanarSurface.markedAnnulus.marked := by
  refine ⟨preserves_toAnnulus, Finset.ext fun p => ?_⟩
  obtain ⟨z, rfl⟩ := bijective_toAnnulus.2 p
  exact (Finset.mem_map' annulusDiffeomorph.toEquiv.toEmbedding).trans
    (toAnnulus_mem_marked_iff z).symm

end Published2.Links.PlanarSurface
