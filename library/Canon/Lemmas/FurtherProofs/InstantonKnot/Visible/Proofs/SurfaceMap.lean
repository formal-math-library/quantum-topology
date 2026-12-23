/-
Seifert maps of the exteriors of Seifert surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosureField
import Canon.Sutured.KnotClosure.Models.AngleClosure

/-!
# The Seifert map of the exterior of a surface

The angle of the exterior of a Seifert surface, continued to the tube by the direction, gives a
Seifert map of the knot.  Its extension over the closure is a collapse of the closed angle, so both
have one fibre over `1`.

## Main definitions and results

* `InstantonKnot.surfaceAngle`: the angle on the complement of the knot.
* `InstantonKnot.isSeifertMap_surfaceAngle`: its collapse is a Seifert map.
* `InstantonKnot.cappedDual_surfaceAngle`: the extension over the closure.
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis GaugeAnalysis.KnotClosure
open GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {k : Canon.Knot} {F : SeifertSurface k.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

open Classical in
/-- The angle of the exterior, continued to the tube by the direction. -/
def surfaceAngle (φ : SphereThree → ℂ) (y : SphereThree) : ℂ :=
  if y ∈ exteriorInterior T then φ y else phase (KnotExterior.discCoord T y)

/-- The angle in the exterior. -/
theorem surfaceAngle_of_mem {y : SphereThree} (hy : y ∈ exteriorInterior T) :
    surfaceAngle T φ y = φ y :=
  if_pos hy

/-- A point off the knot and the exterior lies in the tube. -/
theorem exists_of_notMem {y : SphereThree} (hy : y ∉ L.carrier) (hE : y ∉ exteriorInterior T) :
    ∃ (t : ℝ) (w : ℂ), w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ y = T 0 (t, w) := by
  obtain ⟨⟨t, w⟩, rfl⟩ : y ∈ range (T 0) := by
    by_contra h
    refine hE ?_
    show 0 < levelFn T y
    rw [levelFn_of_notMem T h]
    exact one_pos
  refine ⟨t, w, ?_, not_lt.1 fun h => hE ((apply_mem_exteriorInterior_iff T t w).2 h), rfl⟩
  rintro rfl
  refine hy ?_
  rw [T.core, GaugeAnalysis.carrier_eq_range]
  exact mem_range_self t

variable (hX : IsSurfaceExterior F τ E φ)
  (hT : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
include hX hT

/-- The angle in the tube is the direction. -/
theorem surfaceAngle_tube (t : ℝ) {w : ℂ} (hw : w ≠ 0) (h2 : ‖w‖ ≤ 2) :
    surfaceAngle T φ (T 0 (t, w)) = w / (‖w‖ : ℂ) := by
  by_cases h1 : ‖w‖ ≤ 1
  · rw [surfaceAngle, if_neg fun h => ((apply_mem_exteriorInterior_iff T t w).1 h).not_ge h1,
      KnotExterior.discCoord_apply, coe_phase hw]
  · rw [surfaceAngle_of_mem T ((apply_mem_exteriorInterior_iff T t w).2 (not_le.1 h1))]
    have hc : Continuous fun r : ℝ => φ (T 0 (t, r * w)) :=
      hX.isSheet.contMDiff.continuous.comp ((T.contMDiff_self 0).continuous.comp (by fun_prop))
    have h3 : Tendsto (fun r : ℝ => φ (T 0 (t, r * w))) (𝓝[<] 1) (𝓝 (φ (T 0 (t, w)))) :=
      (hc.tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq h3 tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hn : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [hT, hX.angle_tube _ _ (by rw [hn]; nlinarith [hr.1]) (by rw [hn]; nlinarith [hr.2]), hn]
    push_cast
    rw [mul_div_mul_left _ _ (by exact_mod_cast hr0.ne')]

/-- The angle has norm one. -/
theorem norm_surfaceAngle (y : SphereThree) : ‖surfaceAngle T φ y‖ = 1 := by
  by_cases hy : y ∈ exteriorInterior T
  · rw [surfaceAngle_of_mem T hy]
    exact hX.isSheet.norm_eq_one _ ((mem_exteriorInterior_iff T hX hT _).1 hy).le
  · rw [surfaceAngle, if_neg hy]
    exact Circle.norm_coe _

/-- The angle is smooth off the knot. -/
theorem contMDiffAt_surfaceAngle {y : SphereThree} (hy : y ∉ L.carrier) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (surfaceAngle T φ) y := by
  by_cases hE : y ∈ exteriorInterior T
  · exact (hX.isSheet.contMDiff y).congr_of_eventuallyEq
      (eventually_of_mem ((exteriorInterior T).isOpen.mem_nhds hE) fun x hx =>
        surfaceAngle_of_mem T hx)
  obtain ⟨t, w, hw, hw1, rfl⟩ := exists_of_notMem T hy hE
  have hp : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ phase (KnotExterior.discCoord T (T 0 (t, w))) := by
    rw [KnotExterior.discCoord_apply]
    exact contMDiffAt_phase hw
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (phase (KnotExterior.discCoord T x) : ℂ))
      (T 0 (t, w)) :=
    (contMDiff_coe_sphere _).comp _ (hp.comp _ (contMDiffAt_discCoord T (mem_range_self _)))
  refine h1.congr_of_eventuallyEq ?_
  have hO : IsOpen {p : ℝ × ℂ | p.2 ≠ 0 ∧ ‖p.2‖ < 2} :=
    (isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  filter_upwards [(T.isOpenMap 0 _ hO).mem_nhds ⟨(t, w), ⟨hw, by
    show ‖w‖ < 2
    linarith⟩, rfl⟩]
  rintro _ ⟨⟨s, v⟩, ⟨hv, hv2⟩, rfl⟩
  rw [surfaceAngle_tube T hX hT s hv (le_of_lt hv2), KnotExterior.discCoord_apply, coe_phase hv]

/-- The fibre of the angle over `1` is the surface. -/
theorem surfaceAngle_eq_one_iff {y : SphereThree} (hy : y ∉ L.carrier) :
    surfaceAngle T φ y = 1 ↔ y ∈ toSphereThree '' F.carrier := by
  by_cases hE : y ∈ exteriorInterior T
  · have h0 := (mem_exteriorInterior_iff T hX hT _).1 hE
    have h1 : φ y = 1 ↔ y ∈ E.sheet φ := ⟨fun h => ⟨h0.le, h⟩, And.right⟩
    rw [surfaceAngle_of_mem T hE, h1, hX.sheet_eq]
    refine ⟨fun h => image_mono sdiff_subset h, ?_⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    rw [← Circle.exp_arg z, ← hT, apply_mem_exteriorInterior_iff] at hE
    exact hE.not_gt (mem_ball_zero_iff.1 hw)
  · obtain ⟨t, w, hw, hw1, rfl⟩ := exists_of_notMem T hy hE
    rw [surfaceAngle_tube T hX hT t hw (by linarith), hT, toSphereThree_injective.mem_set_image,
      hX.mem_carrier_iff, div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.2 hw)]
    constructor
    · intro h
      rw [h]
      simp
    · rintro ⟨hi, hr⟩
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = w := ⟨w.re, Complex.ext rfl hi.symm⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by simpa using hr)]

/-- The fibre of the angle over `1` is regular. -/
theorem mfderiv_im_surfaceAngle_ne_zero {y : SphereThree} (hy : y ∉ L.carrier)
    (h1 : surfaceAngle T φ y = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (surfaceAngle T φ x).im) y ≠ 0 := by
  by_cases hE : y ∈ exteriorInterior T
  · rw [surfaceAngle_of_mem T hE] at h1
    rw [EventuallyEq.mfderiv_eq (eventually_of_mem ((exteriorInterior T).isOpen.mem_nhds hE)
      fun x hx => congrArg Complex.im (surfaceAngle_of_mem T hx))]
    exact hX.isSheet.regular _ ((mem_exteriorInterior_iff T hX hT _).1 hE).le h1
  obtain ⟨t, w, hw, hw1, rfl⟩ := exists_of_notMem T hy hE
  rw [surfaceAngle_tube T hX hT t hw (by linarith)] at h1
  intro h0
  have hn (s : ℝ) : ‖w * Complex.exp (s * Complex.I)‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : (fun x => (surfaceAngle T φ x).im) ∘
      (fun s : ℝ => T 0 (t, w * Complex.exp (s * Complex.I))) = Real.sin := funext fun s => by
    have hw' : w * Complex.exp (s * Complex.I) ≠ 0 := mul_ne_zero hw (Complex.exp_ne_zero _)
    rw [comp_apply, surfaceAngle_tube T hX hT t hw' (by rw [hn]; linarith), hn, mul_div_right_comm,
      h1, one_mul, Complex.exp_ofReal_mul_I_im]
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => T 0 (t, w * Complex.exp (s * Complex.I)) :=
    (T.contMDiff_self 0).comp (contDiff_const.prodMk (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contMDiff
  have hγ0 : T 0 (t, w * Complex.exp ((0 : ℝ) * Complex.I)) = T 0 (t, w) := by simp
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (surfaceAngle T φ x).im)
      (T 0 (t, w * Complex.exp ((0 : ℝ) * Complex.I))) :=
    Complex.imCLM.differentiableAt.mdifferentiableAt.comp _
      ((contMDiffAt_surfaceAngle T hX hT (hγ0.symm ▸ hy)).mdifferentiableAt (by simp))
  have h0' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (surfaceAngle T φ x).im)
      (T 0 (t, w * Complex.exp ((0 : ℝ) * Complex.I))) = 0 := by
    rw [hγ0]
    exact h0
  have h3 := mfderiv_comp (0 : ℝ) hs (hγ.mdifferentiable (by simp) 0)
  rw [h2, mfderiv_eq_fderiv, (Real.hasDerivAt_sin 0).hasFDerivAt.fderiv] at h3
  have h4 : (1 : ℝ) • Real.cos 0 = 0 := (DFunLike.congr_fun h3 (1 : ℝ)).trans
    (DFunLike.congr_fun h0' _)
  simp at h4

variable (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
  (hF : _root_.Knot.IsSeifertSurface L (toSphereThree '' F.carrier))
include ho hF

/-- **The collapse of the angle is a Seifert map.** -/
theorem isSeifertMap_surfaceAngle :
    IsSeifertMap T (toSphereThree '' F.carrier) 1 fun y => collapse 1 (surfaceAngle T φ y) where
  preservesOrientation := ho
  isSeifertSurface := hF
  pos := one_pos
  le_one := le_rfl
  contMDiffOn y hy := ((contDiffAt_collapse one_pos le_rfl
    (norm_surfaceAngle T hX hT y)).contMDiffAt.comp y
      (contMDiffAt_surfaceAngle T hX hT hy)).contMDiffWithinAt
  norm_eq_one y _ := norm_collapse one_pos le_rfl (norm_surfaceAngle T hX hT y)
  eq_one_iff y hy := (collapse_eq_one_iff one_pos le_rfl (norm_surfaceAngle T hX hT y)).trans
    (surfaceAngle_eq_one_iff T hX hT hy)
  angularForm_ne_zero y hy h := by
    rw [collapse_eq_one_iff one_pos le_rfl (norm_surfaceAngle T hX hT y)] at h
    exact angularForm_collapse_ne_zero one_pos le_rfl
      ((contMDiffAt_surfaceAngle T hX hT hy).mdifferentiableAt (by simp)) h
      (mfderiv_im_surfaceAngle_ne_zero T hX hT hy h)
  apply_tube t w hw h2 := by rw [surfaceAngle_tube T hX hT t hw h2]

omit ho hF in
/-- The extension of the Seifert map over the closure is the collapse of the closed angle. -/
theorem cappedDual_surfaceAngle (p : Closed T) :
    cappedDual T 1 (fun y => collapse 1 (surfaceAngle T φ y)) p =
      collapse 1 (closedAngle T φ p) := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · exact congrArg (collapse 1) (surfaceAngle_of_mem T x.2)
  · exact (cappedFun_inr T (fun t w hw h2 => by rw [surfaceAngle_tube T hX hT t hw h2]) y).trans
      (congrArg (collapse 1) (closedAngle_inr T hX hT y).symm)

end FurtherProofs.InstantonKnot

end
