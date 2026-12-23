/-
Integrals in quaternionic coordinates of a manifold with a frame.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameJacobianIntegral
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Substitution in quaternionic coordinates

Let an open set of a four-manifold with a frame be identified with an open set of the quaternions.
Integrals over it, with the Jacobian along the frame, are integrals over the quaternions.

## Main results

* `FurtherProofs.InstantonKnot.setIntegral_comp_mul_abs_det`: substitution.
* `FurtherProofs.InstantonKnot.setIntegral_deriv_mul_abs_det`: the integral which gives the charge
  of a simple zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module Filter Metric
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The standard basis of the quaternions is that of the Euclidean space of dimension four. -/
theorem quaternionBasis_map :
    quaternionBasis.map Quaternion.linearIsometryEquivTuple.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  refine Basis.eq_of_apply_eq fun i => ?_
  have h := PropertyP.coe_quaternionBasis_repr (quaternionBasis i)
  rw [Basis.repr_self] at h
  ext j
  have h1 := congrFun h j
  have h2 : Quaternion.linearIsometryEquivTuple (quaternionBasis i) j =
      ![(quaternionBasis i).re, (quaternionBasis i).imI, (quaternionBasis i).imJ,
        (quaternionBasis i).imK] j := rfl
  rw [← h1, Finsupp.single_apply] at h2
  refine h2.trans ?_
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [eq_comm]

/-- The integral of a radial function over the quaternions. -/
theorem integral_deriv_mul_inv {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {c C : ℝ} (hc : 0 < c)
    (h0 : ∀ t ≤ c, η t = 1) (h1 : ∀ t, C ≤ t → η t = 0) :
    ∫ z : EuclideanSpace ℝ (Fin 4), deriv η (‖z‖ ^ 2) * (‖z‖ ^ 2)⁻¹ = -Real.pi ^ 2 := by
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (ball 0 1) = Real.pi ^ 2 / 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    simp
    positivity
  have hd : ∀ t, HasDerivAt (fun t => 2⁻¹ * η (t ^ 2))
      (t ^ 3 * (deriv η (t ^ 2) * (t ^ 2)⁻¹)) t := fun t => by
    have h2 := ((hη.differentiable (by simp) (t ^ 2)).hasDerivAt.comp t
      (hasDerivAt_pow 2 t)).const_mul (2⁻¹ : ℝ)
    refine h2.congr_deriv ?_
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
      push_cast
      ring
  have hi : IntegrableOn (fun t => t ^ 3 * (deriv η (t ^ 2) * (t ^ 2)⁻¹)) (Ioi 0) := by
    have h2 : (fun t => t ^ 3 * (deriv η (t ^ 2) * (t ^ 2)⁻¹)) = fun t => t * deriv η (t ^ 2) :=
      funext fun t => by
        by_cases ht : t = 0
        · simp [ht]
        · field_simp
    rw [h2]
    refine (Continuous.integrable_of_hasCompactSupport (continuous_id.mul
      ((hη.continuous_deriv (by simp)).comp (continuous_pow 2)))
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (|C| + 1))
        fun t ht => ?_)).integrableOn
    have h3 : C < t ^ 2 := by
      rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at ht
      have h4 := le_abs_self C
      have h5 := abs_nonneg C
      rw [← sq_abs]
      nlinarith
    have h6 : η =ᶠ[𝓝 (t ^ 2)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h3] with s hs using h1 s hs.le
    simp [h6.deriv_eq]
  have hl : Tendsto (fun t => 2⁻¹ * η (t ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_pow_atTop (two_ne_zero)).eventually_ge_atTop C] with t ht
    rw [h1 _ ht, mul_zero]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun t _ => hd t) hi hl
  rw [integral_fun_norm_addHaar volume fun t => deriv η (t ^ 2) * (t ^ 2)⁻¹, hv]
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul]
  rw [h, zero_pow two_ne_zero, h0 0 hc.le]
  norm_num
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {j : OpenPartialHomeomorph M ℍ[ℝ]} (hj : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ j j.source)
  (hj' : ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) I ∞ j.symm j.target)

include he hj hj'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- The Jacobian of quaternionic coordinates is not zero. -/
theorem det_frameDeriv_ne_zero {x : M} (hx : x ∈ j.source) :
    quaternionBasis.det (fun l => frameDeriv e l j x) ≠ 0 := by
  have h1 : j.symm ∘ j =ᶠ[𝓝 x] id := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using j.left_inv hy
  have h2 := mfderiv_comp x
    ((hj'.contMDiffAt (j.open_target.mem_nhds (j.map_source hx))).mdifferentiableAt (by simp))
    ((hj.contMDiffAt (j.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  have h3 : LinearIndependent ℝ fun l => frameDeriv e l j x := by
    have h4 : LinearIndependent ℝ fun l => (mfderiv I 𝓘(ℝ, ℍ[ℝ]) j x
        (he.toBasisAt (mem_univ x) l) : ℍ[ℝ]) := (he.toBasisAt (mem_univ x)).linearIndependent.map'
      (mfderiv I 𝓘(ℝ, ℍ[ℝ]) j x).toLinearMap (LinearMap.ker_eq_bot_of_inverse
        (g := (mfderiv 𝓘(ℝ, ℍ[ℝ]) I j.symm (j x)).toLinearMap)
        (LinearMap.ext fun v => congrArg (fun A : E →L[ℝ] E => A v) h2.symm))
    simp only [IsLocalFrameOn.toBasisAt_coe] at h4
    exact h4
  exact (quaternionBasis.is_basis_iff_det.1 ⟨h3, h3.span_eq_top_of_card_eq_finrank'
    (by simp [Quaternion.finrank_eq_four])⟩).ne_zero

/-- **Substitution** in quaternionic coordinates. -/
theorem setIntegral_comp_mul_abs_det {G : EuclideanSpace ℝ (Fin 4) → ℝ} (hG : Continuous G) :
    ∫ x in j.source, G (Quaternion.linearIsometryEquivTuple (j x)) *
      |quaternionBasis.det fun l => frameDeriv e l j x| ∂frameVolume e =
        ∫ z in Quaternion.linearIsometryEquivTuple.symm ⁻¹' j.target, G z := by
  rcases j.source.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · have h1 : j.target = ∅ := by rw [← j.image_source_eq_target, h0, image_empty]
    simp [h0, h1]
  let L : E ≃L[ℝ] ℍ[ℝ] := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Quaternion.finrank_eq_four]
    exact (finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))).trans (by simp))
  let b : Basis (Fin 4) ℝ E := quaternionBasis.map L.symm.toLinearEquiv
  -- the coordinates in the model space and the frame there
  let i : OpenPartialHomeomorph M E := j.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  let f : Fin 4 → (y : E) → TangentSpace 𝓘(ℝ, E) y := fun l y =>
    (mfderiv I 𝓘(ℝ, E) i (i.symm y) (e l (i.symm y)) : E)
  have hs : i.source = j.source := by simp [i]
  have ht : i.target = L ⁻¹' j.target := by simp [i]
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hL' : ContDiff ℝ ∞ L.symm := L.symm.contDiff
  have hic : ContMDiffOn I 𝓘(ℝ, E) ∞ i i.source := by
    rw [hs]
    exact hL'.contMDiff.comp_contMDiffOn hj
  have hi : IsFrameIdentification e f i := by
    refine ⟨hic, ?_, fun x hx l => ?_⟩
    · rw [ht]
      exact hj'.comp hL.contMDiff.contMDiffOn fun y hy => hy
    · have h1 : ∀ y, y = x →
          (mfderiv I 𝓘(ℝ, E) i x (e l x) : E) = mfderiv I 𝓘(ℝ, E) i y (e l y) := by
        rintro _ rfl
        rfl
      exact h1 _ (i.left_inv hx)
  let D : M → ℝ := fun x => b.det fun l => frameDeriv e l i x
  have hD : ContinuousOn D i.source := continuousOn_det_frameDeriv b he i.open_source fun x hx =>
    hic.contMDiffAt (i.open_source.mem_nhds hx)
  have hDj : ∀ x ∈ i.source, D x = quaternionBasis.det fun l => frameDeriv e l j x := fun x hx => by
    show (quaternionBasis.map L.symm.toLinearEquiv).det _ = _
    rw [Basis.det_map]
    congr 1
    funext l
    have h2 : frameDeriv e l i x = L.symm (frameDeriv e l j x) :=
      frameDeriv_clm_apply e l (L.symm : ℍ[ℝ] →L[ℝ] E)
        ((hj.contMDiffAt (j.open_source.mem_nhds (hs ▸ hx))).mdifferentiableAt (by simp))
    rw [Function.comp_apply, h2]
    exact L.apply_symm_apply _
  have hD0 : ∀ x ∈ i.source, D x ≠ 0 := fun x hx =>
    hDj x hx ▸ det_frameDeriv_ne_zero he hj hj' (hs ▸ hx)
  have hm := hi.map_restrict
  have hc : ContinuousOn (fun y => D (i.symm y)) i.target :=
    hD.comp i.continuousOn_symm fun y hy => i.map_target hy
  have hG' : Continuous fun y => G (Quaternion.linearIsometryEquivTuple (L y)) :=
    hG.comp (Quaternion.linearIsometryEquivTuple.continuous.comp L.continuous)
  have h2 : ∫ x in j.source, G (Quaternion.linearIsometryEquivTuple (j x)) *
      |quaternionBasis.det fun l => frameDeriv e l j x| ∂frameVolume e =
        ∫ y in i.target, G (Quaternion.linearIsometryEquivTuple (L y)) * |D (i.symm y)|
          ∂frameVolume f := by
    have h5 : AEStronglyMeasurable (fun y => G (Quaternion.linearIsometryEquivTuple (L y)) *
        |D (i.symm y)|) ((frameVolume f).restrict i.target) :=
      (hG'.continuousOn.mul hc.abs).aestronglyMeasurable i.open_target.measurableSet
    rw [← hm] at h5 ⊢
    rw [integral_map (hi.aemeasurable _) h5, ← hs]
    refine setIntegral_congr_fun i.open_source.measurableSet fun x hx => ?_
    show _ = G (Quaternion.linearIsometryEquivTuple (L (L.symm (j x)))) * |D (i.symm (i x))|
    rw [← hDj x hx, i.left_inv hx, L.apply_symm_apply]
  have h3 : ∫ y in i.target, G (Quaternion.linearIsometryEquivTuple (L y)) * |D (i.symm y)|
          ∂frameVolume f =
        ∫ y in i.target, G (Quaternion.linearIsometryEquivTuple (L y)) ∂b.addHaar := by
    have h6 : ∀ y, b.addHaar (parallelepiped fun l => (f l y : E)) =
        ENNReal.ofReal |D (i.symm y)| := fun y => Measure.addHaar_parallelepiped _ _
    simp only [frameVolume_vectorSpace b.addHaar f, h6]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ ?_ ?_ _ i.open_target.measurableSet]
    · refine setIntegral_congr_fun i.open_target.measurableSet fun y hy => ?_
      have h7 := abs_ne_zero.2 (hD0 _ (i.map_target hy))
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      field_simp
    · exact (hc.abs.aemeasurable i.open_target.measurableSet).ennreal_ofReal.inv
    · filter_upwards [ae_restrict_mem i.open_target.measurableSet] with y hy
      simpa using hD0 _ (i.map_target hy)
  rw [h2, h3]
  have h4 : b.addHaar.map (L.trans Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv) =
      (volume : Measure (EuclideanSpace ℝ (Fin 4))) := by
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume, ← quaternionBasis_map,
      Basis.map_addHaar]
    congr 1
    refine Basis.eq_of_apply_eq fun l => ?_
    exact congrArg Quaternion.linearIsometryEquivTuple (L.apply_symm_apply (quaternionBasis l))
  have h5 : i.target = (L.trans Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv) ⁻¹'
      (Quaternion.linearIsometryEquivTuple.symm ⁻¹' j.target) := by
    rw [ht]
    ext y
    exact iff_of_eq (congrArg (· ∈ j.target)
      (Quaternion.linearIsometryEquivTuple.symm_apply_apply (L y)).symm)
  rw [← h4, h5]
  exact ((L.trans Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv).toHomeomorph
    |>.measurableEmbedding.setIntegral_map _ _).symm

/-- The integral of a radial function in quaternionic coordinates with values in a ball. -/
theorem setIntegral_deriv_mul_abs_det {r : ℝ} (hr0 : 0 ≤ r) (hr : j.target = ball 0 r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {c C : ℝ} (hc : 0 < c) (hC : C < r ^ 2)
    (h0 : ∀ t ≤ c, η t = 1) (h1 : ∀ t, C ≤ t → η t = 0) :
    ∫ x in j.source, deriv η (‖j x‖ ^ 2) * (‖j x‖ ^ 2)⁻¹ *
      |quaternionBasis.det fun l => frameDeriv e l j x| ∂frameVolume e = -Real.pi ^ 2 := by
  have hd0 : ∀ t < c, deriv η t = 0 := fun t ht => by
    have h : η =ᶠ[𝓝 t] fun _ => 1 := by filter_upwards [gt_mem_nhds ht] with s hs using h0 s hs.le
    rw [h.deriv_eq, deriv_const]
  have hG : Continuous fun z : EuclideanSpace ℝ (Fin 4) => deriv η (‖z‖ ^ 2) * (‖z‖ ^ 2)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · have h : (fun z : EuclideanSpace ℝ (Fin 4) =>
          deriv η (‖z‖ ^ 2) * (‖z‖ ^ 2)⁻¹) =ᶠ[𝓝 z] 0 := by
        have h2 : Tendsto (fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖ ^ 2) (𝓝 z) (𝓝 0) := by
          have h3 : Continuous fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖ ^ 2 := continuous_norm.pow 2
          simpa [hz] using h3.tendsto z
        filter_upwards [h2.eventually_lt_const hc] with y hy
        simp [hd0 _ hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr h.symm
    · exact ((hη.continuous_deriv (by simp)).comp (continuous_norm.pow 2)).continuousAt.mul
        ((continuous_norm.pow 2).continuousAt.inv₀ (by simpa using hz))
  rw [← integral_deriv_mul_inv hη hc h0 h1]
  have h := setIntegral_comp_mul_abs_det he hj hj' hG
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [h]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [hr, mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map, not_lt] at hz
  have h3 : C < ‖z‖ ^ 2 := hC.trans_le (pow_le_pow_left₀ hr0 hz 2)
  have h4 : η =ᶠ[𝓝 (‖z‖ ^ 2)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h3] with s hs using h1 s hs.le
  rw [h4.deriv_eq, deriv_const, zero_mul]

end FurtherProofs.InstantonKnot
