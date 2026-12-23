/-
A ray and a loop in the plane without two points that meet once.
-/
import Canon.Lemmas.Links2.ArcGraph.Extension
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Surface.PointPush.Centre
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A ray and a loop

In the plane without `0` and `1` the real half-line from `1` to infinity and the circle about `1`
through `0` are arcs between punctures.  They meet in the point `2` alone, and no isotopy separates
them.
-/

namespace Published2.ArcGraph

open Set Topology Teichmuller Surface.PointPush

/-- The half-line from `1` to infinity. -/
noncomputable def ray (t : ℝ) : twicePuncturedPlane :=
  ⟨((1 + Real.exp t : ℝ) : ℂ), mem_twicePuncturedPlane.2
    ⟨by exact_mod_cast (by positivity : 1 + Real.exp t ≠ 0),
      by exact_mod_cast fun h : 1 + Real.exp t = 1 => (Real.exp_pos t).ne' (by linarith)⟩⟩

theorem one_add_mul_I_ne_zero (t : ℝ) : 1 + (t : ℂ) * Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem two_div_mem (t : ℝ) : 2 / (1 + (t : ℂ) * Complex.I) ∈ twicePuncturedPlane := by
  refine mem_twicePuncturedPlane.2 ⟨div_ne_zero two_ne_zero (one_add_mul_I_ne_zero t), fun h => ?_⟩
  rw [div_eq_one_iff_eq (one_add_mul_I_ne_zero t)] at h
  have := congrArg Complex.re h
  norm_num at this

/-- The circle about `1` through `0`, from `0` to `0`. -/
noncomputable def loop (t : ℝ) : twicePuncturedPlane :=
  ⟨2 / (1 + t * Complex.I), two_div_mem t⟩

theorem re_ray (t : ℝ) : (ray t : ℂ).re = 1 + Real.exp t :=
  Complex.ofReal_re _

theorem isEmbedding_ray : IsEmbedding ray := by
  have hc : Continuous ray := Continuous.subtype_mk (by fun_prop) _
  have hr : ∀ s, 0 < (ray s : ℂ).re - 1 := fun s => by simp [re_ray, Real.exp_pos]
  have he : IsEmbedding fun s => (⟨ray s, hr s⟩ : {w : twicePuncturedPlane // 0 < (w : ℂ).re - 1}) :=
    .of_leftInverse (f := fun w : {w : twicePuncturedPlane // 0 < (w : ℂ).re - 1} =>
      Real.log ((w.1 : ℂ).re - 1)) (fun s => by simp [re_ray])
      ((by fun_prop : Continuous fun w : {w : twicePuncturedPlane // 0 < (w : ℂ).re - 1} =>
        (w.1 : ℂ).re - 1).log fun w => w.2.ne') (hc.subtype_mk hr)
  exact IsEmbedding.subtypeVal.comp he

theorem isEmbedding_loop : IsEmbedding loop := by
  have hc : Continuous loop := Continuous.subtype_mk
    (continuous_const.div (by fun_prop) one_add_mul_I_ne_zero) _
  refine .of_leftInverse (f := fun w : twicePuncturedPlane => (2 / (w : ℂ)).im) (fun s => ?_) ?_ hc
  · simp [loop]
  · exact Complex.continuous_im.comp (continuous_const.div continuous_subtype_val fun w =>
      (mem_twicePuncturedPlane.1 w.2).1)

theorem range_ray :
    range ray = {w : twicePuncturedPlane | (w : ℂ).im = 0 ∧ 1 < (w : ℂ).re} := by
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Complex.ofReal_im _, by simp [re_ray, Real.exp_pos]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Real.log ((w : ℂ).re - 1), Subtype.ext (Complex.ext ?_ ?_)⟩
    · rw [re_ray, Real.exp_log (sub_pos.2 h2), add_sub_cancel]
    · exact (Complex.ofReal_im _).trans h1.symm

theorem range_loop : range loop = {w : twicePuncturedPlane | ‖(w : ℂ) - 1‖ = 1} := by
  ext w
  have hw := (mem_twicePuncturedPlane.1 w.2).1
  constructor
  · rintro ⟨t, rfl⟩
    have h := one_add_mul_I_ne_zero t
    have h1 : 2 / (1 + (t : ℂ) * Complex.I) - 1 = (1 - t * Complex.I) / (1 + t * Complex.I) := by
      field_simp
      ring
    have h2 : ‖1 - (t : ℂ) * Complex.I‖ = ‖1 + (t : ℂ) * Complex.I‖ := by
      rw [← Complex.norm_conj]
      simp
    show ‖2 / (1 + (t : ℂ) * Complex.I) - 1‖ = 1
    rw [h1, norm_div, h2, div_self (norm_ne_zero_iff.2 h)]
  · intro (h : ‖(w : ℂ) - 1‖ = 1)
    have h1 : (2 / (w : ℂ)).re = 1 := by
      have h2 := congrArg (· ^ 2) h
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im] at h2
      have h3 : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im ≠ 0 := by
        simpa [Complex.normSq_apply] using Complex.normSq_pos.2 hw |>.ne'
      rw [Complex.div_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, zero_div, add_zero, Complex.normSq_apply]
      rw [div_eq_one_iff_eq h3]
      linarith
    refine ⟨(2 / (w : ℂ)).im, Subtype.ext ?_⟩
    have h2 : 1 + ((2 / (w : ℂ)).im : ℂ) * Complex.I = 2 / w := by
      conv_rhs => rw [← Complex.re_add_im (2 / (w : ℂ)), h1]
      simp
    show 2 / (1 + ((2 / (w : ℂ)).im : ℂ) * Complex.I) = w
    rw [h2, div_div_cancel₀ two_ne_zero]

/-- The half-line and the circle meet once. -/
theorem ray_eq_loop_iff {s t : ℝ} : ray s = loop t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have h1 : ((1 + Real.exp s : ℝ) : ℂ) = 2 / (1 + t * Complex.I) := congrArg Subtype.val h
    rw [eq_div_iff (one_add_mul_I_ne_zero t)] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero] at hre him
    exact ⟨by rw [← Real.exp_eq_one_iff]; linarith,
      (mul_eq_zero.1 him).resolve_left (by positivity)⟩
  · rintro ⟨rfl, rfl⟩
    exact Subtype.ext (by simp [ray, loop]; norm_num)

/-- The sphere is locally connected. -/
theorem locallyConnectedSpace_sphere : LocallyConnectedSpace (OnePoint ℂ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).locallyConnectedSpace

/-- Arcs isotopic to the half-line come near to both of its ends. -/
theorem exists_norm_lt_and_lt {A : Set twicePuncturedPlane}
    (hA : IsotopyClass.mk A = IsotopyClass.mk (range ray)) :
    (∃ w ∈ A, ‖(w : ℂ) - 1‖ < 1) ∧ ∃ w ∈ A, 1 < ‖(w : ℂ) - 1‖ := by
  have := locallyConnectedSpace_sphere
  have hS := Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
  have key {q : OnePoint ℂ} (hq : q ∉ range Surface.TwicePuncturedPlane.toSphere) {l : Filter ℝ} [l.NeBot]
      (hl : Filter.Tendsto (fun t => ((ray t : ℂ) : OnePoint ℂ)) l (𝓝 q)) {U : Set (OnePoint ℂ)}
      (hU : IsOpen U) (hqU : q ∈ U) : ∃ w ∈ A, ((w : ℂ) : OnePoint ℂ) ∈ U := by
    obtain ⟨_, hx, w, hw, rfl⟩ := mem_closure_iff.1
      ((mem_closure_iff_of_mk_eq hS.2.1.isEmbedding hS.2.2.1 hA hq).2
        (mem_closure_of_tendsto hl (.of_forall fun t => ⟨_, ⟨t, rfl⟩, rfl⟩))) U hU hqU
    exact ⟨w, hw, hx⟩
  constructor
  · have h1 : Filter.Tendsto (fun t => (ray t : ℂ)) Filter.atBot (𝓝 1) := by
      have h2 : Filter.Tendsto (fun t => ((1 + Real.exp t : ℝ) : ℂ)) Filter.atBot (𝓝 ((1 + 0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_atBot.const_add 1)
      rwa [add_zero, Complex.ofReal_one] at h2
    obtain ⟨w, hw, z, hz, hzw⟩ := key Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere
      ((OnePoint.continuous_coe.tendsto _).comp h1)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
      (mem_image_of_mem _ (Metric.mem_ball_self one_pos))
    rw [OnePoint.coe_injective hzw, mem_ball_iff_norm] at hz
    exact ⟨w, hw, hz⟩
  · have h1 : Filter.Tendsto (fun t => (ray t : ℂ)) Filter.atTop (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      have h2 (t : ℝ) : ‖(ray t : ℂ)‖ = 1 + Real.exp t :=
        (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
      simp only [h2]
      exact Filter.tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop
    obtain ⟨w, hw, hU⟩ := key (fun ⟨z, hz⟩ => OnePoint.coe_ne_infty _ hz)
      (OnePoint.tendsto_coe_infty.comp h1)
      ((isCompact_closedBall (1 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
      (fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty _ hz)
    refine ⟨w, hw, not_le.1 fun h => hU ⟨w, ?_, rfl⟩⟩
    rwa [mem_closedBall_iff_norm]

/-- No isotopy separates the half-line and the circle. -/
theorem inter_nonempty {A B : Set twicePuncturedPlane}
    (hA : IsotopyClass.mk A = IsotopyClass.mk (range ray))
    (hB : IsotopyClass.mk B = IsotopyClass.mk (range loop)) : (A ∩ B).Nonempty := by
  obtain ⟨k, hk, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq hB.symm
  have hk' : IsotopyClass.mk (k.symm '' A) = IsotopyClass.mk (range ray) :=
    (Quot.sound ⟨k.symm, isotopicB_symm_refl hk, rfl⟩ : IsotopyClass.mk A = _).symm.trans hA
  obtain ⟨h, -, hh⟩ := IsotopyClass.isotopicArcs_of_mk_eq hk'.symm
  have hc : IsPreconnected (k.symm '' A) := by
    rw [← hh]
    exact (isPreconnected_range isEmbedding_ray.continuous).image _ h.continuous.continuousOn
  obtain ⟨⟨w, hw, hw1⟩, w', hw', hw1'⟩ := exists_norm_lt_and_lt hk'
  obtain ⟨_, ⟨a, ha, rfl⟩, ha1⟩ := hc.intermediate_value hw hw'
    (f := fun w : twicePuncturedPlane => ‖(w : ℂ) - 1‖) (by fun_prop) ⟨hw1.le, hw1'.le⟩
  refine ⟨a, ha, ?_⟩
  rw [range_loop]
  exact ⟨k.symm a, ha1, k.apply_symm_apply a⟩

/-- The half-line and the circle meet in one point. -/
theorem encard_ray_inter_loop : (range ray ∩ range loop).encard = 1 := by
  refine encard_eq_one.2 ⟨ray 0, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    rw [(ray_eq_loop_iff.1 ht.symm).1, mem_singleton_iff]
  · rintro _ rfl
    exact ⟨⟨0, rfl⟩, 0, (ray_eq_loop_iff.2 ⟨rfl, rfl⟩).symm⟩

end Published2.ArcGraph
