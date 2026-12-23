/-
Almost complex structures of ℂ³ that are carried to the standard one off the first axis.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Bent
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.DiscClass

/-!
# Structures that are turned off the first axis

A diffeomorphism of `ℂ³` that turns the third coordinate near a point carries the structure `i` to
another one.  The diffeomorphism fixes the toric brane and the first axis, so that both structures
have the same holomorphic curves on the brane.

## Main definitions and results

* `SkeinCount.ToricDisc.twist`: the diffeomorphisms.
* `SkeinCount.ToricDisc.turned`: the structures.
* `SkeinCount.ToricDisc.isHolomorphic_turned`: they have the holomorphic curves of `i`.
-/

open Canon.Models.CayleyDisc Filter Set SkeinsOnBranes Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold

noncomputable section

namespace SkeinCount.ToricDisc

/-- The angle by which the third coordinate is turned. -/
def angle (x : ℂ × ℂ × ℂ) : ℝ := bump (x.1, x.2.1 - 1, ((‖x.2.2‖ ^ 2 : ℝ) : ℂ))

/-- The angle is smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  bump.contDiff.comp (contDiff_fst.prodMk ((contDiff_snd.fst.sub contDiff_const).prodMk
    (Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).comp contDiff_snd.snd))))

/-- The angle vanishes where the first coordinate is large. -/
theorem angle_eq_zero_of_fst {x : ℂ × ℂ × ℂ} (hx : 1 / 2 ≤ ‖x.1‖) : angle x = 0 :=
  bump.zero_of_le_dist (by
    rw [dist_zero_right]
    exact hx.trans (norm_fst_le ((x.1, x.2.1 - 1, ((‖x.2.2‖ ^ 2 : ℝ) : ℂ)) : ℂ × ℂ × ℂ)))

/-- The angle vanishes near the plane where the second coordinate is zero. -/
theorem angle_eq_zero_of_snd {x : ℂ × ℂ × ℂ} (hx : ‖x.2.1‖ ≤ 1 / 2) : angle x = 0 :=
  bump.zero_of_le_dist (by
    rw [dist_zero_right]
    have h1 := norm_sub_norm_le 1 x.2.1
    rw [norm_one, norm_sub_rev] at h1
    exact (show (1 / 2 : ℝ) ≤ ‖x.2.1 - 1‖ by linarith).trans
      ((norm_fst_le (x.2.1 - 1, ((‖x.2.2‖ ^ 2 : ℝ) : ℂ))).trans
        (norm_snd_le ((x.1, x.2.1 - 1, ((‖x.2.2‖ ^ 2 : ℝ) : ℂ)) : ℂ × ℂ × ℂ))))

/-- The angle vanishes off a compact set. -/
theorem angle_eq_zero {x : ℂ × ℂ × ℂ} (hx : x ∉ Metric.closedBall 0 2) : angle x = 0 := by
  by_contra h
  refine hx (mem_closedBall_zero_iff.2 ?_)
  have h1 : ‖((x.1, x.2.1 - 1, ((‖x.2.2‖ ^ 2 : ℝ) : ℂ)) : ℂ × ℂ × ℂ)‖ < 1 / 2 := by
    by_contra! h1
    exact h (bump.zero_of_le_dist (by rwa [dist_zero_right]))
  simp only [Prod.norm_def, sup_lt_iff, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    abs_pow] at h1
  obtain ⟨h2, h3, h4⟩ := h1
  simp only [Prod.norm_def, sup_le_iff]
  refine ⟨by linarith, ?_, by nlinarith⟩
  have h5 := norm_add_le (x.2.1 - 1) 1
  rw [sub_add_cancel, norm_one] at h5
  linarith

/-- The angle does not change when the third coordinate is turned. -/
theorem angle_turn (x : ℂ × ℂ × ℂ) (t : ℝ) :
    angle (x.1, x.2.1, Complex.exp (t * Complex.I) * x.2.2) = angle x := by
  simp [angle, Complex.norm_exp_ofReal_mul_I]

/-- So its derivative vanishes in the direction in which the third coordinate is turned. -/
theorem fderiv_angle (x : ℂ × ℂ × ℂ) : fderiv ℝ angle x (0, 0, Complex.I * x.2.2) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * x.2.2)
      (Complex.I * x.2.2) 0 := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.mul_const x.2.2
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ => ((x.1, x.2.1, Complex.exp (t * Complex.I) * x.2.2) :
      ℂ × ℂ × ℂ)) (0, 0, Complex.I * x.2.2) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h1)
  have h3 : HasFDerivAt angle (fderiv ℝ angle x)
      (x.1, x.2.1, Complex.exp ((0 : ℝ) * Complex.I) * x.2.2) := by
    simpa using (contDiff_angle.differentiable (by simp) x).hasFDerivAt
  have h4 := h3.comp_hasDerivAt 0 h2
  simp only [Function.comp_def, angle_turn] at h4
  exact h4.unique (hasDerivAt_const _ _)

/-- **The diffeomorphism** that turns the third coordinate by `c` times the angle. -/
def twist (c : ℝ) (x : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (x.1, x.2.1, Complex.exp ((c * angle x : ℝ) * Complex.I) * x.2.2)

/-- It is injective. -/
theorem injective_twist (c : ℝ) : Function.Injective (twist c) := fun x y h => by
  simp only [twist, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : ‖x.2.2‖ = ‖y.2.2‖ := by
    have h := congrArg norm h3
    rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul] at h
  have h5 : angle x = angle y := by rw [angle, angle, h1, h2, h4]
  rw [h5] at h3
  exact Prod.ext h1 (Prod.ext h2 (mul_left_cancel₀ (Complex.exp_ne_zero _) h3))

/-- Where the angle vanishes no point is moved. -/
theorem twist_of_angle_eq_zero (c : ℝ) {x : ℂ × ℂ × ℂ} (hx : angle x = 0) : twist c x = x := by
  simp [twist, hx]

/-- The change of a tangent vector by the derivative of the angle. -/
def shear (c : ℝ) (x : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  (c • fderiv ℝ angle x).smulRight (0, 0, Complex.I * x.2.2)

/-- It has the square zero. -/
theorem shear_shear (c : ℝ) (x v : ℂ × ℂ × ℂ) : shear c x (shear c x v) = 0 := by
  simp only [shear, ContinuousLinearMap.smulRight_apply, map_smul, smul_apply, fderiv_angle,
    smul_zero, zero_smul]

/-- The shear depends smoothly on the point. -/
theorem contDiff_shear (c : ℝ) : ContDiff ℝ ∞ (shear c) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ angle) := contDiff_angle.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun x : ℂ × ℂ × ℂ => Complex.I * x.2.2 :=
    contDiff_const.mul contDiff_snd.snd
  have h3 : ContDiff ℝ ∞ fun x : ℂ × ℂ × ℂ => ((0, 0, Complex.I * x.2.2) : ℂ × ℂ × ℂ) :=
    contDiff_const.prodMk (contDiff_const.prodMk h2)
  exact (h1.const_smul c).smulRight h3

/-- The structure with the parameter zero is multiplication by `i`. -/
private theorem structureMap_zero (b : ℂ) (v : ℂ × ℂ × ℂ) :
    structureMap 0 b v = Complex.I • v := by
  refine (structureMap_apply _ _ _).trans ?_
  simp [Prod.ext_iff]

/-- Multiplication by `i`, sheared. -/
def turnMap (c : ℝ) (x : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  (.id ℝ _ - shear c x).comp ((structureMap 0 0).comp (.id ℝ _ + shear c x))

/-- The sheared multiplication on a vector. -/
theorem turnMap_apply (c : ℝ) (x v : ℂ × ℂ × ℂ) : turnMap c x v =
    Complex.I • (v + shear c x v) - shear c x (Complex.I • (v + shear c x v)) :=
  congrArg (.id ℝ _ - shear c x : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ) (structureMap_zero 0 (v + shear c x v))

/-- The shear carries it to multiplication by `i`. -/
theorem add_shear_turnMap (c : ℝ) (x v : ℂ × ℂ × ℂ) :
    turnMap c x v + shear c x (turnMap c x v) = Complex.I • (v + shear c x v) := by
  rw [turnMap_apply, map_sub, shear_shear, sub_zero, sub_add_cancel]

/-- The square of the sheared multiplication is `-1`. -/
theorem turnMap_turnMap (c : ℝ) (x v : ℂ × ℂ × ℂ) : turnMap c x (turnMap c x v) = -v := by
  rw [turnMap_apply, add_shear_turnMap, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_add,
    shear_shear, add_zero, sub_neg_eq_add, neg_add, neg_add_cancel_right]

/-- **The structure** that the diffeomorphism carries to `i`. -/
def turned (c : ℝ) (x : ℂ × ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x :=
  turnMap c x

/-- The structure is an almost complex structure. -/
theorem isAlmostComplexStructure_turned (c : ℝ) : IsAlmostComplexStructure (turned c) where
  comp_self x := by
    ext1 v
    exact turnMap_turnMap c x v
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 (ContDiff.contDiffAt
    (f := turnMap c) ((contDiff_const.sub (contDiff_shear c)).clm_comp (contDiff_const.clm_comp
      (contDiff_const.add (contDiff_shear c)))))

/-- Where the derivative of the angle vanishes, the structure is `i`. -/
theorem turned_of_fderiv_eq_zero (c : ℝ) {x : ℂ × ℂ × ℂ} (hx : fderiv ℝ angle x = 0) :
    turned c x = acs 0 x := by
  have h (v) : shear c x v = 0 := by simp [shear, hx]
  have h1 (v) : turnMap c x v = structureMap 0 x.2.2 v := by
    rw [turnMap_apply, h, h, add_zero, sub_zero, structureMap_zero]
  ext1 v
  exact h1 v

/-- Turning the third coordinate. -/
def turnThird (a : ℂ) (v : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (v.1, v.2.1, a * v.2.2)

/-- The derivative of the diffeomorphism. -/
theorem fderiv_twist (c : ℝ) (x v : ℂ × ℂ × ℂ) : DifferentiableAt ℝ (twist c) x ∧
    fderiv ℝ (twist c) x v =
      turnThird (Complex.exp ((c * angle x : ℝ) * Complex.I)) (v + shear c x v) := by
  have h1 : HasFDerivAt (fun x => c * angle x) (c • fderiv ℝ angle x) x :=
    (contDiff_angle.differentiable (by simp) x).hasFDerivAt.const_mul c
  have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp x h1).mul_const Complex.I).cexp.mul
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))).hasFDerivAt
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst.prodMk h2)
  refine ⟨h3.differentiableAt, ?_⟩
  rw [show fderiv ℝ (twist c) x = _ from h3.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [turnThird, shear]
  · simp [turnThird, shear]
  · simp [turnThird, shear]
    ring

/-- The diffeomorphism is smooth. -/
theorem contDiff_twist (c : ℝ) : ContDiff ℝ ∞ (twist c) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_angle)).mul
      contDiff_const)).mul contDiff_snd.snd))

/-- The toric brane is not moved. -/
theorem twist_of_mem_range_torus (c : ℝ) {x : ℂ × ℂ × ℂ} (hx : x ∈ range torus) : twist c x = x :=
  twist_of_angle_eq_zero c (angle_eq_zero_of_fst
    (by linarith [one_le_norm_fst_of_mem_range_torus hx]))

/-- The diffeomorphism carries bare maps to bare maps. -/
def twistMap (c : ℝ) (u : BareMap (range torus)) : BareMap (range torus) where
  carrier := u.carrier
  toFun p := twist c (u.toFun p)
  continuous_toFun := (contDiff_twist c).continuous.comp u.continuous_toFun
  mapsTo_boundary _ hp := (congrArg (· ∈ range torus)
    (twist_of_mem_range_torus c (u.mapsTo_boundary hp))).mpr (u.mapsTo_boundary hp)
  isBare p := (u.isBare p).imp fun _ hq => ⟨hq.1, fun h => hq.2 (injective_twist c h)⟩

/-- It carries the structure to `i`. -/
theorem fderiv_twist_turnMap (c : ℝ) (x v : ℂ × ℂ × ℂ) :
    fderiv ℝ (twist c) x (turnMap c x v) = Complex.I • fderiv ℝ (twist c) x v := by
  rw [(fderiv_twist c x _).2, (fderiv_twist c x _).2, add_shear_turnMap]
  simp only [turnThird, Prod.smul_def, smul_eq_mul]
  ring_nf

/-- So it carries holomorphic curves to holomorphic ones. -/
theorem isHolomorphic_twistMap {c : ℝ} {u : BareMap (range torus)}
    (hu : u.IsHolomorphic fun _ => turned c) : (twistMap c u).IsHolomorphic fun _ => acs 0 := by
  refine ⟨(contDiff_twist c).contMDiff.comp hu.1, fun (p : u.carrier) => ?_⟩
  have h (v : EuclideanSpace ℝ (Fin 2)) :
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) (fun p => twist c (u.toFun p)) p v =
        fderiv ℝ (twist c) (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) u.toFun p v) :=
    DFunLike.congr_fun ((fderiv_twist c (u.toFun p) 0).1.hasFDerivAt.hasMFDerivAt.comp p
      (hu.1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  refine (h _).trans ((congrArg (fderiv ℝ (twist c) (u.toFun p)) (hu.2 p)).trans
    ((fderiv_twist_turnMap c _ _).trans ?_))
  exact (structureMap_zero _ _).symm.trans (congrArg (structureMap 0 _) (h _).symm)

/-- **The structures have the holomorphic curves of `i`** on the toric brane. -/
theorem isHolomorphic_of_turned {c : ℝ} {u : BareMap (range torus)}
    (hu : u.IsHolomorphic fun _ => turned c) : u.IsHolomorphic fun _ => acs 0 := by
  have h (p) : twist c (u.toFun p) = u.toFun p := by
    have h1 := FurtherProofs.OoguriVafa.snd_eq_zero_of_isHolomorphic (isHolomorphic_twistMap hu) p
    have h2 : (u.toFun p).2.1 = 0 := congrArg Prod.fst h1
    exact twist_of_angle_eq_zero c (angle_eq_zero_of_snd (by simp [h2]))
  exact (congrArg (fun f => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ f ∧ ∀ p : u.carrier,
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) f p (EuclideanSpace.single 0 (1 : ℝ)) = acs 0 (f p)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) f p (EuclideanSpace.single 1 (1 : ℝ)))) (funext h)).mp
        (isHolomorphic_twistMap hu)

/-! ### Small changes -/

/-- The shears are multiples of each other. -/
theorem shear_eq (c : ℝ) (x v : ℂ × ℂ × ℂ) : shear c x v = c • shear 1 x v := by
  simp [shear, mul_assoc]

/-- For the parameter zero nothing is turned. -/
theorem turnMap_zero (x v : ℂ × ℂ × ℂ) : turnMap 0 x v = Complex.I • v := by
  rw [turnMap_apply, shear_eq 0 x v, zero_smul, add_zero, shear_eq, zero_smul, sub_zero]

/-- So the structure is `i`. -/
theorem turned_zero : turned 0 = acs 0 := by
  funext x
  ext1 v
  exact (turnMap_zero x v).trans (structureMap_zero _ v).symm

/-- Off a compact set that misses the toric brane nothing is turned. -/
theorem exists_support_turned : ∃ K, IsCompact K ∧ Disjoint K (range torus) ∧
    ∀ c, ∀ x ∉ K, turned c x = acs 0 x := by
  have h1 : IsClosed {x : ℂ × ℂ × ℂ | ‖x.1‖ ≤ 1 / 2} :=
    isClosed_le continuous_fst.norm continuous_const
  refine ⟨_, (isCompact_closedBall 0 2).inter_right h1, disjoint_left.2 fun x hx hx' => ?_,
    fun c x hx => turned_of_fderiv_eq_zero c ?_⟩
  · linarith [one_le_norm_fst_of_mem_range_torus hx', mem_ofPred.1 hx.2]
  · have h : angle =ᶠ[𝓝 x] 0 := by
      filter_upwards [(Metric.isClosed_closedBall.inter h1).isOpen_compl.mem_nhds hx] with y hy
      by_cases h2 : y ∈ Metric.closedBall 0 2
      · exact angle_eq_zero_of_fst (not_le.1 fun h => hy ⟨h2, h⟩).le
      · exact angle_eq_zero h2
    rw [h.fderiv_eq, fderiv_zero, Pi.zero_apply]

/-- The shears are bounded. -/
theorem bddAbove_norm_shear : BddAbove (range fun x => ‖shear 1 x‖) := by
  have h1 : HasCompactSupport (shear 1) := .intro (isCompact_closedBall 0 2) fun x hx => by
    have h : angle =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact angle_eq_zero hy
    exact ContinuousLinearMap.ext fun v => by simp [shear, h.fderiv_eq]
  obtain ⟨C, hC⟩ := h1.exists_bound_of_continuous (contDiff_shear 1).continuous
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- A small number for which the turned structures are tame. -/
def scale : ℝ := 1 / (4 * (1 + ⨆ x, ‖shear 1 x‖))

/-- This number is positive. -/
theorem scale_pos : 0 < scale :=
  one_div_pos.2 (mul_pos four_pos (add_pos_of_pos_of_nonneg one_pos
    (Real.iSup_nonneg fun _ => norm_nonneg _)))

/-- The turned structures are as close as their parameters. -/
theorem norm_turnMap_sub_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (x v : ℂ × ℂ × ℂ) :
    ‖turnMap (scale * s) x v - turnMap (scale * t) x v‖ ≤ 5 / 8 * |s - t| * ‖v‖ := by
  set K : ℝ := ⨆ x, ‖shear 1 x‖
  have hN : ‖shear 1 x‖ ≤ K := le_ciSup bddAbove_norm_shear x
  have hK : 0 ≤ K := (norm_nonneg _).trans hN
  have hκ := scale_pos
  have hκK : scale * K ≤ 1 / 4 := by
    rw [scale, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h1 (w) : ‖shear 1 x w‖ ≤ K * ‖w‖ := (shear 1 x).le_of_opNorm_le hN w
  have hI (w : ℂ × ℂ × ℂ) : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : turnMap (scale * s) x v - turnMap (scale * t) x v =
      (scale * (s - t)) • (Complex.I • shear 1 x v - shear 1 x (Complex.I • v)) -
        (scale ^ 2 * (s + t) * (s - t)) • shear 1 x (Complex.I • shear 1 x v) := by
    simp only [turnMap_apply, shear_eq (scale * s), shear_eq (scale * t), smul_add, map_add,
      smul_comm Complex.I (_ : ℝ), map_smul]
    module
  have h3 : ‖Complex.I • shear 1 x v - shear 1 x (Complex.I • v)‖ ≤ 2 * K * ‖v‖ :=
    (norm_sub_le _ _).trans (by
      have h := h1 (Complex.I • v)
      rw [hI] at h ⊢
      linarith [h1 v])
  have h4 : ‖shear 1 x (Complex.I • shear 1 x v)‖ ≤ K * (K * ‖v‖) :=
    (h1 _).trans (mul_le_mul_of_nonneg_left ((hI _).trans_le (h1 v)) hK)
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul _ (s - t),
    abs_of_pos hκ, abs_of_nonneg (mul_nonneg (sq_nonneg scale) (add_nonneg hs.1 ht.1))]
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ.le (abs_nonneg (s - t)))
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (sq_nonneg scale)
    (add_nonneg hs.1 ht.1)) (abs_nonneg (s - t)))
  have h7 : (scale * K) ^ 2 * (s + t) ≤ 1 / 8 := by
    have := pow_le_pow_left₀ (mul_nonneg hκ.le hK) hκK 2
    nlinarith [hs.2, ht.2, hs.1, ht.1, sq_nonneg (scale * K)]
  have h8 := mul_nonneg (abs_nonneg (s - t)) (norm_nonneg v)
  nlinarith [mul_le_mul_of_nonneg_right h7 h8, mul_le_mul_of_nonneg_right hκK h8]

/-- The structures differ in the third coordinate only. -/
theorem turnMap_fst (c : ℝ) (x v : ℂ × ℂ × ℂ) :
    (turnMap c x v).1 = Complex.I * v.1 ∧ (turnMap c x v).2.1 = Complex.I * v.2.1 := by
  rw [turnMap_apply]
  simp [shear]

/-- The length of a vector is at most its Euclidean length. -/
theorem sq_norm_le (v : ℂ × ℂ × ℂ) : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 := by
  rw [Prod.norm_def, Prod.norm_def]
  rcases max_choice ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) with h | h <;> rw [h]
  · nlinarith [sq_nonneg ‖v.2.1‖, sq_nonneg ‖v.2.2‖]
  · rcases max_choice ‖v.2.1‖ ‖v.2.2‖ with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2.1‖, sq_nonneg ‖v.2.2‖]

/-- **The turned structures are close** in the sense of perturbations. -/
theorem isWithin_turned {s t ε : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : |s - t| ≤ ε) (x : ℂ × ℂ × ℂ) :
    IsWithin symplectic (acs 0) ε x (turned (scale * s) x) (turned (scale * t) x) := by
  have h0 (v : ℂ × ℂ × ℂ) : form ![turnMap (scale * s) x v - turnMap (scale * t) x v,
      structureMap 0 x.2.2 (turnMap (scale * s) x v - turnMap (scale * t) x v)] ≤
        ε ^ 2 * form ![v, structureMap 0 x.2.2 v] := by
    have h1 := turnMap_fst (scale * s) x v
    have h2 := turnMap_fst (scale * t) x v
    rw [structureMap_zero, structureMap_zero, form_I_mul, form_I_mul]
    have h3 : ‖(turnMap (scale * s) x v - turnMap (scale * t) x v).2.2‖ ≤ ε * ‖v‖ :=
      (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_turnMap_sub_le hs ht x v).trans
        (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (s - t)]) (norm_nonneg v))))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    simp only [Prod.fst_sub, Prod.snd_sub, h1, h2, sub_self, norm_zero] at h4 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (sq_norm_le v) (sq_nonneg ε)]
  exact fun v => h0 v

/-- **The turned structures are tame.** -/
theorem isTamed_turned {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    symplectic.IsTamed (turned (scale * s)) := by
  have h0 (x v : ℂ × ℂ × ℂ) (hv : v ≠ 0) : 0 < form ![v, turnMap (scale * s) x v] := by
    have h1 := turnMap_fst (scale * s) x v
    have h2 := norm_turnMap_sub_le hs (left_mem_Icc.2 zero_le_one) x v
    have h3 : turnMap (scale * 0) x v = Complex.I • v := by rw [mul_zero, turnMap_zero]
    rw [h3, sub_zero, abs_of_nonneg hs.1] at h2
    have h4 : form ![v, turnMap (scale * s) x v] = form ![v, Complex.I • v] +
        (conj v.2.2 * (turnMap (scale * s) x v - Complex.I • v).2.2).im := by
      rw [form_apply, form_apply, h1.1, h1.2]
      simp [mul_sub]
    have h5 : |(conj v.2.2 * (turnMap (scale * s) x v - Complex.I • v).2.2).im| ≤
        ‖v‖ * (5 / 8 * s * ‖v‖) := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul ((norm_snd_le _).trans (norm_snd_le _))
        (((norm_snd_le _).trans (norm_snd_le _)).trans h2) (norm_nonneg _) (norm_nonneg _)
    have h6 := form_I_mul_pos hv
    rw [form_I_mul] at h6
    rw [h4, form_I_mul]
    nlinarith [neg_abs_le (conj v.2.2 * (turnMap (scale * s) x v - Complex.I • v).2.2).im,
      sq_norm_le v, mul_le_mul_of_nonneg_right hs.2 (sq_nonneg ‖v‖)]
  exact ⟨isAlmostComplexStructure_turned _, fun x v hv => h0 x v hv⟩

/-- **Somewhere the structures differ from `i`.** -/
theorem exists_turned_ne : ∃ x, ∀ c ≠ 0, turned c x ≠ acs 0 x := by
  obtain ⟨x, hx, h⟩ : ∃ x : ℂ × ℂ × ℂ, x.2.2 ≠ 0 ∧ fderiv ℝ angle x ≠ 0 := by
    by_contra! h
    have h1 (z : ℂ) : HasFDerivAt (fun z => angle (0, z, 1 / 10)) (0 : ℂ →L[ℝ] ℝ) z := by
      have h2 := (contDiff_angle.differentiable (by simp) (0, z, 1 / 10)).hasFDerivAt
      rw [h (0, z, 1 / 10) (by norm_num)] at h2
      exact (h2.comp (f := fun z : ℂ => ((0, z, 1 / 10) : ℂ × ℂ × ℂ)) z
        ((hasFDerivAt_const (0 : ℂ) z).prodMk ((hasFDerivAt_id z).prodMk
          (hasFDerivAt_const (1 / 10 : ℂ) z)))).congr_fderiv (ContinuousLinearMap.zero_comp _)
    have h2 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun z => (h1 z).differentiableAt)
      (fun z => (h1 z).fderiv) 1 0
    have h3 : angle (0, 1, 1 / 10) = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      simp [Prod.norm_def, bump]
      norm_num))
    rw [h3, angle_eq_zero_of_snd (by simp)] at h2
    exact one_ne_zero h2
  refine ⟨x, fun c hc hcx => h (ContinuousLinearMap.ext fun v => ?_)⟩
  have h1 (v) : turnMap c x v = Complex.I • v :=
    (DFunLike.congr_fun hcx v).trans (structureMap_zero _ v)
  have h2 := add_shear_turnMap c x v
  rw [h1, smul_add, add_right_inj] at h2
  have h3 : ((c * fderiv ℝ angle x (Complex.I • v) : ℝ) : ℂ) * (Complex.I * x.2.2) =
      Complex.I * (c * fderiv ℝ angle x v : ℝ) * (Complex.I * x.2.2) := by
    simpa [shear, mul_assoc] using congrArg (fun x => x.2.2) h2
  have h4 := congrArg Complex.im (mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero hx) h3)
  rw [Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left hc

end SkeinCount.ToricDisc
