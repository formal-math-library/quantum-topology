/-
The constant modes of decaying periodic functions on the cylinder over the torus.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderOperator

/-!
# Constant modes on the cylinder over the torus

The mean over a period of a decaying periodic function is a decaying path, and the mean of its
derivative along a vector is the derivative of the mean times the time part of the vector.  A
decaying path has a decaying primitive exactly when its integral over the line is zero.  Hence the
operator of the cylinder has the quadruples whose means have integral zero over the line as its
image, and is injective.

## Main definitions

* `GaugeAnalysis.WebObstructed.IsPath`: smooth paths decaying with all their derivatives.
* `GaugeAnalysis.WebObstructed.cubeMean`: the mean over a period.

## Main results

* `GaugeAnalysis.WebObstructed.exists_cylinderOp_eq_periodic`,
  `GaugeAnalysis.WebObstructed.eq_zero_of_cylinderOp_periodic`,
  `GaugeAnalysis.WebObstructed.integral_cubeMean_cylinderOp`: image and kernel.
-/

open Set Filter MeasureTheory EllipticTorus
open scoped ContDiff Topology
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.WebObstructed

/-- A smooth path whose derivatives decay exponentially at the rate `δ`. -/
structure IsPath (δ : ℝ) (m : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ m
  /-- It decays. -/
  decay : ∀ k : ℕ, ∃ c : ℝ, ∀ t, ‖iteratedDeriv k m t‖ ≤ c * Real.exp (-δ * |t|)

/-- The mean over a period. -/
def cubeMean (f : SpaceTime → ℝ) (t : ℝ) : ℝ := ∫ x in unitCube (Fin 3), f (t, x)

variable {δ : ℝ}

/-- Slices are integrable over a period. -/
theorem integrableOn_slice {f : SpaceTime → ℝ} (hf : IsDecaying δ f) (t : ℝ) :
    IntegrableOn (fun x => f (t, x)) (unitCube (Fin 3)) :=
  integrableOn_unitCube (hf.1.continuous.comp (Continuous.prodMk_right t))

/-- The derivative of a real function, as a complex one. -/
theorem dirDeriv_ofReal {f : SpaceTime → ℝ} (hf : ContDiff ℝ ∞ f) (v : SpaceTime) :
    dirDeriv v (fun p => Complex.ofRealCLM (f p)) = fun p => ((dirDeriv v f p : ℝ) : ℂ) := by
  funext p
  have h := (Complex.ofRealCLM.hasFDerivAt (x := f p)).comp p
    ((hf.differentiable (by simp)) p).hasFDerivAt
  simp only [WebIndexValue.dirDeriv]
  rw [show (fun q => Complex.ofRealCLM (f q)) = ⇑Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  rfl

/-- The derivative of the mean is the mean of the derivative in time. -/
theorem hasDerivAt_cubeMean (hδ : 0 ≤ δ) {f : SpaceTime → ℝ} (hf : IsDecaying δ f) (t : ℝ) :
    HasDerivAt (cubeMean f) (cubeMean (dirDeriv (1, 0) f) t) t := by
  have hF : IsDecaying δ fun p => Complex.ofRealCLM (f p) := hf.clm_comp _
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sliceCoeff hδ hF 0 t)
  rw [dirDeriv_ofReal hf.1, sliceCoeff_ofReal_zero] at h
  have e : cubeMean f = Complex.reCLM ∘ sliceCoeff (fun p => Complex.ofRealCLM (f p)) 0 :=
    funext fun s => by simp [sliceCoeff_ofReal_zero, cubeMean]
  rw [e]
  simpa [cubeMean] using h

/-- The mean of a derivative along a vector. -/
theorem cubeMean_dirDeriv (hδ : 0 ≤ δ) {f : SpaceTime → ℝ} (hf : IsDecaying δ f)
    (hp : IsSlicePeriodic f) (v : SpaceTime) (t : ℝ) :
    cubeMean (dirDeriv v f) t = v.1 * deriv (cubeMean f) t := by
  have hF : IsDecaying δ fun p => Complex.ofRealCLM (f p) := hf.clm_comp _
  have hs : cubeMean (dirDeriv ((0 : ℝ), v.2) f) t = 0 := by
    have h := sliceCoeff_dirDeriv_snd hF (hp.comp Complex.ofRealCLM) v.2 0 t
    rw [dirDeriv_ofReal hf.1, sliceCoeff_ofReal_zero] at h
    simpa [cubeMean] using h
  have hv : ∀ x, dirDeriv v f (t, x) =
      v.1 * dirDeriv (1, 0) f (t, x) + dirDeriv ((0 : ℝ), v.2) f (t, x) := fun x => by
    have : v = v.1 • ((1 : ℝ), (0 : Fin 3 → ℝ)) + (0, v.2) := by simp
    conv_lhs => rw [this]
    simp only [WebIndexValue.dirDeriv, map_add, map_smul, smul_eq_mul]
  have e : cubeMean (dirDeriv v f) t =
      v.1 * cubeMean (dirDeriv (1, 0) f) t + cubeMean (dirDeriv ((0 : ℝ), v.2) f) t := by
    simp only [cubeMean, hv]
    rw [integral_add ((integrableOn_slice (hf.dirDeriv _) t).const_mul _)
      (integrableOn_slice (hf.dirDeriv _) t), integral_const_mul]
  rw [e, hs, add_zero, (hasDerivAt_cubeMean hδ hf t).deriv]

/-- The mean of a decaying function is a decaying path. -/
theorem isPath_cubeMean (hδ : 0 ≤ δ) {f : SpaceTime → ℝ} (hf : IsDecaying δ f) :
    IsPath δ (cubeMean f) := by
  have hit : ∀ k, iteratedDeriv k (cubeMean f) = cubeMean ((dirDeriv (1, 0))^[k] f) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      exact funext fun t => (hasDerivAt_cubeMean hδ (hf.iterate_dirDeriv _ k) t).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun m _ => ?_, fun k => ?_⟩
  · rw [hit]
    exact fun t => (hasDerivAt_cubeMean hδ (hf.iterate_dirDeriv _ m) t).differentiableAt
  · obtain ⟨c, hc⟩ := (hf.iterate_dirDeriv (1, 0) k).exists_bound
    refine ⟨c, fun t => ?_⟩
    rw [hit]
    refine (norm_setIntegral_le_of_norm_le_const (C := c * Real.exp (-δ * |t|))
      (by simp [volume_unitCube]) fun x _ => hc (t, x)).trans_eq ?_
    simp [measureReal_def, volume_unitCube]

/-- The mean of a function of time alone. -/
theorem cubeMean_fst (m : ℝ → ℝ) (t : ℝ) : cubeMean (fun p => m p.1) t = m t := by
  simp [cubeMean, measureReal_def, volume_unitCube]

/-- A decaying path is decaying as a function on the cylinder. -/
theorem IsPath.isDecaying {m : ℝ → ℝ} (hm : IsPath δ m) :
    IsDecaying δ (fun p : SpaceTime => m p.1) := by
  refine ⟨hm.smooth.comp contDiff_fst, fun k => ?_⟩
  obtain ⟨c, hc⟩ := hm.decay k
  refine ⟨c * ‖ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)‖ ^ k, fun q => ?_⟩
  rw [show (fun p : SpaceTime => m p.1) = m ∘ ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hm.smooth q (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hc q.1) (by positivity)

/-- A continuous path bounded by a decaying exponential is integrable. -/
theorem integrable_of_le_exp {c : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, ‖g t‖ ≤ c * Real.exp (-δ * |t|)) : Integrable g := by
  refine Integrable.mono' (g := fun t => c * Real.exp (-δ * |t|)) ?_ hg.aestronglyMeasurable
    (Eventually.of_forall h)
  refine Integrable.const_mul ?_ c
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic hδ 0).congr_fun
    (fun t (ht : t ≤ 0) => by rw [abs_of_nonpos ht, neg_mul_neg]) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hδ) 0).congr_fun
      (fun t (ht : 0 < t) => by rw [abs_of_pos ht]) measurableSet_Ioi⟩

/-- A decaying path tends to zero at both ends. -/
theorem IsPath.tendsto_zero (hδ : 0 < δ) {m : ℝ → ℝ} (hm : IsPath δ m) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) : Tendsto m l (𝓝 0) := by
  obtain ⟨a, ha⟩ := hm.decay 0
  simp only [iteratedDeriv_zero] at ha
  exact squeeze_zero_norm (fun t => ha t) (by
    simpa [Function.comp_def] using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul a).comp hl)

/-- The integral of the derivative of a decaying path is zero. -/
theorem IsPath.integral_deriv (hδ : 0 < δ) {m : ℝ → ℝ} (hm : IsPath δ m) :
    ∫ t, deriv m t = 0 := by
  obtain ⟨c, hc⟩ := hm.decay 1
  simp only [iteratedDeriv_one] at hc
  rw [integral_of_hasDerivAt_of_tendsto
    (fun t => ((hm.smooth.differentiable (by simp)) t).hasDerivAt)
    (integrable_of_le_exp hδ (hm.smooth.continuous_deriv (by simp)) hc)
    (hm.tendsto_zero hδ tendsto_abs_atBot_atTop) (hm.tendsto_zero hδ tendsto_abs_atTop_atTop),
    sub_zero]

/-- A decaying path with derivative zero is zero. -/
theorem IsPath.eq_zero (hδ : 0 < δ) {m : ℝ → ℝ} (hm : IsPath δ m)
    (h : ∀ t, deriv m t = 0) (t : ℝ) : m t = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr fun R =>
    is_const_of_deriv_eq_zero (hm.smooth.differentiable (by simp)) h t R)
    (hm.tendsto_zero hδ tendsto_abs_atTop_atTop)

/-- A decaying path with integral zero has a decaying primitive. -/
theorem exists_primitive (hδ : 0 < δ) {g : ℝ → ℝ} (hg : IsPath δ g) (h0 : ∫ t, g t = 0) :
    ∃ G, IsPath δ G ∧ deriv G = g := by
  obtain ⟨c, hc⟩ := hg.decay 0
  simp only [iteratedDeriv_zero] at hc
  have hi := integrable_of_le_exp hδ hg.smooth.continuous hc
  set G : ℝ → ℝ := fun t => (∫ s in Iic 0, g s) + ∫ s in (0 : ℝ)..t, g s with hG
  have hd : ∀ t, HasDerivAt G (g t) t := fun t =>
    ((hg.smooth.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hIic : ∀ t, G t = ∫ s in Iic t, g s := fun t => by
    simp only [hG]
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    abel
  have hIoi : ∀ t, G t = -∫ s in Ioi t, g s := fun t => by
    rw [hIic t, eq_neg_iff_add_eq_zero, intervalIntegral.integral_Iic_add_Ioi hi.integrableOn
      hi.integrableOn, h0]
  have hder : deriv G = g := funext fun t => (hd t).deriv
  refine ⟨G, ⟨?_, fun k => ?_⟩, hder⟩
  · rw [contDiff_infty_iff_deriv, hder]
    exact ⟨fun t => (hd t).differentiableAt, hg.smooth⟩
  · cases k with
    | succ k => simpa [iteratedDeriv_succ', hder] using hg.decay k
    | zero =>
      refine ⟨c / δ, fun t => ?_⟩
      rw [iteratedDeriv_zero]
      rcases le_or_gt t 0 with ht | ht
      · rw [hIic t]
        refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hδ t).const_mul c)
          ((ae_restrict_iff' measurableSet_Iic).2
            (Eventually.of_forall fun s (hs : s ≤ t) => ?_))).trans ?_
        · have := hc s
          rwa [abs_of_nonpos (hs.trans ht), neg_mul_neg] at this
        · rw [integral_const_mul, integral_exp_mul_Iic hδ, abs_of_nonpos ht, neg_mul_neg]
          exact le_of_eq (by ring)
      · rw [hIoi t, norm_neg]
        refine (norm_integral_le_of_norm_le
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hδ) t).const_mul c)
          ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun s (hs : t < s) => ?_))).trans ?_
        · have := hc s
          rwa [abs_of_pos (ht.trans hs)] at this
        · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hδ), abs_of_pos ht]
          exact le_of_eq (by ring)

/-- A bump of integral one with compact support. -/
theorem exists_bump : ∃ ρ : ℝ → ℝ, (∀ δ, IsPath δ ρ) ∧ ∫ t, ρ t = 1 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  refine ⟨φ.normed volume, fun δ => ⟨hs, fun k => ?_⟩, φ.integral_normed⟩
  have hk : HasCompactSupport (iteratedDeriv k (φ.normed volume)) := by
    induction k with
    | zero => simpa using φ.hasCompactSupport_normed
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  have hcont : Continuous fun t => ‖iteratedDeriv k (φ.normed volume) t‖ * Real.exp (δ * |t|) :=
    (hs.continuous_iteratedDeriv k (by exact_mod_cast le_top)).norm.mul (by fun_prop)
  obtain ⟨c, hc⟩ := hcont.bddAbove_range_of_hasCompactSupport (hk.norm.mul_right)
  refine ⟨c, fun t => ?_⟩
  have := hc ⟨t, rfl⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact this

/-- The mean of an image is the derivative of the mean. -/
theorem cubeMean_cylinderOp (hδ : 0 ≤ δ) {F : Fin 4 → SpaceTime → ℝ}
    (hF : ∀ k, IsDecaying δ (F k) ∧ IsSlicePeriodic (F k)) (k : Fin 4) (t : ℝ) :
    cubeMean (cylinderOp F k) t = deriv (cubeMean (F k)) t := by
  have hm : ∀ j v, cubeMean (dirDeriv v (F j)) t = v.1 * deriv (cubeMean (F j)) t :=
    fun j v => cubeMean_dirDeriv hδ (hF j).1 (hF j).2 v t
  have hi : ∀ j v, IntegrableOn (fun x => dirDeriv v (F j) (t, x)) (unitCube (Fin 3)) :=
    fun j v => integrableOn_slice ((hF j).1.dirDeriv v) t
  simp only [cubeMean] at hm ⊢
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp only [cylinderOp, Fin.cons_zero, timeDiff, spaceDiff, Fin.sum_univ_three]
    rw [integral_add (hi _ _) (((hi _ _).fun_add (hi _ _)).fun_add (hi _ _)),
      integral_add ((hi _ _).fun_add (hi _ _)) (hi _ _), integral_add (hi _ _) (hi _ _)]
    simp [hm, WebIndexValue.axis]
  · simp only [cylinderOp, Fin.cons_succ, timeDiff, spaceDiff]
    rw [integral_add ((hi _ _).fun_sub (hi _ _)) ((hi _ _).fun_sub (hi _ _)),
      integral_sub (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _)]
    simp [hm, WebIndexValue.axis]

/-- The means of an image have integral zero over the line. -/
theorem integral_cubeMean_cylinderOp (hδ : 0 < δ) {F : Fin 4 → SpaceTime → ℝ}
    (hF : ∀ k, IsDecaying δ (F k) ∧ IsSlicePeriodic (F k)) (k : Fin 4) :
    ∫ t, cubeMean (cylinderOp F k) t = 0 := by
  rw [funext (cubeMean_cylinderOp hδ.le hF k)]
  exact (isPath_cubeMean hδ.le (hF k).1).integral_deriv hδ

/-- Removing the mean gives mean zero. -/
theorem isMeanFree_sub_mean (hδ : 0 ≤ δ) {F : Fin 4 → SpaceTime → ℝ}
    (hF : ∀ k, IsDecaying δ (F k) ∧ IsSlicePeriodic (F k)) :
    IsMeanFree δ fun k p => F k p - cubeMean (F k) p.1 := fun k =>
  have hm := (isPath_cubeMean hδ (hF k).1).isDecaying
  ⟨(hF k).1.sub hm, fun t x n => by simp [(hF k).2 t x n], fun t => by
    rw [integral_sub (integrableOn_slice (hF k).1 t) (integrableOn_slice hm t)]
    exact sub_eq_zero.2 (cubeMean_fst (cubeMean (F k)) t).symm⟩

/-- The operator is injective on decaying periodic quadruples. -/
theorem eq_zero_of_cylinderOp_periodic (hδ : 0 < δ) {F : Fin 4 → SpaceTime → ℝ}
    (hF : ∀ k, IsDecaying δ (F k) ∧ IsSlicePeriodic (F k))
    (h : ∀ k p, cylinderOp F k p = 0) : F = 0 := by
  refine eq_zero_of_cylinderOp_eq_zero hδ.le (fun k => ⟨(hF k).1, (hF k).2, fun t => ?_⟩) h
  refine (isPath_cubeMean hδ.le (hF k).1).eq_zero hδ (fun s => ?_) t
  rw [← cubeMean_cylinderOp hδ.le hF k s, cubeMean]
  simp [h]

/-- The decaying periodic quadruples whose means have integral zero are images. -/
theorem exists_cylinderOp_eq_periodic (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {g : Fin 4 → SpaceTime → ℝ} (hg : ∀ k, IsDecaying δ (g k) ∧ IsSlicePeriodic (g k))
    (h0 : ∀ k, ∫ t, cubeMean (g k) t = 0) :
    ∃ F : Fin 4 → SpaceTime → ℝ, (∀ k, IsDecaying δ (F k) ∧ IsSlicePeriodic (F k)) ∧
      ∀ k p, cylinderOp F k p = g k p := by
  obtain ⟨F, hF, he⟩ := exists_cylinderOp_eq hδ.le hδ' (isMeanFree_sub_mean hδ.le hg)
  choose G hG hG' using fun k => exists_primitive hδ (isPath_cubeMean hδ.le (hg k).1) (h0 k)
  refine ⟨fun k p => F k p + G k p.1, fun k => ⟨(hF k).1.add (hG k).isDecaying,
    fun t x n => by simp [(hF k).2.1 t x n]⟩, fun k p => ?_⟩
  have hd : ∀ j v, dirDeriv v (fun q => F j q + G j q.1) p =
      dirDeriv v (F j) p + v.1 * deriv (G j) p.1 := fun j v => by
    rw [dirDeriv_add (f := F j) (g := fun q : SpaceTime => G j q.1) (hF j).1.1
      ((hG j).smooth.comp contDiff_fst) v p]
    congr 1
    rw [WebIndexValue.dirDeriv, show (fun q : SpaceTime => G j q.1) = G j ∘ Prod.fst from rfl,
      fderiv_comp p ((hG j).smooth.differentiable (by simp) p.1) differentiableAt_fst, fderiv_fst]
    simp
  refine Fin.cases ?_ (fun μ => ?_) k
  · have := he 0 p
    simp only [cylinderOp, Fin.cons_zero, timeDiff, spaceDiff, hd, WebIndexValue.axis, hG'] at this ⊢
    simp [Fin.sum_univ_three] at this ⊢
    linarith
  · have := he μ.succ p
    simp only [cylinderOp, Fin.cons_succ, timeDiff, spaceDiff, hd, WebIndexValue.axis, hG'] at this ⊢
    simp at this ⊢
    linarith

end GaugeAnalysis.WebObstructed

end
