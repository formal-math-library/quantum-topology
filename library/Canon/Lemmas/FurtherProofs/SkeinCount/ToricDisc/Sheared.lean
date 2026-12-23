/-
Almost complex structures of ℂ³ that are sheared off the toric brane and the disc.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricCount
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Tame
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Sheared complex structures on the toric brane

A diffeomorphism of `ℂ³` that moves the points of a small ball in the direction of the third
coordinate turns the complex structure into another one, with the same holomorphic curves as long as
these miss the ball.

## Main results

* `SkeinCount.ToricDisc.exists_shearedStructure`: such structures.
* `SkeinCount.ToricDisc.exists_ne_acs_zero`: one for which the disc on the toric brane is the only
  curve of its class.
-/

open FurtherProofs.OoguriVafa Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The map `v ↦ v + (0, 0, l v)`. -/
def shearMap (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  .id ℝ _ + l.smulRight (0, 0, 1)

theorem shearMap_apply (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) (v : ℂ × ℂ × ℂ) :
    shearMap l v = v + l v • (0, 0, 1) :=
  rfl

/-- The functional of the inverse map. -/
def shearInverse (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) : ℂ × ℂ × ℂ →L[ℝ] ℝ :=
  -(1 + l (0, 0, 1))⁻¹ • l

theorem shearMap_shearInverse {l : ℂ × ℂ × ℂ →L[ℝ] ℝ} (h : 1 + l (0, 0, 1) ≠ 0)
    (v : ℂ × ℂ × ℂ) : shearMap l (shearMap (shearInverse l) v) = v := by
  have h1 : l v + -(1 + l (0, 0, 1))⁻¹ * l v * (1 + l (0, 0, 1)) = 0 := by
    field_simp
    ring
  rw [shearMap_apply, shearMap_apply, map_add, map_smul, add_assoc, ← add_smul, shearInverse]
  convert add_zero v
  rw [← zero_smul ℝ ((0, 0, 1) : ℂ × ℂ × ℂ), ← h1]
  congr 1
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem shearInverse_shearMap {l : ℂ × ℂ × ℂ →L[ℝ] ℝ} (h : 1 + l (0, 0, 1) ≠ 0)
    (v : ℂ × ℂ × ℂ) : shearMap (shearInverse l) (shearMap l v) = v := by
  have h1 : l v + -(1 + l (0, 0, 1))⁻¹ * (l v * (1 + l (0, 0, 1))) = 0 := by
    field_simp
    ring
  rw [shearMap_apply, shearMap_apply, add_assoc, ← add_smul, shearInverse]
  convert add_zero v
  rw [← zero_smul ℝ ((0, 0, 1) : ℂ × ℂ × ℂ), ← h1]
  congr 1
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_add, map_smul]
  ring

/-- The complex structure that `shearMap l` turns into `i`. -/
def sheared (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  (shearMap (shearInverse l)).comp ((structureMap 0 0).comp (shearMap l))

/-- The structure with the parameter zero is multiplication by `i`. -/
private theorem structureMap_zero_eq_smul (b : ℂ) (v : ℂ × ℂ × ℂ) :
    structureMap 0 b v = Complex.I • v := by
  refine (structureMap_apply _ _ _).trans ?_
  simp [Prod.ext_iff]

theorem shearMap_sheared {l : ℂ × ℂ × ℂ →L[ℝ] ℝ} (h : 1 + l (0, 0, 1) ≠ 0) (v : ℂ × ℂ × ℂ) :
    shearMap l (sheared l v) = Complex.I • shearMap l v :=
  (shearMap_shearInverse h _).trans (structureMap_zero_eq_smul _ _)

theorem sheared_sheared {l : ℂ × ℂ × ℂ →L[ℝ] ℝ} (h : 1 + l (0, 0, 1) ≠ 0) (v : ℂ × ℂ × ℂ) :
    sheared l (sheared l v) = -v := by
  refine Function.LeftInverse.injective (shearInverse_shearMap h) ?_
  rw [shearMap_sheared h, shearMap_sheared h, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    map_neg]

/-- The first two coordinates turn as before. -/
theorem sheared_apply (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) (v : ℂ × ℂ × ℂ) :
    sheared l v = Complex.I • v + l v • (0, 0, Complex.I) +
      shearInverse l (Complex.I • (v + l v • (0, 0, 1))) • (0, 0, 1) := by
  rw [sheared, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    structureMap_zero_eq_smul, shearMap_apply, shearMap_apply]
  congr 1
  rw [smul_add, smul_comm]
  simp

/-- For the functional zero nothing changes. -/
theorem sheared_zero (b : ℂ) : sheared 0 = structureMap 0 b := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [sheared_apply, structureMap_apply, shearInverse]
  ext <;> simp

/-- The standard form tames the structure when the functional is small. -/
theorem form_sheared_pos {l : ℂ × ℂ × ℂ →L[ℝ] ℝ} (h : ‖l‖ ≤ 1 / 8) {v : ℂ × ℂ × ℂ} (hv : v ≠ 0) :
    0 < form ![v, sheared l v] := by
  have h0 : ‖((0, 0, 1) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have h1 (w : ℂ × ℂ × ℂ) : |l w| ≤ 1 / 8 * ‖w‖ := (l.le_opNorm w).trans (by gcongr)
  have h2 : |l (0, 0, 1)| ≤ 1 / 8 := (h1 _).trans_eq (by rw [h0, mul_one])
  have h3 := abs_le.1 h2
  set a := l v
  set b := shearInverse l (Complex.I • (v + a • (0, 0, 1)))
  have hb : |b| ≤ 1 / 4 * ‖v‖ := by
    have h4 : ‖Complex.I • (v + a • ((0, 0, 1) : ℂ × ℂ × ℂ))‖ ≤ 9 / 8 * ‖v‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, h0, mul_one, Real.norm_eq_abs]
      linarith [h1 v]
    have h5 : b = -((1 + l (0, 0, 1))⁻¹ * l (Complex.I • (v + a • (0, 0, 1)))) :=
      neg_mul _ _
    have h6 : (1 + l (0, 0, 1))⁻¹ ≤ 8 / 7 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h7 : 0 < 1 + l (0, 0, 1) := by linarith
    rw [h5, abs_neg, abs_mul, abs_inv, abs_of_pos h7]
    calc _ ≤ 8 / 7 * (1 / 8 * (9 / 8 * ‖v‖)) := by
            gcongr
            exact (h1 _).trans (by gcongr)
      _ ≤ _ := by nlinarith [norm_nonneg v]
  have h4 : form ![v, sheared l v] = ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 +
      (conj v.2.2 * (a * Complex.I + b)).im := by
    rw [← form_I_mul, form_apply, form_apply, sheared_apply]
    simp [b, a]
    ring
  have h5 : |(conj v.2.2 * (a * Complex.I + b)).im| ≤ 3 / 8 * ‖v‖ * ‖v.2.2‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    linarith [h1 v, Real.norm_eq_abs a, Real.norm_eq_abs b]
  have h6 : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 := by
    have h7 : ‖v‖ = ‖v.1‖ ∨ ‖v‖ = ‖v.2.1‖ ∨ ‖v‖ = ‖v.2.2‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      rcases max_choice ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) with h | h
      · exact .inl h
      · exact .inr (by rw [h]; exact max_choice _ _)
    rcases h7 with h | h | h <;> rw [h] <;> nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2.1‖,
      sq_nonneg ‖v.2.2‖]
  have h7 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have h8 := norm_pos_iff.2 hv
  rw [h4]
  nlinarith [neg_abs_le (conj v.2.2 * (a * Complex.I + b)).im, norm_nonneg v.2.2]

/-- The structures depend smoothly on the functional. -/
theorem contDiff_sheared {l : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l)
    (h : ∀ x, 1 + l x (0, 0, 1) ≠ 0) : ContDiff ℝ ∞ fun x => sheared (l x) := by
  have h1 {l : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) :
      ContDiff ℝ ∞ fun x => shearMap (l x) := contDiff_const.add (hl.smulRight contDiff_const)
  exact (h1 (((contDiff_const.add (hl.clm_apply contDiff_const)).inv h).neg.smul hl)).clm_comp
    (contDiff_const.clm_comp (h1 hl))

/-- The complex structures with the functionals `l x`. -/
def shearedField (l : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x :=
  sheared (l x)

/-- They are an almost complex structure. -/
theorem isAlmostComplexStructure_shearedField {l : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ →L[ℝ] ℝ}
    (hl : ContDiff ℝ ∞ l) (h : ∀ x, 1 + l x (0, 0, 1) ≠ 0) :
    IsAlmostComplexStructure (shearedField l) where
  comp_self x := by
    ext1 v
    exact sheared_sheared (h x) v
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 (contDiff_sheared hl h).contDiffAt

/-- A function that is constant off a ball about `(0, 0, 3)` only. -/
theorem exists_height : ∃ f : ℂ × ℂ × ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ 1 / 8) ∧
    (∀ x, f x ≠ 0 → x ∈ Metric.closedBall (0, 0, 3) (1 / 2)) ∧ f (0, 0, 3) ≠ 0 := by
  let g : ContDiffBump ((0, 0, 3) : ℂ × ℂ × ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) g.hasCompactSupport
    (g.contDiff (n := ⊤)) (by simp)
  have h0 : 0 < 8 * (C + 1 : ℝ) := by positivity
  refine ⟨fun x => (8 * (C + 1 : ℝ))⁻¹ * g x, contDiff_const.mul g.contDiff, fun x => ?_,
    fun x hx => ?_, mul_ne_zero (inv_ne_zero h0.ne') ?_⟩
  · rw [fderiv_const_mul ((g.contDiff (n := ⊤)).differentiable (by simp) x), norm_smul, norm_inv,
      Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
    linarith [norm_fderiv_le_of_lipschitz ℝ hC (x₀ := x)]
  · by_contra h
    exact hx (mul_eq_zero_of_right _ (g.zero_of_le_dist (not_le.1 h).le))
  · rw [g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)]
    exact one_ne_zero

/-- **Sheared structures**: a tame almost complex structure, other than multiplication by `i`, that
an injective smooth map turns into `i`.  The map keeps the first coordinate, and both change nothing
off a ball about `(0, 0, 3)`. -/
theorem exists_shearedStructure : ∃ (J : ∀ x : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x) (φ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ),
    IsAlmostComplexStructure J ∧ symplectic.IsTamed J ∧ J ≠ acs 0 ∧ ContDiff ℝ ∞ φ ∧
      Function.Injective φ ∧ (∀ x, (φ x).1 = x.1) ∧
      (∀ x ∉ Metric.closedBall (0, 0, 3) (1 / 2), φ x = x ∧ J x = acs 0 x) ∧
      ∀ x v, fderiv ℝ φ x (J x v) = Complex.I • fderiv ℝ φ x v := by
  obtain ⟨f, hf, hd, hs, h0⟩ := exists_height
  have hf' : Differentiable ℝ f := hf.differentiable (by simp)
  have he (x) : 1 + fderiv ℝ f x (0, 0, 1) ≠ 0 := by
    have h1 := (fderiv ℝ f x).le_opNorm (0, 0, 1)
    have h2 : ‖((0, 0, 1) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    rw [h2, mul_one, Real.norm_eq_abs] at h1
    linarith [abs_le.1 (h1.trans (hd x)) |>.1]
  have hφ (x) : HasFDerivAt (fun x => x + f x • ((0, 0, 1) : ℂ × ℂ × ℂ))
      (shearMap (fderiv ℝ f x)) x := (hasFDerivAt_id x).add ((hf' x).hasFDerivAt.smul_const _)
  have hball : ∀ x ∉ Metric.closedBall ((0, 0, 3) : ℂ × ℂ × ℂ) (1 / 2), f x = 0 := fun x hx =>
    not_not.1 fun h => hx (hs x h)
  have hJ : IsAlmostComplexStructure (shearedField (fderiv ℝ f)) :=
    isAlmostComplexStructure_shearedField (hf.fderiv_right (m := ∞) (by simp)) he
  refine ⟨shearedField (fderiv ℝ f), fun x => x + f x • (0, 0, 1), hJ,
    ⟨hJ, fun x v hv => form_sheared_pos (hd x) hv⟩, fun h => ?_,
    contDiff_id.add (hf.smul contDiff_const), fun x y h => ?_, fun x => ?_,
    fun x hx => ⟨?_, ?_⟩, fun x v => ?_⟩
  · -- otherwise the function is constant
    have h1 (x) : fderiv ℝ f x = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 : sheared (fderiv ℝ f x) v = structureMap 0 x.2.2 v :=
        DFunLike.congr_fun (congrFun h x) v
      have h3 := shearMap_sheared (he x) v
      rw [h2, structureMap_apply, shearMap_apply, shearMap_apply] at h3
      simpa using congrArg (fun v => v.2.2.im) h3
    have h2 := is_const_of_fderiv_eq_zero hf' h1 (0, 0, 3) 0
    refine h0 (h2.trans (hball 0 ?_))
    simp [Prod.dist_eq]
    norm_num
  · have h1 : x - y = (f y - f x) • ((0, 0, 1) : ℂ × ℂ × ℂ) := by
      rw [sub_smul]
      linear_combination (exp := 1) h
    have h2 : ‖f y - f x‖ ≤ 1 / 8 * ‖y - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf' x) (fun x _ => hd x)
        (mem_univ x) (mem_univ y)
    have h3 : ‖x - y‖ = ‖f y - f x‖ := by
      rw [h1, norm_smul]
      simp [Prod.norm_def]
    rw [← h3, norm_sub_rev y x] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - y)]))
  · simp
  · simp [hball x hx]
  · have h1 : f =ᶠ[nhds x] fun _ => 0 := Filter.eventually_of_mem
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx) hball
    exact (congrArg sheared (h1.fderiv_eq.trans (fderiv_const_apply _))).trans (sheared_zero _)
  · rw [(hφ x).fderiv]
    exact shearMap_sheared (he x) v

/-- The ball about `(0, 0, 3)` misses the brane. -/
theorem disjoint_ball_torus :
    Disjoint (Metric.closedBall ((0, 0, 3) : ℂ × ℂ × ℂ) (1 / 2)) (range torus) := by
  refine disjoint_left.2 fun x hx hL => ?_
  obtain ⟨z, w, hz, rfl⟩ := exists_of_mem_range_torus hL
  have h1 := (norm_snd_le _).trans (mem_closedBall_iff_norm.1 hx)
  have h2 : ‖w - 0‖ ≤ 1 / 2 := (norm_fst_le _).trans h1
  have h3 : ‖conj (z * w) - 3‖ ≤ 1 / 2 := (norm_snd_le _).trans h1
  have h4 := norm_sub_norm_le (3 : ℂ) (conj (z * w))
  rw [norm_sub_rev, RCLike.norm_ofNat, RCLike.norm_conj, norm_mul, hz, one_mul] at h4
  rw [sub_zero] at h2
  linarith

/-- The ball misses the disc. -/
theorem disc_notMem_ball (p : Canon.Models.CayleyDisc.Surface) :
    disc p ∉ Metric.closedBall ((0, 0, 3) : ℂ × ℂ × ℂ) (1 / 2) := fun h => by
  have h1 : ‖(0 - 3 : ℂ)‖ ≤ 1 / 2 :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (mem_closedBall_iff_norm.1 h))
  norm_num at h1

/-- **Another structure with the same disc**: a tame almost complex structure that is multiplication
by `i` near the toric brane and the disc, but not everywhere, and for which the disc is the only
holomorphic curve of its class. -/
theorem exists_ne_acs_zero : ∃ (J : ∀ x : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x),
    IsAlmostComplexStructure J ∧ symplectic.IsTamed J ∧ J ≠ acs 0 ∧
      (∀ x ∉ Metric.closedBall (0, 0, 3) (1 / 2), J x = acs 0 x) ∧
      ∀ {u : BareMap (range torus)} {A}, (u.IsHolomorphic fun _ => J) →
        HasClass (range torus) u.toFun A → HasClass (range torus) bareDisc.toFun A →
          u.IsIsomorphic bareDisc := by
  obtain ⟨J, φ, hJ, ht, hne, hφ, hφi, hφ1, hball, hφJ⟩ := exists_shearedStructure
  refine ⟨J, hJ, ht, hne, fun x hx => (hball x hx).2, fun {u A} hu hA hD => ?_⟩
  -- the map turns the curve into a holomorphic curve of the same class
  let w : BareMap (range torus) :=
    { carrier := u.carrier
      toFun := φ ∘ u.toFun
      continuous_toFun := hφ.continuous.comp u.continuous_toFun
      mapsTo_boundary p hp := by
        have h := u.mapsTo_boundary hp
        rwa [Function.comp_apply, (hball _ (disjoint_right.1 disjoint_ball_torus h)).1]
      isBare p := (u.isBare p).imp fun q hq => ⟨hq.1, fun h => hq.2 (hφi h)⟩ }
  have hw : w.IsHolomorphic fun _ => acs 0 := by
    refine ⟨hφ.contMDiff.comp hu.1, fun p => ?_⟩
    have h (v) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) (φ ∘ u.toFun) p v =
        fderiv ℝ φ (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) u.toFun p v) := by
      rw [mfderiv_comp p (hφ.contMDiff.mdifferentiable (by simp) _)
        (hu.1.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
      rfl
    exact (h _).trans (((congrArg _ (hu.2 p)).trans (hφJ _ _)).trans
      ((acs_zero_apply _ _).trans (congrArg _ (h _))).symm)
  obtain ⟨A', hA', -⟩ := existsUnique_hasClass w.continuous_toFun w.mapsTo_boundary
  have h1 : ContinuousMap.fst ∘ w.toFun = Prod.fst ∘ u.toFun := funext fun p => hφ1 (u.toFun p)
  have h2 : planeClass A' = planeClass A :=
    (existsUnique_hasClass (continuous_fst.comp u.continuous_toFun) fun p hp =>
      mapsTo_fst_torus (u.mapsTo_boundary hp)).unique
        (h1 ▸ hA'.map ContinuousMap.fst mapsTo_fst_torus)
        (hA.map ContinuousMap.fst mapsTo_fst_torus)
  obtain ⟨e, he, h⟩ := isIsomorphic_bareDisc hw hA' (h2.trans (planeClass_of_bareDisc hD))
  exact ⟨e, he, funext fun p => hφi ((hball _ (disc_notMem_ball _)).1.trans (congrFun h p))⟩

end SkeinCount.ToricDisc
