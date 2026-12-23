/-
The number of a framing depends on its first vector only.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingNumber

/-!
# The number of a framing and its first vector

Two framings with the same first vector differ by a turn about it, a map to the non-zero complex
numbers up to homotopy. These numbers commute, so the three-form of the turn vanishes, and the
framings have the same Pontryagin number. A homotopy of the first vector through vector fields
without zeros is followed by a homotopy of framings. So the number of a framing depends on the
homotopy class of its first vector only.

## Main results

* `FurtherProofs.KuperbergFramed.HasFramingNumber.eq_of_vector`: framings with the same first
  vector.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.eq_of_homotopic_vector`: framings whose first
  vectors are homotopic.
-/

open Set Filter Module Manifold Manifold3.KKT Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Multiplication by a complex number in the plane of the last two coordinates. -/
def planeMul : ℂ →L[ℝ] EndThree :=
  LinearMap.toContinuousLinearMap (endMatrix.symm.toLinearMap ∘ₗ
    { toFun := fun z => !![0, 0, 0; 0, z.re, -z.im; 0, z.im, z.re]
      map_add' := fun z w => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun c z => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp })

/-- The matrix of this map. -/
theorem endMatrix_planeMul (z : ℂ) :
    endMatrix (planeMul z) = !![0, 0, 0; 0, z.re, -z.im; 0, z.im, z.re] :=
  endMatrix.apply_symm_apply _

/-- The map which fixes the first coordinate and multiplies the plane of the others by a complex
number. -/
def planeTurn (z : ℂ) : EndThree := endMatrix.symm !![1, 0, 0; 0, 0, 0; 0, 0, 0] + planeMul z

/-- The matrix of this map. -/
theorem endMatrix_planeTurn (z : ℂ) :
    endMatrix (planeTurn z) = !![1, 0, 0; 0, z.re, -z.im; 0, z.im, z.re] := by
  rw [planeTurn, map_add, endMatrix_planeMul, AlgEquiv.apply_symm_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The products of these maps. -/
theorem planeMul_mul (z w : ℂ) : planeMul z * planeMul w = planeMul (z * w) := by
  refine endMatrix.injective ?_
  rw [map_mul, endMatrix_planeMul, endMatrix_planeMul, endMatrix_planeMul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The products of these maps. -/
theorem planeTurn_mul_planeMul (z w : ℂ) : planeTurn z * planeMul w = planeMul (z * w) := by
  refine endMatrix.injective ?_
  rw [map_mul, endMatrix_planeTurn, endMatrix_planeMul, endMatrix_planeMul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The products of these maps. -/
theorem planeTurn_mul (z w : ℂ) : planeTurn z * planeTurn w = planeTurn (z * w) := by
  refine endMatrix.injective ?_
  rw [map_mul, endMatrix_planeTurn, endMatrix_planeTurn, endMatrix_planeTurn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The number one gives the identity. -/
theorem planeTurn_one : planeTurn 1 = 1 := by
  refine endMatrix.injective ?_
  rw [map_one, endMatrix_planeTurn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of a turn. -/
theorem det_planeTurn (z : ℂ) : (planeTurn z).det = Complex.normSq z := by
  rw [← det_endMatrix, endMatrix_planeTurn, Matrix.det_fin_three, Complex.normSq_apply]
  simp

/-- The inverse of a turn. -/
theorem ringInverse_planeTurn {z : ℂ} (hz : z ≠ 0) :
    Ring.inverse (planeTurn z) = planeTurn z⁻¹ := by
  have h1 : planeTurn z * planeTurn z⁻¹ = 1 := by
    rw [planeTurn_mul, mul_inv_cancel₀ hz, planeTurn_one]
  have h2 : planeTurn z⁻¹ * planeTurn z = 1 := by
    rw [planeTurn_mul, inv_mul_cancel₀ hz, planeTurn_one]
  exact Ring.inverse_unit ⟨_, _, h1, h2⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {E F G : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p q : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The three-form of a turn about the first vector vanishes.** -/
theorem cubeTraceForm_planeTurn {z : M → ℂ} {x : M}
    (hz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) z x) (hx : z x ≠ 0) :
    cubeTraceForm (fun y => planeTurn (z y)) x = 0 := by
  have hmc : ∀ v : TangentSpace (𝓡 3) x, ∃ w : ℂ,
      maurerCartan (fun y => planeTurn (z y)) x v = planeMul w := fun v => by
    have hd := ((planeMul.hasFDerivAt.const_add
      (endMatrix.symm !![1, 0, 0; 0, 0, 0; 0, 0, 0])).hasMFDerivAt.comp x hz.hasMFDerivAt).mfderiv
    refine ⟨(z x)⁻¹ * mvfderiv (𝓡 3) z x v, ?_⟩
    rw [maurerCartan_apply, ringInverse_planeTurn hx, ← planeTurn_mul_planeMul]
    exact congrArg (planeTurn (z x)⁻¹ * ·)
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EndThree => L v) hd)
  choose w hw using hmc
  refine ContinuousAlternatingMap.ext fun v => (cubeTraceForm_apply _ x v).trans ?_
  have htr : ∀ e : Equiv.Perm (Fin 3),
      traceThree (maurerCartan (fun y => planeTurn (z y)) x (v (e 0)) *
        maurerCartan (fun y => planeTurn (z y)) x (v (e 1)) *
        maurerCartan (fun y => planeTurn (z y)) x (v (e 2))) =
      traceThree (planeMul (∏ k, w (v k))) := fun e => by
    rw [hw, hw, hw, planeMul_mul, planeMul_mul, ← Equiv.prod_comp e, Fin.prod_univ_three]
  simp only [htr, ← Finset.sum_mul]
  have hsum : ∑ e : Equiv.Perm (Fin 3), (Equiv.Perm.sign e : ℤ) = 0 := by decide
  rw [← Int.cast_sum, hsum, Int.cast_zero, zero_mul]
  rfl

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
/-- A framing changed by a turn about its first vector is homotopic to one changed by a smooth
turn. -/
theorem exists_smooth_planeTurn [SigmaCompactSpace M] (hF : IsFraming o F) {z : M → ℂ}
    (hz : Continuous z) (h0 : ∀ x, z x ≠ 0) :
    ∃ w : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w ∧ (∀ x, w x ≠ 0) ∧
      FramingHomotopic o (frameMul F fun x => planeTurn (z x))
        (frameMul F fun x => planeTurn (w x)) := by
  obtain ⟨w, hw, -⟩ := hz.exists_contMDiff_approx (𝓡 3) ⊤ (ε := fun x => ‖z x‖) hz.norm
    fun x => norm_pos_iff.2 (h0 x)
  have hseg : ∀ (t : unitInterval) x, (1 - (t : ℝ)) • z x + (t : ℝ) • w x ≠ 0 := fun t x h => by
    have h1 : (1 - (t : ℝ)) • z x + (t : ℝ) • w x ∈ ball (z x) ‖z x‖ :=
      convex_ball _ _ (mem_ball_self (norm_pos_iff.2 (h0 x))) (mem_ball.2 (hw x))
        (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    rw [h, mem_ball, dist_zero_left] at h1
    exact lt_irrefl _ h1
  have hc : Continuous planeTurn := planeMul.continuous.const_add _
  refine ⟨w, w.contMDiff, fun x => by simpa using hseg 1 x,
    framingHomotopic_frameMul_segment hF (hc.comp hz) (hc.comp w.contMDiff.continuous)
      fun t x => ?_⟩
  have h1 : (1 - (t : ℝ)) • planeTurn (z x) + (t : ℝ) • planeTurn (w x) =
      planeTurn ((1 - (t : ℝ)) • z x + (t : ℝ) • w x) := by
    rw [planeTurn, planeTurn, planeTurn, map_add, map_smul, map_smul]
    module
  rw [h1, det_planeTurn]
  exact Complex.normSq_pos.2 (hseg t x)

/-- A turn fixes the first coordinate vector. -/
theorem planeTurn_single (z : ℂ) :
    planeTurn z (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i
  rw [← endMatrix_apply, endMatrix_planeTurn]
  fin_cases i <;> simp

/-- The determinant of an endomorphism which fixes the first coordinate vector. -/
theorem det_of_apply_single {X : EndThree}
    (h : X (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) :
    X.det = endMatrix X 1 1 * endMatrix X 2 2 - endMatrix X 1 2 * endMatrix X 2 1 := by
  have h1 : ∀ i, endMatrix X i 0 = (EuclideanSpace.single 0 1 : VecThree) i := fun i => by
    rw [endMatrix_apply, h]
  rw [← det_endMatrix, Matrix.det_fin_three, h1, h1, h1]
  simp

/-- **Framings with the same first vector have the same number.** -/
theorem HasFramingNumber.eq_of_vector [Nonempty M] (hp : HasFramingNumber o F p)
    (hq : HasFramingNumber o G q)
    (h : ∀ x, G x (EuclideanSpace.single 0 1) = F x (EuclideanSpace.single 0 1)) : p = q := by
  have hF := hp.isFraming
  have hG := hq.isFraming
  set A := frameRatio F G with hA
  have hAc : Continuous A := (continuous_frameRatio (X := Unit) (G := fun _ => G) (hG.1.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) hF).comp
    (Continuous.prodMk_right ())
  have hA0 : ∀ x, A x (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := fun x => by
    rw [hA, frameRatio_apply, h, LinearEquiv.symm_apply_apply]
  have hdet : ∀ x, 0 < (A x).det := fun x => det_frameRatio_pos (hF.2 x) (hG.2 x)
  let z : M → ℂ := fun x => (((endMatrix (A x) 1 1 + endMatrix (A x) 2 2) / 2 : ℝ) : ℂ) +
    (((endMatrix (A x) 2 1 - endMatrix (A x) 1 2) / 2 : ℝ) : ℂ) * Complex.I
  have hz : Continuous z := by
    have h1 := fun i j => (continuous_endMatrix i j).comp hAc
    simp only [Function.comp_def] at h1
    have h2 := h1 1 1
    have h3 := h1 2 2
    have h4 := h1 2 1
    have h5 := h1 1 2
    fun_prop
  have hre : ∀ x, (z x).re = (endMatrix (A x) 1 1 + endMatrix (A x) 2 2) / 2 := fun x => by
    simp [z]
  have him : ∀ x, (z x).im = (endMatrix (A x) 2 1 - endMatrix (A x) 1 2) / 2 := fun x => by
    simp [z]
  have hseg : ∀ (t : unitInterval) x,
      0 < ((1 - (t : ℝ)) • A x + (t : ℝ) • planeTurn (z x)).det := fun t x => by
    have h1 := hdet x
    rw [det_of_apply_single (hA0 x)] at h1
    rw [det_of_apply_single (by
      rw [add_apply, smul_apply, smul_apply, hA0, planeTurn_single, ← add_smul, sub_add_cancel,
        one_smul])]
    have e1 : endMatrix (planeTurn (z x)) 1 1 = (z x).re := by rw [endMatrix_planeTurn]; rfl
    have e2 : endMatrix (planeTurn (z x)) 2 2 = (z x).re := by rw [endMatrix_planeTurn]; rfl
    have e3 : endMatrix (planeTurn (z x)) 1 2 = -(z x).im := by rw [endMatrix_planeTurn]; rfl
    have e4 : endMatrix (planeTurn (z x)) 2 1 = (z x).im := by rw [endMatrix_planeTurn]; rfl
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e1, e2, e3, e4,
      hre, him]
    have h2 : 0 ≤ 1 - (1 - (t : ℝ)) ^ 2 := by nlinarith [t.2.1, t.2.2]
    nlinarith [mul_nonneg h2 (sq_nonneg (endMatrix (A x) 1 1 - endMatrix (A x) 2 2)),
      mul_nonneg h2 (sq_nonneg (endMatrix (A x) 1 2 + endMatrix (A x) 2 1))]
  have h0 : ∀ x, z x ≠ 0 := fun x hx => by
    have h1 := hseg 1 x
    have h2 : (1 - ((1 : unitInterval) : ℝ)) • A x + ((1 : unitInterval) : ℝ) • planeTurn (z x) =
        planeTurn (z x) := (segment_ends (A x) (planeTurn (z x))).2
    rw [h2, det_planeTurn, hx, map_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨w, hw, hw0, hzw⟩ := exists_smooth_planeTurn hF hz h0
  have hc : Continuous planeTurn := planeMul.continuous.const_add _
  have hpath := (framingHomotopic_frameMul_segment hF hAc (hc.comp hz) hseg).trans hzw
  rw [hA, frameMul_frameRatio] at hpath
  have hp' := hp.change (A := fun x => planeTurn (w x))
    ((contMDiff_const.add (planeMul.contMDiff.comp hw)) :) fun x => by
      rw [det_planeTurn]
      exact Complex.normSq_pos.2 (hw0 x)
  have hform : cubeTraceForm (fun x => planeTurn (w x)) = 0 := funext fun x =>
    cubeTraceForm_planeTurn (hw.mdifferentiableAt (by simp)) (hw0 x)
  rw [hform] at hp'
  have hint : Manifold.integral (𝓡 3) o
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
    rw [Manifold.integral]
    split_ifs
    · exact finsum_eq_zero_of_forall_eq_zero fun c =>
        MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun y => smul_zero _)
    · rfl
  rw [hint, mul_zero, sub_zero] at hp'
  exact hp'.unique (hq.congr hpath)

omit [T2Space M] [CompactSpace M] in
/-- The first vector of a framing can be moved to one on the same side. -/
theorem exists_framingHomotopic_vector (hE : IsFraming o E) (hF : IsFraming o F)
    {u v : M → VecThree} (hu : Continuous u) (hv : Continuous v)
    (huF : ∀ x, F x (EuclideanSpace.single 0 1) = E x (u x)) (huv : ∀ x, 0 < inner ℝ (u x) (v x)) :
    ∃ F' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x,
      FramingHomotopic o F F' ∧ ∀ x, F' x (EuclideanSpace.single 0 1) = E x (v x) := by
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by simpa [h] using huv x
  set A := frameRatio E F with hA
  have hAc : Continuous A := (continuous_frameRatio (X := Unit) (G := fun _ => F) (hF.1.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) hE).comp
    (Continuous.prodMk_right ())
  have hA0 : ∀ x, A x (EuclideanSpace.single 0 1) = u x := fun x => by
    rw [hA, frameRatio_apply, huF, LinearEquiv.symm_apply_apply]
  have hdet : ∀ x, 0 < (A x).det := fun x => det_frameRatio_pos (hE.2 x) (hF.2 x)
  let w : M → VecThree := fun x => (‖u x‖ ^ 2)⁻¹ • (v x - u x)
  have hw : Continuous w := ((hu.norm.pow 2).inv₀ fun x => pow_ne_zero 2
    (norm_ne_zero_iff.2 (hu0 x))).smul (hv.sub hu)
  let k : unitInterval × M → EndThree := fun z =>
    (1 + (innerSL ℝ (u z.2)).smulRight ((z.1 : ℝ) • w z.2)) * A z.2
  have hinner : ∀ x, inner ℝ (u x) (w x) = inner ℝ (u x) (v x) / ‖u x‖ ^ 2 - 1 := fun x => by
    have := norm_ne_zero_iff.2 (hu0 x)
    rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    field_simp
  have hk : Continuous k := by
    have h2 : Continuous fun z : unitInterval × M => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous fun z : unitInterval × M =>
        (innerSL ℝ (u z.2)).smulRight ((z.1 : ℝ) • w z.2) :=
      (ContinuousLinearMap.smulRightL ℝ VecThree VecThree).continuous₂.comp
        (((innerSL ℝ).continuous.comp (hu.comp continuous_snd)).prodMk
          (h2.smul (hw.comp continuous_snd)))
    exact (continuous_const.add h1).mul (hAc.comp continuous_snd)
  have hkdet : ∀ z, 0 < (k z).det := fun z => by
    have h1 : (k z).det = (1 + inner ℝ (u z.2) ((z.1 : ℝ) • w z.2)) * (A z.2).det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul, map_mul]
      exact congrArg (· * (A z.2).det) (LinearMap.transvection.det
        (innerSL ℝ (u z.2) : VecThree →ₗ[ℝ] ℝ) ((z.1 : ℝ) • w z.2))
    rw [h1, inner_smul_right, hinner]
    refine mul_pos ?_ (hdet _)
    have h2 : 0 < inner ℝ (u z.2) (v z.2) / ‖u z.2‖ ^ 2 :=
      div_pos (huv _) (pow_pos (norm_pos_iff.2 (hu0 _)) 2)
    have h3 := z.1.2.1
    have h4 := z.1.2.2
    rcases h4.eq_or_lt with h5 | h5
    · rw [h5]
      linarith
    · nlinarith
  have hpath := framingHomotopic_frameMul hE hk hkdet
  have h0 : (fun x => k (0, x)) = A := funext fun x => by simp [k]
  rw [h0, hA, frameMul_frameRatio] at hpath
  refine ⟨_, hpath, fun x => ?_⟩
  rw [frameMul_apply (M := M) E (fun x => k (1, x)) (bijective_of_det_pos (hkdet _))]
  refine congrArg (E x) ?_
  change A x (EuclideanSpace.single 0 1) + inner ℝ (u x) (A x (EuclideanSpace.single 0 1)) •
    (((1 : unitInterval) : ℝ) • w x) = v x
  rw [hA0, Icc.coe_one, one_smul, real_inner_self_eq_norm_sq, smul_inv_smul₀ (pow_ne_zero 2
    (norm_ne_zero_iff.2 (hu0 x))), add_sub_cancel]

/-- **The number of a framing depends on the homotopy class of its first vector only**: framings
have the same number if their first vectors, read in a framing `E`, are joined by a path of maps
without zeros. -/
theorem HasFramingNumber.eq_of_homotopic_vector [Nonempty M] (hp : HasFramingNumber o F p)
    (hq : HasFramingNumber o G q) (hE : IsFraming o E) {b : unitInterval × M → VecThree}
    (hb : Continuous b) (h0 : ∀ z, b z ≠ 0)
    (hF : ∀ x, F x (EuclideanSpace.single 0 1) = E x (b (0, x)))
    (hG : ∀ x, G x (EuclideanSpace.single 0 1) = E x (b (1, x))) : p = q := by
  let A : Set unitInterval := {t | ∃ F' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x,
    HasFramingNumber o F' p ∧ ∀ x, F' x (EuclideanSpace.single 0 1) = E x (b (t, x))}
  have hnear : ∀ t : unitInterval, ∀ᶠ s in 𝓝 t, ∀ x : M, 0 < inner ℝ (b (s, x)) (b (t, x)) :=
    fun t => by
      have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
        (K := (univ : Set M)) (P := fun s x => 0 < inner ℝ (b (s, x)) (b (t, x))) fun x _ => by
          have h3 : Continuous fun z : unitInterval × M => (inner ℝ (b z) (b (t, z.2)) : ℝ) :=
            hb.inner (hb.comp (continuous_const.prodMk continuous_snd))
          exact h3.continuousAt.eventually (lt_mem_nhds (real_inner_self_pos.2 (h0 _)))
      simpa using h2
  have hstep : ∀ s t : unitInterval, (∀ x : M, 0 < inner ℝ (b (s, x)) (b (t, x))) →
      s ∈ A → t ∈ A := fun s t hst ⟨F', hF', hv⟩ => by
    obtain ⟨F'', h1, h2⟩ := exists_framingHomotopic_vector hE hF'.isFraming
      (hb.comp (Continuous.prodMk_right s)) (hb.comp (Continuous.prodMk_right t)) hv hst
    exact ⟨F'', hF'.congr h1, h2⟩
  have hclopen : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [hnear t] with s hs hsA
      exact ht (hstep s t hs hsA)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [hnear t] with s hs
      exact hstep t s (fun x => by rw [real_inner_comm]; exact hs x) ht
  obtain ⟨F', hF', hv⟩ : (1 : unitInterval) ∈ A :=
    (hclopen.eq_univ ⟨0, F, hp, hF⟩) ▸ mem_univ _
  exact hF'.eq_of_vector hq fun x => (hG x).trans (hv x).symm

end FurtherProofs.KuperbergFramed

end
