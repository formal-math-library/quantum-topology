/-
The standard instanton and flat connections as solutions of the anti-self-duality equations over
whole cylinders.
-/
import Canon.Lemmas.InstantonFloer.RampInstanton

/-!
# Translation invariant data on a cylinder

For data on `ℝ × V` that do not change with the time, a flat connection without `dt` part is a
solution from itself to itself.  Over the whole round cylinder `ℝ × S³` the standard instanton
`r(t) θ`, `r(t) = σ(2t)`, is a solution from `0` to `θ`, and its time derivative `2 r (1 - r) θ`
is a decaying section in the kernel of its linearised operator.  Run backwards it solves the
equations of self-dual connections, not these.

## Main results

* `SingularInstanton.exists_bound_exp`: exponential bounds from those outside a compact interval.
* `SingularInstanton.StandardCylinder.isCobordismInstanton`: the standard instanton is a solution.
* `SingularInstanton.StandardCylinder.exists_kernel`: the velocity of translations is in the kernel.
* `SingularInstanton.StandardCylinder.not_isCobordismInstanton_reversed`: the orientation matters.
* `SingularInstanton.isCobordismInstanton_const_flat`: flat connections are static solutions.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- A continuous function of the line that is at most `K exp (-2 |t|)` for `|t| > 2` is at most a
multiple of `exp (-2 |t|)` at all times. -/
theorem exists_bound_exp {g : ℝ → ℝ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ t, 2 < |t| → |g t| ≤ K * Real.exp (-2 * |t|)) :
    ∃ C, ∀ t, |g t| ≤ C * Real.exp (-2 * |t|) := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max K (|D| * Real.exp 4), fun t => ?_⟩
  rcases lt_or_ge 2 |t| with ht | ht
  · exact (hK t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : 1 ≤ Real.exp 4 * Real.exp (-2 * |t|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc |g t| ≤ |D| := (hD t (abs_le.1 ht)).trans (le_abs_self D)
      _ ≤ |D| * (Real.exp 4 * Real.exp (-2 * |t|)) := le_mul_of_one_le_right (abs_nonneg D) h1
      _ ≤ max K (|D| * Real.exp 4) * Real.exp (-2 * |t|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

namespace StandardCylinder

open SphereCylinder RampInstanton

/-- The Maurer-Cartan form `θ`, with the component `imUnit a` along `e_{a+1}`. -/
def theta : Form := fun a _ => imUnit a

/-- The 1-form `f(t) θ` on the slices. -/
def thetaPath (f : ℝ → ℝ) : PairPath := fun t => restrict (slices t) (0, f t • theta)

/-- The values of `f(t) θ`. -/
theorem thetaPath_apply (f : ℝ → ℝ) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (thetaPath f t).1 x = 0 ∧ ∀ k, (thetaPath f t).2 k x = f t • imUnit k := by
  simp [thetaPath, restrict, theta, Set.indicator_of_mem (mem_sphere_zero_iff_norm.2 hx)]

/-- The form `f(t) θ` is a smooth section when `f` is smooth. -/
theorem isSmoothSection_thetaPath {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsSmoothSection slices (thetaPath f) := by
  refine ⟨contDiffOn_const (c := (0 : ℍ[ℝ])) |>.congr fun p _ => by simp [thetaPath, restrict],
    fun a => ((hf.comp contDiff_fst).smul (contDiff_const (c := imUnit a))).contDiffOn.congr
      fun p hp => Set.indicator_of_mem (show ‖p.2‖⁻¹ • p.2 ∈ slices p.1 from hp) _,
    fun t x => ⟨by simp [thetaPath, restrict], fun _ => by simp [thetaPath, restrict],
      fun a => ⟨?_, fun hx => Set.indicator_of_notMem hx _⟩⟩⟩
  by_cases hx : x ∈ slices t
  · simp [thetaPath, restrict, Set.indicator_of_mem hx, theta, re_imUnit]
  · simp [thetaPath, restrict, Set.indicator_of_notMem hx]

/-- At the connection `r(t) θ` the linearised operator of the round cylinder carries `f(t) θ`
to `(f′ + (4 r - 2) f) θ`. -/
theorem cobordismOperator_thetaPath {f : ℝ → ℝ} (hf : Differentiable ℝ f) (r : ℝ → ℝ) :
    cobordismOperator slices (fun _ _ => 1) 0 (fun t => (0, r t • theta)) (thetaPath f) =
      thetaPath fun t => deriv f t + (4 * r t - 2) * f t := by
  funext t
  have hu : ∀ s x, ‖x‖ = 1 → (thetaPath f s).1 x = 0 ∧
      ∀ k, (thetaPath f s).2 k x = f s • imUnit k := fun s x hx => thetaPath_apply f s hx
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ slices t
  · have hx1 := mem_sphere_zero_iff_norm.1 hx
    have h0 : (fun s => (thetaPath f s).1 x) = fun _ => (0 : ℍ[ℝ]) :=
      funext fun s => (hu s x hx1).1
    have hc : ∀ k, frameDeriv k ((thetaPath f t).2 k) x = 0 := fun k => by
      rw [frameDeriv_congr_sphere k (g := fun _ => f t • imUnit k)
        (fun y hy => (hu t y hy).2 k) hx1, frameDeriv_const]
    rw [cobordismOperator_fst _ _ _ _ hx1]
    simp [h0, hc, (hu t x hx1).2, fun g => (thetaPath_apply g t hx1).1, theta, Ring.lie_def,
      smul_smul, mul_comm]
  · simp only [cobordismOperator, thetaPath, restrict, Set.indicator_of_notMem hx]
  · have hx1 := mem_sphere_zero_iff_norm.1 hx
    have hc : ∀ a b, frameDeriv a ((thetaPath f t).2 b) x = 0 := fun a b => by
      rw [frameDeriv_congr_sphere a (g := fun _ => f t • imUnit b)
        (fun y hy => (hu t y hy).2 b) hx1, frameDeriv_const]
    have hz : frameDeriv k (thetaPath f t).1 x = 0 := by
      rw [frameDeriv_congr_sphere k (g := fun _ => (0 : ℍ[ℝ])) (fun y hy => (hu t y hy).1) hx1,
        frameDeriv_const]
    have hd : deriv (fun s => (thetaPath f s).2 k x) t = deriv f t • imUnit k := by
      rw [show (fun s => (thetaPath f s).2 k x) = fun s => f s • imUnit k from
        funext fun s => (hu s x hx1).2 k]
      exact ((hf t).hasDerivAt.smul_const _).deriv
    have hl : ⁅(r t • theta) (k + 1) x, f t • imUnit (k + 2)⁆ -
        ⁅(r t • theta) (k + 2) x, f t • imUnit (k + 1)⁆ = (4 * r t * f t) • imUnit k := by
      have h1 : ∀ (p q : ℝ) (v w : ℍ[ℝ]), ⁅p • v, q • w⁆ = (p * q) • ⁅v, w⁆ := fun p q v w => by
        simp [Ring.lie_def, smul_smul, smul_sub, mul_comm]
      have h2 : ⁅imUnit (k + 1), imUnit (k + 2)⁆ = (2 : ℝ) • imUnit k := lie_imUnit k
      have h3 : ⁅imUnit (k + 2), imUnit (k + 1)⁆ = -((2 : ℝ) • imUnit k) := by
        rw [← h2, Ring.lie_def, Ring.lie_def, neg_sub]
      simp only [Pi.smul_apply, theta, h1, h2, h3]
      module
    simp only [cobordismOperator, restrict, Set.indicator_of_mem hx,
      PointCylinder.selfDualPart_round, electric, covDeriv, covCurl, hc, hd, hz, (hu t x hx1).1,
      (hu t x hx1).2, (thetaPath_apply _ t hx1).2 k, add_sub_assoc, hl]
    simp [Ring.lie_def]
    module
  · simp only [cobordismOperator, thetaPath, restrict, Set.indicator_of_notMem hx]

/-- The form `f(t) θ` is an admitted section at the zero model when `f` and `f′` are
exponentially small. -/
theorem thetaPath_mem {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C * Real.exp (-2 * |t|))
    (hC' : ∀ t, |deriv f t| ≤ C * Real.exp (-2 * |t|)) :
    thetaPath f ∈ cobordismSections slices (fun _ _ => 1) 0 0 := by
  have hdec : ∀ (g : ℝ → ℝ) (D : ℝ), (∀ t, |g t| ≤ D * Real.exp (-2 * |t|)) →
      IsDecaying slices (formNorm fun _ _ => 1) (thetaPath g) ∧
        IsDecaying slices (selfDualNorm fun _ _ => 1) (thetaPath g) := fun g D hD => by
    refine ⟨⟨2, two_pos, 3 * D, fun t x hx => ?_⟩, ⟨2, two_pos, 3 * D, fun t x hx => ?_⟩⟩ <;>
    · have hx1 := mem_sphere_zero_iff_norm.1 hx
      have h : 3 * |g t| ≤ 3 * D * Real.exp (-2 * |t|) := by nlinarith [hD t]
      refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) h
      simp [(thetaPath_apply g t hx1).1, (thetaPath_apply g t hx1).2, Matrix.one_apply,
        norm_smul, norm_imUnit]
      nlinarith [sq_nonneg (g t), sq_abs (g t)]
  refine ⟨isSmoothSection_thetaPath hf, (hdec f C hC).1, ?_⟩
  have he : (0 : PairPath) = fun t => (0, (fun _ => (0 : ℝ)) t • theta) := by
    funext t
    simp
    rfl
  rw [he, cobordismOperator_thetaPath (hf.differentiable (by simp))]
  refine ⟨isSmoothSection_thetaPath
    ((contDiff_infty_iff_deriv.1 hf).2.add (contDiff_const.mul hf)), ?_⟩
  refine (hdec _ (3 * C) fun t => ?_).2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, show |(4 : ℝ) * 0 - 2| = 2 by norm_num]
  nlinarith [hC t, hC' t]

/-- The standard instanton as a connection on the cylinder, without `dt` part. -/
def connection : PairPath := fun t => (0, ramp t • theta)

/-- The standard instanton is the standard instanton of the sphere in every slice. -/
theorem connection_eq : connection = fun t => (0, standardInstanton t) := rfl

/-- The derivative of the profile and that of the velocity are exponentially small. -/
theorem velocity_bounds : ∃ C, ∀ t, |2 * ramp t * (1 - ramp t)| ≤ C * Real.exp (-2 * |t|) ∧
    |deriv (fun s => 2 * ramp s * (1 - ramp s)) t| ≤ C * Real.exp (-2 * |t|) := by
  refine ⟨4, fun t => ?_⟩
  have h0 := ramp_pos t
  have h1 : ramp t ≤ 1 := Real.sigmoid_le_one _
  have hs : ramp t * (1 - ramp t) ≤ Real.exp (-2 * |t|) := by
    rcases le_total t 0 with ht | ht
    · have h2 : ramp t ≤ Real.exp (-2 * |t|) := (sigmoid_le_exp _).trans_eq (by
        simp only [abs_of_nonpos ht]; ring_nf)
      nlinarith
    · have h2 : 1 - ramp t ≤ Real.exp (-2 * |t|) := by
        rw [ramp, ← Real.sigmoid_neg]
        exact (sigmoid_le_exp _).trans_eq (by simp only [abs_of_nonneg ht]; ring_nf)
      nlinarith
  have hn : 0 ≤ ramp t * (1 - ramp t) := mul_nonneg h0.le (sub_nonneg.2 h1)
  have hd := ((hasDerivAt_ramp t).const_mul 2).mul ((hasDerivAt_ramp t).const_sub 1)
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  · have hd' : deriv (fun s => 2 * ramp s * (1 - ramp s)) t =
        4 * (ramp t * (1 - ramp t)) * (1 - 2 * ramp t) := by
      refine hd.deriv.trans ?_
      ring
    rw [hd', abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * (ramp t * (1 - ramp t)))]
    calc 4 * (ramp t * (1 - ramp t)) * |1 - 2 * ramp t| ≤ 4 * (ramp t * (1 - ramp t)) * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      _ ≤ 4 * Real.exp (-2 * |t|) := by linarith

/-- The standard instanton solves the equations from `0` to `θ` over the round cylinder. -/
theorem isCobordismInstanton :
    IsCobordismInstanton slices (fun _ _ => 1) 0 0 0 0 0 theta connection := by
  refine ⟨?_, fun t k x hx => ?_⟩
  · set χ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1) with hχdef
    have hχ : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have hg : ContDiff ℝ ∞ fun t => ramp t - χ t := contDiff_ramp.sub hχ
    obtain ⟨V, hV⟩ := velocity_bounds
    have htail : ∀ t, 2 < |t| → |ramp t - χ t| ≤ 1 * Real.exp (-2 * |t|) := fun t ht => by
      rw [one_mul]
      rcases le_total t 0 with h | h
      · rw [abs_of_nonpos h] at ht
        rw [show χ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero,
          abs_of_pos (ramp_pos t)]
        exact (sigmoid_le_exp _).trans_eq (by simp only [abs_of_nonpos h]; ring_nf)
      · rw [abs_of_nonneg h] at ht
        rw [show χ t = 1 from Real.smoothTransition.one_of_one_le (by linarith), abs_sub_comm,
          abs_of_nonneg (show 0 ≤ 1 - ramp t from sub_nonneg.2 (Real.sigmoid_le_one _))]
        unfold ramp
        rw [← Real.sigmoid_neg]
        exact (sigmoid_le_exp _).trans_eq (by simp only [abs_of_nonneg h]; ring_nf)
    have htail' : ∀ t, 2 < |t| → |deriv (fun s => ramp s - χ s) t| ≤
        V * Real.exp (-2 * |t|) := fun t ht => by
      have hχ' : deriv χ t = 0 := by
        rcases le_total t 0 with h | h
        · rw [abs_of_nonpos h] at ht
          refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
          filter_upwards [Iio_mem_nhds (show t < 1 by linarith)] with r hr using
            Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.1 hr])
        · rw [abs_of_nonneg h] at ht
          refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
          filter_upwards [Ioi_mem_nhds ht] with r hr using
            Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.1 hr])
      rw [deriv_fun_sub (hasDerivAt_ramp t).differentiableAt
        (hχ.differentiable (by simp)).differentiableAt, (hasDerivAt_ramp t).deriv, hχ', sub_zero]
      exact (hV t).1
    obtain ⟨C₁, h₁⟩ := exists_bound_exp hg.continuous htail
    obtain ⟨C₂, h₂⟩ := exists_bound_exp (contDiff_infty_iff_deriv.1 hg).2.continuous htail'
    have he : (fun t => restrict (slices t) (connection t - reference 0 0 0 0 theta t)) =
        thetaPath fun t => ramp t - χ t := by
      funext t
      simp only [thetaPath]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [connection, reference, χ, sub_smul]
    rw [he]
    refine thetaPath_mem hg (C := max C₁ C₂) (fun t => (h₁ t).trans ?_) fun t => (h₂ t).trans ?_
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rw [PointCylinder.selfDualPart_round, curvatureElectric]
    have hz : frameDeriv k (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := frameDeriv_const k 0 x
    have h := deriv_standardInstanton_add_curvatureForm t k x
    simp only [connection_eq, covDeriv]
    simpa [hz, Ring.lie_def] using h

/-- The velocity `2 r (1 - r) θ` of the translations of the standard instanton is a non-zero
admitted section in the kernel of its linearised operator. -/
theorem exists_kernel :
    ∃ u ∈ cobordismSections slices (fun _ _ => 1) 0 0,
      cobordismOperator slices (fun _ _ => 1) 0 connection u = 0 ∧ u ≠ 0 := by
  set f : ℝ → ℝ := fun t => 2 * ramp t * (1 - ramp t) with hf
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_ramp).mul
    (contDiff_const.sub contDiff_ramp)
  obtain ⟨C, hC⟩ := velocity_bounds
  refine ⟨thetaPath f, thetaPath_mem hfs (fun t => (hC t).1) fun t => (hC t).2, ?_, fun h => ?_⟩
  · rw [show connection = fun t => (0, ramp t • theta) from rfl,
      cobordismOperator_thetaPath (hfs.differentiable (by simp))]
    funext t
    have hz : deriv f t + (4 * ramp t - 2) * f t = 0 := by
      have hd := (((hasDerivAt_ramp t).const_mul 2).mul ((hasDerivAt_ramp t).const_sub 1)).deriv
      rw [show deriv f t = _ from hd]
      simp only [hf]
      ring
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      simp [thetaPath, restrict, hz]
  · have h1 := congrArg (fun w : PairPath => (w 0).2 0 (1 : ℍ[ℝ])) h
    simp only [(thetaPath_apply f 0 norm_one).2] at h1
    have h2 : f 0 = 0 := by
      have h3 : f 0 • imUnit 0 = 0 := h1
      rcases smul_eq_zero.1 h3 with h3 | h3
      · exact h3
      · simpa [norm_imUnit] using congrArg (fun q : ℍ[ℝ] => ‖q‖) h3
    simp [hf, ramp, Real.sigmoid_zero] at h2
    norm_num at h2

/-- Run backwards, the standard instanton is self-dual and solves no such equations: the
orientation `(∂/∂t, e₁, e₂, e₃)` enters. -/
theorem not_isCobordismInstanton_reversed (β₁ β₀ : Form) :
    ¬IsCobordismInstanton slices (fun _ _ => 1) 0 0 0 0 β₁ β₀ fun t => connection (-t) := by
  rintro ⟨-, h⟩
  have h0 := h 0 0 1 (mem_sphere_zero_iff_norm.2 norm_one)
  have hd : deriv (fun s => (connection (-s)).2 0 (1 : ℍ[ℝ])) 0 =
      (-(2 * ramp 0 * (1 - ramp 0))) • imUnit 0 := by
    have h1 : HasDerivAt ramp (2 * ramp 0 * (1 - ramp 0)) (-(0 : ℝ)) := by
      simpa using hasDerivAt_ramp 0
    have h2 := h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [show (fun s => (connection (-s)).2 0 (1 : ℍ[ℝ])) =
      fun s => (ramp ∘ Neg.neg) s • imUnit 0 from funext fun s => rfl,
      (h2.smul_const (imUnit 0)).deriv]
    simp
  have hz : frameDeriv 0 (0 : ℍ[ℝ] → ℍ[ℝ]) (1 : ℍ[ℝ]) = 0 := frameDeriv_const 0 0 1
  rw [PointCylinder.selfDualPart_round, curvatureElectric, hd] at h0
  have hc : curvatureForm (connection (-0)).2 0 (1 : ℍ[ℝ]) =
      (-(2 * ramp 0 * (1 - ramp 0))) • imUnit 0 := by
    rw [neg_zero, show (connection 0).2 = fun b _ => ramp 0 • imUnit b from rfl,
      curvatureForm_smul_imUnit]
    module
  rw [hc] at h0
  have h2 := congrArg (fun q : ℍ[ℝ] => ⟪q, imUnit 0⟫) h0
  simp [connection, covDeriv, hz, ramp, Real.sigmoid_zero, Ring.lie_def, inner_add_left,
    real_inner_smul_left, norm_imUnit] at h2
  norm_num at h2

end StandardCylinder

/-- For data that do not change with the time, a flat connection of the model without `dt` part
is a solution from itself to itself when the perturbation term vanishes at it. -/
theorem isCobordismInstanton_const_flat {V : Set ℍ[ℝ]} {W : ℝ → Set ℍ[ℝ]} (hW : ∀ t, W t = V)
    (G : Gram4) (P : ℝ → Form → Form) {A₀ : PairPath} {M : Form}
    (hA : ∀ t, ∀ x ∈ V, (A₀ t).1 x = 0 ∧ ∀ k, (A₀ t).2 k x = M k x)
    (hM : ∀ k, ∀ x ∈ V, curvatureForm M k x = 0)
    (hP : ∀ t, ∀ x ∈ V, ∀ k, P t M k x = 0) :
    IsCobordismInstanton W G P A₀ M M M M fun _ => (0, M) := by
  refine ⟨?_, fun t k x hx => ?_⟩
  · have he : (fun t => restrict (W t) (((0, M) : Pair) - reference A₀ M M M M t)) = 0 := by
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
        by_cases hx : x ∈ W t
      · have h := (hA t x (hW t ▸ hx)).1
        simp [restrict, hx, reference, h]
      · simp [restrict, hx]
      · have h := (hA t x (hW t ▸ hx)).2 k
        simp [restrict, hx, reference, h]
      · simp [restrict, hx]
    rw [he]
    have hop : cobordismOperator W G P A₀ 0 = 0 := by
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
        by_cases hx : x ∈ W t
      · simp [cobordismOperator, restrict, hx, divergence, raise, frameDeriv, Ring.lie_def]
      · simp [cobordismOperator, restrict, hx]
      · simp [cobordismOperator, restrict, selfDualPart, starElectric, electric, covDeriv,
          covCurl, frameDeriv, Ring.lie_def]
      · simp [cobordismOperator, restrict, hx]
    have hs : IsSmoothSection W 0 :=
      ⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩
    refine ⟨hs, ⟨1, one_pos, 0, fun t x _ => by simp [formNorm]⟩, ?_⟩
    rw [hop]
    exact ⟨hs, 1, one_pos, 0, fun t x _ => by simp [selfDualNorm]⟩
  · have hx' : x ∈ V := hW t ▸ hx
    simp [selfDualPart, starElectric, curvatureElectric, covDeriv, frameDeriv, Ring.lie_def,
      hM _ x hx', hP t x hx']

end SingularInstanton
