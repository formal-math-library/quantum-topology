/-
The equation for orbits that converge exponentially.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Duhamel

/-!
# The equation for orbits that converge exponentially

An orbit `x` of a smooth field `Y` that converges to the zero `κ p` with the rate `η` is described
by the bounded curve `w t = exp (η t) (x t - κ p)`.  It solves an equation in the space of bounded
continuous curves that is smooth in `w` and `p`.

## Main definitions

* `FurtherProofs.SeidelSmith.orbitEquation`

## Main results

* `FurtherProofs.SeidelSmith.contDiffAt_orbitEquation`,
  `FurtherProofs.SeidelSmith.fderiv_orbitEquation_zero`
-/

open Filter Metric Set MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- Families of maps may be pulled back. -/
theorem isSmoothFibreFamily_comp {α α' V U : Type} [TopologicalSpace α] [TopologicalSpace α']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : α → V → U} {r : ℝ} (hg : FloerAnalysis.IsSmoothFibreFamily g r) {φ : α' → α}
    (hφ : Continuous φ) : FloerAnalysis.IsSmoothFibreFamily (fun x => g (φ x)) r where
  contDiffOn x := hg.contDiffOn (φ x)
  continuousOn k := (hg.continuousOn k).comp
    ((hφ.comp continuous_fst).prodMk continuous_snd).continuousOn fun z hz => ⟨mem_univ _, hz.2⟩
  bounded k ρ hρ := by
    obtain ⟨C, hC⟩ := hg.bounded k ρ hρ
    exact ⟨C, fun x => hC (φ x)⟩

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The average of the derivative of the field `Y` between the points `κ p` and `κ p + σ x`. -/
def meanSlope (Y : V → V) (κ : P → V) (σ : ℝ) (z : P × V) : V :=
  ∫ r in (0 : ℝ)..1, fderiv ℝ Y (κ z.1 + (r * σ) • z.2) z.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The average of the derivative gives the difference of the values. -/
theorem smul_meanSlope [CompleteSpace V] {Y : V → V} {κ : P → V} {σ : ℝ} {z : P × V}
    (hY : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Y (κ z.1 + (r * σ) • z.2)) :
    σ • meanSlope Y κ σ z = Y (κ z.1 + σ • z.2) - Y (κ z.1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun r => Y (κ z.1 + (r * σ) • z.2))
    (f' := fun r => σ • fderiv ℝ Y (κ z.1 + (r * σ) • z.2) z.2) (fun r hr => ?_) ?_
  · rw [intervalIntegral.integral_smul] at h
    simpa [meanSlope] using h
  · rw [uIcc_of_le zero_le_one] at hr
    have h1 : HasDerivAt (fun r : ℝ => κ z.1 + (r * σ) • z.2) (σ • z.2) r := by
      simpa using (((hasDerivAt_id r).mul_const σ).smul_const z.2).const_add (κ z.1)
    have := ((hY r hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r h1
    simpa [Function.comp_def] using this
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun r hr => ?_
    have h1 : ContinuousAt (fderiv ℝ Y) (κ z.1 + (r * σ) • z.2) :=
      ((hY r hr).fderiv_right (m := 0) (by simp)).continuousAt
    exact (((h1.comp (f := fun r : ℝ => κ z.1 + (r * σ) • z.2) (by fun_prop)).clm_apply
      continuousAt_const).const_smul σ).continuousWithinAt

/-- The average is smooth. -/
theorem contDiffAt_meanSlope {Y : V → V} {κ : P → V} {q : ℝ × (P × V)}
    (hκ : ContDiffAt ℝ ∞ κ q.2.1)
    (hY : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Y (κ q.2.1 + (r * q.1) • q.2.2)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (P × V) => meanSlope Y κ q.1 q.2) q := by
  refine FurtherTheory.Faithful.contDiffAt_integral
    (f := fun z : (ℝ × (P × V)) × ℝ => fderiv ℝ Y (κ z.1.2.1 + (z.2 * z.1.1) • z.1.2.2) z.1.2.2)
    fun r hr => ?_
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ Y) (κ q.2.1 + (r * q.1) • q.2.2) :=
    (hY r hr).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun z : (ℝ × (P × V)) × ℝ => κ z.1.2.1) (q, r) :=
    ContDiffAt.comp (g := κ) (q, r) hκ (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun z : (ℝ × (P × V)) × ℝ =>
      κ z.1.2.1 + (z.2 * z.1.1) • z.1.2.2) (q, r) := h2.add (by fun_prop)
  exact (ContDiffAt.comp (g := fderiv ℝ Y) (q, r) h1 h3).clm_apply (by fun_prop)

/-- The derivative of the average at zero. -/
theorem fderiv_meanSlope_zero [CompleteSpace V] {Y : V → V} {κ : P → V} {σ : ℝ}
    (hκ : ContDiffAt ℝ ∞ κ 0) (hY : ContDiffAt ℝ ∞ Y (κ 0)) (z : P × V) :
    fderiv ℝ (meanSlope Y κ σ) 0 z = fderiv ℝ Y (κ 0) z.2 := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × (P × V) => meanSlope Y κ q.1 q.2) (σ, 0) :=
    contDiffAt_meanSlope hκ fun r _ => by simpa using hY
  have h2 : DifferentiableAt ℝ (meanSlope Y κ σ) 0 :=
    (ContDiffAt.comp (g := fun q : ℝ × (P × V) => meanSlope Y κ q.1 q.2) (0 : P × V) h1
      (f := fun z => (σ, z)) (by fun_prop)).differentiableAt (by simp)
  have h3 : HasDerivAt (fun ε : ℝ => meanSlope Y κ σ (ε • z))
      (fderiv ℝ (meanSlope Y κ σ) 0 z) 0 := by
    have hl : HasDerivAt (fun ε : ℝ => ε • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have h0 : (0 : ℝ) • z = 0 := zero_smul _ _
    exact HasFDerivAt.comp_hasDerivAt (l := meanSlope Y κ σ) (0 : ℝ) (h0 ▸ h2.hasFDerivAt) hl
  have h4 : ContDiffAt ℝ ∞ (fun ε : ℝ => ∫ r in (0 : ℝ)..1,
      fderiv ℝ Y (κ (ε • z.1) + (r * σ * ε) • z.2) z.2) 0 := by
    refine FurtherTheory.Faithful.contDiffAt_integral
      (f := fun q : ℝ × ℝ => fderiv ℝ Y (κ (q.1 • z.1) + (q.2 * σ * q.1) • z.2) z.2) fun r _ => ?_
    refine ContDiffAt.clm_apply (ContDiffAt.comp (g := fderiv ℝ Y) ((0 : ℝ), r) ?_
      (ContDiffAt.add (ContDiffAt.comp (g := κ) ((0 : ℝ), r) ?_ (by fun_prop)) (by fun_prop)))
      contDiffAt_const
    · exact ContDiffAt.fderiv_right (m := ∞) (by simpa using hY) (by simp)
    · simpa using hκ
  have h5 := (hasDerivAt_id (0 : ℝ)).smul (h4.differentiableAt (by simp)).hasDerivAt
  refine h3.unique ((h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_))
  · simp
  · simp only [meanSlope, Prod.smul_fst, Prod.smul_snd, map_smul, intervalIntegral.integral_smul,
      Pi.smul_apply', id, smul_smul]

/-- The weight `exp (-η t)` on the half line, constant on the other one. -/
def weight (η t : ℝ) : ℝ := Real.exp (-η * max t 0)

/-- The weight is at most one. -/
theorem weight_mem {η : ℝ} (hη : 0 < η) (t : ℝ) : weight η t ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη.le) (le_max_right _ _))⟩

/-- On the half line the weight is the exponential function. -/
theorem weight_of_nonneg {η t : ℝ} (ht : 0 ≤ t) : weight η t = Real.exp (-η * t) := by
  rw [weight, max_eq_left ht]

/-- The averages of the derivative, at the points given by the weight, act smoothly on bounded
curves. -/
theorem exists_isSmoothFibreFamily [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] {Y : V → V}
    {κ : P → V} {η : ℝ} (hη : 0 < η) (hY : ∀ᶠ y in 𝓝 (κ 0), ContDiffAt ℝ ∞ Y y)
    (hκ : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ κ p) :
    ∃ r > 0, (∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : P × V) r, ContDiffAt ℝ ∞ Y (κ z.1 + σ • z.2)) ∧
      FloerAnalysis.IsSmoothFibreFamily (fun t => meanSlope Y κ (weight η t)) r := by
  obtain ⟨δ, hδ, hδY⟩ := Metric.eventually_nhds_iff_ball.1 hY
  have hc : ContinuousAt κ 0 := hκ.self_of_nhds.continuousAt
  obtain ⟨r, hr, hrκ⟩ := Metric.eventually_nhds_iff_ball.1
    (hκ.and (hc.eventually (ball_mem_nhds _ (half_pos hδ))))
  have key : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : P × V) (min r (δ / 2)),
      ContDiffAt ℝ ∞ Y (κ z.1 + σ • z.2) := fun σ hσ z hz => by
    rw [mem_ball_zero_iff, lt_min_iff] at hz
    refine hδY _ ?_
    have h1 := (hrκ z.1 (by simpa using (norm_fst_le z).trans_lt hz.1)).2
    have h2 : ‖σ • z.2‖ < δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans_lt ((norm_snd_le z).trans_lt hz.2)
    rw [dist_eq_norm] at h1
    rw [mem_ball, dist_eq_norm]
    calc ‖κ z.1 + σ • z.2 - κ 0‖ = ‖(κ z.1 - κ 0) + σ • z.2‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < δ := by linarith
  refine ⟨min r (δ / 2), lt_min hr (half_pos hδ), key, ?_⟩
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × (P × V) => meanSlope Y κ q.1 q.2)
      (Icc 0 1 ×ˢ ball 0 (min r (δ / 2))) := fun q hq => by
    refine (contDiffAt_meanSlope (hrκ _ ?_).1 fun ρ hρ => key _ ?_ _ hq.2).contDiffWithinAt
    · have := (mem_ball_zero_iff.1 hq.2).trans_le (min_le_left _ _)
      simpa using (norm_fst_le q.2).trans_lt this
    · exact ⟨mul_nonneg hρ.1 hq.1.1, mul_le_one₀ hρ.2 hq.1.1 hq.1.2⟩
  have h1 := FloerAnalysis.isSmoothFibreFamily_of_contDiffOn (α := Icc (0 : ℝ) 1)
    (uniqueDiffOn_Icc zero_lt_one) hf (κ := Subtype.val) continuous_subtype_val (fun x => x.2)
    isCompact_univ fun x => ⟨x, mem_univ x, rfl⟩
  exact isSmoothFibreFamily_comp h1 (φ := fun t => ⟨weight η t, weight_mem hη t⟩)
    (Continuous.subtype_mk (by unfold weight; fun_prop) _)

section Coordinates

variable {ι : Type} [Fintype ι]

/-- The bounded solutions of `x' = b x` on the half line with start `ξ` along the negative
eigenvalues, constant on the other half line. -/
def expOp (b : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ →ᵇ ι → ℝ :=
  have hb : ∀ (ξ : ι → ℝ) (t : ℝ),
      ‖fun i => if 0 < b i then 0 else Real.exp (b i * max t 0) * ξ i‖ ≤ 1 * ‖ξ‖ := fun ξ t => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    split_ifs with h
    · simp
    · rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h)
        (le_max_right _ _))) (norm_le_pi_norm ξ i) (norm_nonneg _) zero_le_one
  LinearMap.mkContinuous
    { toFun := fun ξ => .ofNormedAddCommGroup
        (fun t i => if 0 < b i then 0 else Real.exp (b i * max t 0) * ξ i)
        (continuous_pi fun i => by split_ifs <;> fun_prop) _ (hb ξ)
      map_add' := fun ξ ξ' => by
        ext t i
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.add_apply,
          BoundedContinuousFunction.add_apply]
        split_ifs <;> ring
      map_smul' := fun x ξ => by
        ext t i
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.smul_apply,
          BoundedContinuousFunction.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
    1 fun ξ => (BoundedContinuousFunction.norm_le (by positivity)).2 (hb ξ)

/-- The values of the solutions. -/
theorem expOp_apply (b ξ : ι → ℝ) (t : ℝ) (i : ι) :
    expOp b ξ t i = if 0 < b i then 0 else Real.exp (b i * max t 0) * ξ i := rfl

variable (P V) in
/-- Bounded curves together with a constant, as bounded curves. -/
def pairOp : P × (ℝ →ᵇ V) →L[ℝ] ℝ →ᵇ P × V :=
  LinearMap.mkContinuous
    { toFun := fun z => .ofNormedAddCommGroup (fun t => (z.1, z.2 t)) (by fun_prop) ‖z‖ fun t =>
        max_le_max le_rfl (z.2.norm_coe_le_norm t)
      map_add' := fun z z' => by ext t <;> rfl
      map_smul' := fun c z => by ext t <;> rfl }
    1 fun z => (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
      rw [one_mul]
      exact max_le_max le_rfl (z.2.norm_coe_le_norm t)

/-- The values of the pair. -/
theorem pairOp_apply (z : P × (ℝ →ᵇ V)) (t : ℝ) : pairOp P V z t = (z.1, z.2 t) := rfl

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Multiplication of bounded curves by the numbers `a i`. -/
def scaleOp (a : ι → ℝ) : (ℝ →ᵇ ι → ℝ) →L[ℝ] ℝ →ᵇ ι → ℝ :=
  (ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ)
    i).compLeftContinuousBounded ℝ

/-- The values of the product. -/
theorem scaleOp_apply (a : ι → ℝ) (w : ℝ →ᵇ ι → ℝ) (t : ℝ) (i : ι) :
    scaleOp a w t i = a i * w t i := rfl

/-- The equation for the rescaled distance `w` of an orbit from its limit `κ p`, with the value `v`
of `ν p` at the start of `w`. -/
def orbitEquation (Y : (ι → ℝ) → ι → ℝ) (κ : P → ι → ℝ) (ν : P → (ι → ℝ) →L[ℝ] N)
    (I : N →L[ℝ] ι → ℝ) (a : ι → ℝ) (η : ℝ) (D : (ℝ →ᵇ ι → ℝ) →L[ℝ] ℝ →ᵇ ι → ℝ)
    (z : (P × N) × (ℝ →ᵇ ι → ℝ)) : ℝ →ᵇ ι → ℝ :=
  z.2 - expOp (fun i => η + a i) (I (z.1.2 - ν z.1.1 (z.2 0) +
    ν 0 (expOp (fun i => η + a i) (z.2 0) 0))) -
    D (FloerAnalysis.fibreMap (fun t => meanSlope Y κ (weight η t))
      (pairOp P (ι → ℝ) (z.1.1, z.2)) - scaleOp a z.2)

variable {Y : (ι → ℝ) → ι → ℝ} {κ : P → ι → ℝ} {ν : P → (ι → ℝ) →L[ℝ] N} {I : N →L[ℝ] ι → ℝ}
  {a : ι → ℝ} {η r : ℝ} {D : (ℝ →ᵇ ι → ℝ) →L[ℝ] ℝ →ᵇ ι → ℝ}

/-- The equation is smooth. -/
theorem contDiffAt_orbitEquation [FiniteDimensional ℝ P]
    (hg : FloerAnalysis.IsSmoothFibreFamily (fun t => meanSlope Y κ (weight η t)) r)
    {z : (P × N) × (ℝ →ᵇ ι → ℝ)} (hν : ContDiffAt ℝ ∞ ν z.1.1) (hz : ‖z‖ < r) :
    ContDiffAt ℝ ∞ (orbitEquation Y κ ν I a η D) z := by
  have he : ContDiff ℝ ∞ fun w : ℝ →ᵇ ι → ℝ => w 0 :=
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) (β := ι → ℝ)).contDiff
  have h0 : ContDiff ℝ ∞ fun z : (P × N) × (ℝ →ᵇ ι → ℝ) => z.2 0 := he.comp contDiff_snd
  have h1 : ContDiffAt ℝ ∞ (fun z : (P × N) × (ℝ →ᵇ ι → ℝ) => FloerAnalysis.fibreMap
      (fun t => meanSlope Y κ (weight η t)) (pairOp P (ι → ℝ) (z.1.1, z.2))) z := by
    refine ContDiffAt.comp (g := FloerAnalysis.fibreMap fun t => meanSlope Y κ (weight η t)) z
      ((FloerAnalysis.contDiffOn_fibreMap hg).contDiffAt (isOpen_ball.mem_nhds ?_))
      ((pairOp P (ι → ℝ)).contDiff.contDiffAt.comp z (by fun_prop))
    refine mem_ball_zero_iff.2 (((pairOp P (ι → ℝ)).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans_lt ?_)
    rw [one_mul]
    exact (max_le_max (norm_fst_le z.1) le_rfl).trans_lt hz
  have h2 : ContDiffAt ℝ ∞ (fun z : (P × N) × (ℝ →ᵇ ι → ℝ) => ν z.1.1 (z.2 0)) z :=
    (ContDiffAt.comp (g := ν) z hν (by fun_prop)).clm_apply h0.contDiffAt
  have h3 : ContDiff ℝ ∞ fun z : (P × N) × (ℝ →ᵇ ι → ℝ) =>
      ν 0 (expOp (fun i => η + a i) (z.2 0) 0) :=
    (ν 0).contDiff.comp (he.comp ((expOp fun i => η + a i).contDiff.comp h0))
  exact (contDiffAt_snd.sub ((expOp fun i => η + a i).contDiff.contDiffAt.comp z
    (I.contDiff.contDiffAt.comp z ((contDiffAt_fst.snd.sub h2).add h3.contDiffAt)))).sub
    (D.contDiff.contDiffAt.comp z (h1.sub ((scaleOp a).contDiff.contDiffAt.comp z contDiffAt_snd)))

/-- The derivative of the equation at zero. -/
theorem fderiv_orbitEquation_zero [FiniteDimensional ℝ P] (hr : 0 < r)
    (hg : FloerAnalysis.IsSmoothFibreFamily (fun t => meanSlope Y κ (weight η t)) r)
    (hκ : ContDiffAt ℝ ∞ κ 0) (hY : ContDiffAt ℝ ∞ Y (κ 0)) (hν : ContDiffAt ℝ ∞ ν 0)
    (hA : ∀ x i, fderiv ℝ Y (κ 0) x i = a i * x i) (z : (P × N) × (ℝ →ᵇ ι → ℝ)) :
    fderiv ℝ (orbitEquation Y κ ν I a η D) 0 z = z.2 - expOp (fun i => η + a i)
      (I (z.1.2 - ν 0 (z.2 0) + ν 0 (expOp (fun i => η + a i) (z.2 0) 0))) := by
  let ev : (ℝ →ᵇ ι → ℝ) →L[ℝ] ι → ℝ := BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)
  let Z := (P × N) × (ℝ →ᵇ ι → ℝ)
  let s₁ : Z →L[ℝ] P := (ContinuousLinearMap.fst ℝ P N).comp (ContinuousLinearMap.fst ℝ _ _)
  let s₂ : Z →L[ℝ] N := (ContinuousLinearMap.snd ℝ P N).comp (ContinuousLinearMap.fst ℝ _ _)
  let s₃ : Z →L[ℝ] (ℝ →ᵇ ι → ℝ) := ContinuousLinearMap.snd ℝ _ _
  have h1 : HasFDerivAt (fun z : Z => ν (s₁ z) (ev (s₃ z))) ((ν 0).comp (ev.comp s₃)) 0 := by
    have := ((hν.differentiableAt (by simp)).hasFDerivAt.comp (0 : Z) s₁.hasFDerivAt).clm_apply
      (ev.comp s₃).hasFDerivAt
    refine this.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp [s₁]
  have h2 : HasFDerivAt (fun z : Z => FloerAnalysis.fibreMap
      (fun t => meanSlope Y κ (weight η t)) (pairOp P (ι → ℝ) (s₁ z, s₃ z)))
      ((scaleOp a).comp s₃) 0 := by
    have h3 := hg.hasFDerivAt_fibreMap (ξ := 0) (by simpa using hr)
    have h4 : HasFDerivAt (fun z : Z => pairOp P (ι → ℝ) (s₁ z, s₃ z))
        ((pairOp P (ι → ℝ)).comp (s₁.prod s₃)) 0 :=
      ((pairOp P (ι → ℝ)).comp (s₁.prod s₃)).hasFDerivAt
    have h5 : pairOp P (ι → ℝ) (s₁ 0, s₃ 0) = 0 := map_zero _
    have h6 := HasFDerivAt.comp (g := FloerAnalysis.fibreMap fun t => meanSlope Y κ (weight η t))
      (0 : Z) (by rw [h5]; exact h3) h4
    refine h6.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    ext t i
    rw [ContinuousLinearMap.comp_apply, FloerAnalysis.fibreApply_apply,
      hg.fderiv.fibreMap_apply (by simpa using hr)]
    exact (congrFun (fderiv_meanSlope_zero hκ hY _) i).trans (hA _ i)
  let b : ι → ℝ := fun i => η + a i
  have h3 : HasFDerivAt (orbitEquation Y κ ν I a η D)
      (s₃ - (expOp b).comp (I.comp (s₂ - (ν 0).comp (ev.comp s₃) +
        (ν 0).comp (ev.comp ((expOp b).comp (ev.comp s₃))))) -
        D.comp ((scaleOp a).comp s₃ - (scaleOp a).comp s₃)) 0 := by
    refine (s₃.hasFDerivAt.sub ((expOp b).hasFDerivAt.comp (0 : Z) (I.hasFDerivAt.comp (0 : Z)
      ((s₂.hasFDerivAt.sub h1).add
        ((ν 0).comp (ev.comp ((expOp b).comp (ev.comp s₃)))).hasFDerivAt)))).sub
      (D.hasFDerivAt.comp (0 : Z) (h2.sub ((scaleOp a).comp s₃).hasFDerivAt))
  rw [h3.fderiv]
  simp [s₂, s₃, ev, b]

end Coordinates

end FurtherProofs.SeidelSmith

end
