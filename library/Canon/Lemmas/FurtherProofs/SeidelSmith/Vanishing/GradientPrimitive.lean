/-
The primitive of a Kähler form on the stable manifolds of a fold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.OneForm
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Gradient
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.OrbitIntegral

/-!
# The primitive of a Kähler form on the stable manifolds of a fold

The orbits of the gradient field of a fold that converge to critical points fill manifolds on which
a primitive of the Kähler form is, up to the differential of a function, that of the limits.  The
function is an integral along the orbits.

## Main results

* `FurtherProofs.SeidelSmith.oneForm_orbit`
* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_orbitPrimitive`
-/

open Filter Function Metric Set MeasureTheory SeidelSmith SeidelSmith.Transport
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

section Orbit

variable {P E N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup N] [NormedSpace ℝ N] {x : (P × E) × N → ℝ → E}
  {Y : P × E → E} {Θ : ℝ × (P × E) → E} {η : P × E → E →L[ℝ] ℝ} {q : (P × E) × N}

/-- **A one-form along moving orbits.**  If the exterior derivative vanishes on the velocity and the
derivatives of the orbits in a direction, then the one-form changes along them by the derivative of
its integral. -/
theorem oneForm_orbit (hη : ContDiff ℝ ∞ η) (hΘ : ContDiff ℝ ∞ Θ)
    (hx : ∀ᶠ q in 𝓝 q, ContDiffAt ℝ ∞ (fun q => x q 0) q)
    (hΘx : ∀ᶠ q in 𝓝 q, ∀ t, 0 ≤ t → Θ (t, (q.1.1, x q 0)) = x q t ∧
      HasDerivAt (fun t => Θ (t, (q.1.1, x q 0))) (Y (q.1.1, x q t)) t) {v : E} {n : N}
    (h0 : ∀ t, 0 ≤ t → kahlerForm η (q.1.1, x q t) (Y (q.1.1, x q t))
      (fderiv ℝ (fun q => x q t) q ((0, v), n)) = 0) {T : ℝ} (hT : 0 ≤ T) :
    η (q.1.1, x q T) (fderiv ℝ (fun q => x q T) q ((0, v), n)) -
        η (q.1.1, x q 0) (fderiv ℝ (fun q => x q 0) q ((0, v), n)) =
      fderiv ℝ (fun q => ∫ t in (0 : ℝ)..T, η (q.1.1, x q t) (Y (q.1.1, x q t))) q ((0, v), n) := by
  set ζ : (P × E) × N := ((0, v), n) with hζ
  let u : ((P × E) × N) × ℝ → E := fun b => Θ (b.2 * T, (b.1.1.1, x b.1 0))
  have hu : ∀ᶠ q in 𝓝 q, ∀ t, ContDiffAt ℝ ∞ u (q, t) := by
    filter_upwards [hx] with q hq t
    refine hΘ.contDiffAt.comp (q, t) ((contDiffAt_snd.mul contDiffAt_const).prodMk
      (contDiffAt_fst.fst.fst.prodMk (hq.comp (q, t) contDiffAt_fst)))
  have hT' : ∀ t, 0 ≤ t → 0 ≤ t * T := fun t ht => mul_nonneg ht hT
  have h1 : ∀ᶠ q in 𝓝 q, ∀ t, 0 ≤ t → u (q, t) = x q (t * T) ∧
      fderiv ℝ u (q, t) (0, 1) = T • Y (q.1.1, x q (t * T)) := by
    filter_upwards [hu, hΘx] with q hq hqx t ht
    refine ⟨(hqx _ (hT' t ht)).1, ?_⟩
    have h2 := ((hq t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))
    have h3 := (hqx _ (hT' t ht)).2.scomp t ((hasDerivAt_id t).mul_const T)
    rw [one_mul] at h3
    exact h2.unique h3
  have h2 : ∀ t, 0 ≤ t → fderiv ℝ u (q, t) (ζ, 0) = fderiv ℝ (fun q => x q (t * T)) q ζ :=
    fun t ht => by
      have h3 := HasFDerivAt.comp (g := u) (f := fun q => (q, t)) q
        ((hu.self_of_nhds t).differentiableAt (by simp)).hasFDerivAt
        ((hasFDerivAt_id q).prodMk (hasFDerivAt_const t q))
      have h4 : (fun q => x q (t * T)) =ᶠ[𝓝 q] u ∘ fun q => (q, t) :=
        h1.mono fun q hq => (hq t ht).1.symm
      rw [(h3.congr_of_eventuallyEq h4).fderiv]
      rfl
  have h3 := oneForm_sub_eq_fderiv_integral (η := fun b => η (b.1.1.1, u b)) (u := u) (p := q)
    (w := ζ) (fun t _ => hη.contDiffAt.comp (q, t)
      (contDiffAt_fst.fst.fst.prodMk (hu.self_of_nhds t))) (fun t _ => hu.self_of_nhds t)
    fun t ht => by
      have h4 : HasFDerivAt (fun b => η (b.1.1.1, u b)) _ (q, t) :=
        (hη.differentiable (by simp) _).hasFDerivAt.comp (q, t) (hasFDerivAt_fst.fst.fst.prodMk
          ((hu.self_of_nhds t).differentiableAt (by simp)).hasFDerivAt)
      have h5 := h1.self_of_nhds t ht.1
      have h6 := sub_eq_zero.1 (h0 _ (hT' t ht.1))
      rw [h4.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h5.1, h5.2,
        h2 t ht.1]
      have h7 : ((0 : P), T • Y (q.1.1, x q (t * T))) = T • (0, Y (q.1.1, x q (t * T))) := by simp
      refine (congrArg (fun a => fderiv ℝ η _ a _) h7).trans ?_
      rw [map_smul, map_smul, smul_apply, h6]
      rfl
  simp only [h2 1 zero_le_one, h2 0 le_rfl, (h1.self_of_nhds 1 zero_le_one).1,
    (h1.self_of_nhds 0 le_rfl).1, one_mul, zero_mul] at h3
  rw [h3]
  refine congrArg (fun L : (P × E) × N →L[ℝ] ℝ => L ζ) (EventuallyEq.fderiv_eq ?_)
  filter_upwards [h1] with q hq
  have h4 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun t => η (q.1.1, x q t) (Y (q.1.1, x q t))) T
  rw [zero_mul, one_mul] at h4
  rw [← h4, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [(hq t ht.1).1, (hq t ht.1).2, map_smul]

end Orbit

/-- The derivative of the imaginary part of the quadratic function along a curve. -/
theorem IsFold.hasDerivAt_form {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ} {κ : P × E → E}
    {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K : Set (P × E)} (h : IsFold g B o ρ κ N K) {p : P}
    {c : ℝ → E} {c' : E} {r : ℝ} (hc : HasDerivAt c c' r) :
    HasDerivAt (fun r => (B p (c r - o p) (c r - o p)).im) (2 * (B p (c r - o p) c').im) r :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
    (FurtherProofs.SeidelSmith.hasDerivAt_form (h.symm p) hc)).congr_deriv (by simp)

namespace IsFoldGradient

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {η : P × E → E →L[ℝ] ℝ} {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E}
  {ρ : P → ℝ} {κ : P × E → E} {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E}
  (hY : IsFoldGradient g B o η Y U) (h : IsFold g B o ρ κ N K)
include hY h

/-- Along the orbits that converge to critical points the functions that define the submanifold are
constant, and the quadratic function is real. -/
theorem level_orbit {p : P} {c y : ℝ → E} {k : E}
    (hc : ∀ t, 0 ≤ t → c t = y t ∧ HasDerivAt c (Y (p, y t)) t) (hU : ∀ t, 0 ≤ t → (p, y t) ∈ U)
    (hy : Tendsto y atTop (𝓝 k)) (hk : B p (k - o p) = 0) {t : ℝ} (ht : 0 ≤ t) :
    g (p, y t) = g (p, k) ∧ (B p (y t - o p) (y t - o p)).im = 0 := by
  refine ⟨eq_of_tendsto_orbit (F := fun y => g (p, y))
    (h.contDiff.continuous.comp (by fun_prop)) (fun t ht => ⟨(hc t ht).1, ?_⟩) hy ht, ?_⟩
  · refine (((h.differentiable p (c t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (hc t ht).2).congr_deriv ?_
    rw [(hc t ht).1]
    exact hY.slope_eq _ (hU t ht)
  · have h1 := eq_of_tendsto_orbit (F := fun y => (B p (y - o p) (y - o p)).im) (by fun_prop)
      (fun t ht => ⟨(hc t ht).1, (h.hasDerivAt_form (hc t ht).2).congr_deriv ?_⟩) hy ht
    · rw [h1, hk]
      simp
    · rw [(hc t ht).1, hY.im_form (hU t ht), mul_zero]

/-- **The primitive on the stable manifolds of a fold.**  The orbits are determined by their
starting points to first order, and where the limits move in the critical sets the one-form is
that of the limits up to the differential of an integral along the orbits. -/
theorem exists_orbitPrimitive [FiniteDimensional ℝ P] [FiniteDimensional ℂ E]
    {z₀ : P × E} (hz : z₀ ∈ K) (hzU : z₀ ∈ U) {a : ℝ} (ha : 0 < a)
    {w : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ →ᵇ E} (hw₀ : w (z₀, 0) = 0)
    {x : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ → E}
    (hx : ∀ q t, x q t = κ q.1 + Real.exp (-a * t) • w q t)
    (hw : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q ∧ ∀ t, 0 < t →
      HasDerivAt (x q) (Y (q.1.1, x q t)) t)
    {S : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS : ∀ q, S q = -∫ t in Ioi (0 : ℝ), η (q.1.1, x q t) (Y (q.1.1, x q t))) :
    ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ S q ∧ ∀ v n,
      (fderiv ℝ (fun q => x q 0) q ((0, v), n) = 0 → fderiv ℝ κ q.1 (0, v) = 0) ∧
      (slope g (q.1.1, κ q.1) (fderiv ℝ κ q.1 (0, v)) = 0 →
        η (q.1.1, x q 0) (fderiv ℝ (fun q => x q 0) q ((0, v), n)) =
          η (q.1.1, κ q.1) (fderiv ℝ κ q.1 (0, v)) + fderiv ℝ S q ((0, v), n)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hUz : U ∈ 𝓝 (z₀.1, κ z₀) := by
    rw [h.retract_eq z₀ hz]
    exact hY.isOpen.mem_nhds hzU
  have hYU : ∀ y ∈ U, ContDiffAt ℝ ∞ Y y := fun y hy =>
    hY.contDiffOn.contDiffAt (hY.isOpen.mem_nhds hy)
  have hκ : ∀ z, ContDiffAt ℝ ∞ κ z := fun _ => h.contDiff_retract.contDiffAt
  let Λ : P × E → ℝ := fun y => η y (Y y)
  have hΛ : ∀ᶠ y in 𝓝 (z₀.1, κ z₀), ContDiffAt ℝ ∞ Λ y := mem_of_superset hUz fun y hy =>
    hY.contDiff.contDiffAt.clm_apply (hYU y hy)
  obtain ⟨Θ, hΘ, hΘx⟩ := exists_orbitFlow hx ha (mem_of_superset hUz hYU)
    (Eventually.of_forall hκ) hw₀ hw
  have hI := contDiffAt_orbitIntegral hx ha hΛ (Eventually.of_forall hκ)
    ((hY.eventually_retract_eq_zero h hz hzU).mono fun z hz => by simp [Λ, hz]) hw₀
    (hw.mono fun q hq => hq.1)
  have hxU := eventually_orbit_mem hx ha (hκ z₀).continuousAt hw₀
    hw.self_of_nhds.1.continuousAt hUz
  obtain rfl : S = fun q => -∫ t in Ioi (0 : ℝ), Λ (q.1.1, x q t) := funext hS
  filter_upwards [hI, hw.eventually_nhds, hΘx.eventually_nhds, hxU.eventually_nhds]
    with q hqI hqw hqΘ hqU
  refine ⟨hqI.1.neg, fun v n => ?_⟩
  set ζ : (P × E) × EuclideanSpace ℝ (Fin 3) := ((0, v), n) with hζ
  have hlim := tendsto_fderiv_orbit hx ha ((hκ q.1).differentiableAt (by simp))
    (hqw.self_of_nhds.1.differentiableAt (by simp)) ζ
  have hxd : ∀ t, HasFDerivAt (fun q => x q t) (fderiv ℝ (fun q => x q t) q) q := fun t =>
    ((contDiffAt_orbit hx (hκ q.1) hqw.self_of_nhds.1 t).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun hX => ?_, fun hv => ?_⟩
  · have h1 : ∀ t, 0 ≤ t → fderiv ℝ (fun q => x q t) q ζ = 0 := fun t ht => by
      have h2 := HasFDerivAt.comp (g := Θ) (f := fun q => (t, (q.1.1, x q 0))) q
        (hΘ.differentiable (by simp) _).hasFDerivAt
        ((hasFDerivAt_const t q).prodMk (hasFDerivAt_fst.fst.prodMk (hxd 0)))
      rw [(h2.congr_of_eventuallyEq (hqΘ.mono fun q hq => (hq t ht).1.symm)).fderiv]
      have h3 : ((0 : ℝ), (ζ.1.1, fderiv ℝ (fun q => x q 0) q ζ)) = 0 := by rw [hX]; rfl
      exact (congrArg (fderiv ℝ Θ (t, q.1.1, x q 0)) h3).trans (map_zero _)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun t ht => (h1 t ht).symm))
  · have hlev : ∀ t, 0 ≤ t → ∀ᶠ q in 𝓝 q, g (q.1.1, x q t) = g (q.1.1, κ q.1) ∧
        (B q.1.1 (x q t - o q.1.1) (x q t - o q.1.1)).im = 0 := fun t ht => by
      filter_upwards [hqΘ, hqU] with q hq hqU
      exact hY.level_orbit h hq hqU (tendsto_orbit hx ha q) (h.form_retract q.1) ht
    have h0 : ∀ t, 0 ≤ t → kahlerForm η (q.1.1, x q t) (Y (q.1.1, x q t))
        (fderiv ℝ (fun q => x q t) q ζ) = 0 := fun t ht => by
      set X := fderiv ℝ (fun q => x q t) q ζ
      have hr : HasDerivAt (fun r : ℝ => q + r • ζ) ζ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add q
      have h0 : q + (0 : ℝ) • ζ = q := by simp
      have hl := (hxd t).comp_hasDerivAt_of_eq 0 hr h0.symm
      have hp : ∀ r : ℝ, (q + r • ζ).1.1 = q.1.1 := fun r => by simp [hζ]
      have hq : Tendsto (fun r : ℝ => q + r • ζ) (𝓝 0) (𝓝 q) := by
        simpa using hr.continuousAt.tendsto
      have he := hq.eventually (hlev t ht)
      simp only [hp] at he
      have h1 : slope g (q.1.1, x q t) X = 0 := by
        have h2 := ((h.differentiable q.1.1 (x q t)).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt_of_eq 0 hl (by simp)
        have h3 := ((h.differentiable q.1.1 (κ q.1)).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt_of_eq 0 (((hκ q.1).differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr.fst (by simp)) (by simp)
        exact (h2.unique (h3.congr_of_eventuallyEq (he.mono fun r hr => hr.1))).trans hv
      have h2 := h.hasDerivAt_form (p := q.1.1) hl
      have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (he.mono fun r hr => hr.2))
      rw [hY.form_eq _ (hqU.self_of_nhds t ht) _ h1]
      simpa using h3
    have h1 := fun T hT => oneForm_orbit (Y := Y) (T := T) hY.contDiff hΘ
      (hqw.mono fun q hq => contDiffAt_orbit hx (hκ q.1) hq.1 0) hqΘ h0 hT
    have h2 : Continuous fun b : E × E => η (q.1.1, b.1) b.2 :=
      (hY.contDiff.continuous.comp (by fun_prop)).clm_apply continuous_snd
    have h3 := tendsto_nhds_unique (((h2.tendsto (κ q.1, _)).comp
      ((tendsto_orbit hx ha q).prodMk_nhds hlim)).sub_const _) ((hqI.2 ζ).congr'
      ((eventually_ge_atTop 0).mono fun T hT => (h1 T hT).symm))
    rw [fderiv_fun_neg, neg_apply, ← h3]
    ring

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
