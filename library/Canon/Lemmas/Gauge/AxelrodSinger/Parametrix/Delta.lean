/-
The delta identity of a parametrix kernel of a first order system on three-space.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.LeadingTerm
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.SingularIntegrals
import Canon.Lemmas.Manifold.Divergence.Euclidean

/-!
# The delta identity

Let `K` solve `∑ aᵢ ∂ᵢ K + b K = R` off the origin, in the difference variable, with
`‖z‖ ^ 2 (K z - E₀ z) → 0` for the leading term `E₀`.  Then the transposed system applied to a test
row `ψ`, paired with `K (x - y)`, gives `ψ y` plus the pairing of `ψ` with `R (x - y)`: the kernel
is an inverse of the system at `y` up to `R`.  The proof cuts off a ball of the inner product at
`y`; the flux through its smoothed boundary tends to `ψ y` by rescaling and dominated convergence.

## Main results

* `Gauge.AxelrodSinger.Parametrix.integrable_transpose_comp`,
  `Gauge.AxelrodSinger.Parametrix.integrable_test_comp`: the integrals exist.
* `Gauge.AxelrodSinger.Parametrix.integral_transpose_comp_eq`: the delta identity.
-/

open Set Filter MeasureTheory Metric Gauge.Symbol
open scoped ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {U : Set (EuclideanSpace ℝ (Fin 3))}
  {g G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
  {b : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
  {K R : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
  {ψ : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] ℝ}

/-- The transpose of the system `∑ aᵢ ∂ᵢ + b` applied to a row. -/
def transposeSystem (a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F) (b : EuclideanSpace ℝ
    (Fin 3) → F →L[ℝ] F) (ψ : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : F →L[ℝ] ℝ :=
  (ψ x).comp (b x) -
    ∑ i, fderiv ℝ (fun w => (ψ w).comp (a i w)) x (EuclideanSpace.single i 1)

/-- A row composed with an operator has no support off the support of the row. -/
theorem eventually_comp_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ tsupport ψ)
    (c : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F) :
    (fun w => (ψ w).comp (c w)) =ᶠ[𝓝 x] 0 :=
  eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx) fun w hw => by
    simp [image_eq_zero_of_notMem_tsupport hw]

/-- The transposed system is continuous with compact support in the open set. -/
theorem transposeSystem_props (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContinuousOn b U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    Continuous (transposeSystem a b ψ) ∧ HasCompactSupport (transposeSystem a b ψ) ∧
      tsupport (transposeSystem a b ψ) ⊆ U := by
  have hz : ∀ x ∉ tsupport ψ, transposeSystem a b ψ x = 0 := fun x hx => by
    simp [transposeSystem, image_eq_zero_of_notMem_tsupport hx,
      (eventually_comp_eq_zero hx (a _)).fderiv_eq]
  have hsub : tsupport (transposeSystem a b ψ) ⊆ tsupport ψ :=
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) (isClosed_tsupport ψ)
  refine ⟨?_, hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hψU⟩
  refine ContinuousOn.continuous_of_tsupport_subset ?_ hU (hsub.trans hψU)
  refine (hψ.continuous.continuousOn.clm_comp hb).sub (continuousOn_finsetSum _ fun i _ => ?_)
  exact ((hψ.contDiffOn.clm_comp (ha i)).continuousOn_fderiv_of_isOpen hU
    (WithTop.coe_le_coe.2 le_top)).clm_apply continuousOn_const

/-- The kernel is of size `‖z‖ ^ (-2)` near the origin. -/
theorem exists_bound_kernel (hg : IsFrozenMetric U g G) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U)
    (hlead : Tendsto (fun z => ‖z‖ ^ 2 • (K z - leadingTerm g a y z)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 → ‖z‖ < δ → ‖K z‖ ≤ C * ‖z‖ ^
        (-2 : ℤ) := by
  obtain ⟨C, hC, hC'⟩ := (isSymbol_leadingTerm hg ha).exists_norm_le hg
    (isCompact_singleton (x := y)) (singleton_subset_iff.2 hy)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlead 1 one_pos
  refine ⟨δ, C + 1, hδ, by positivity, fun z hz hzd => ?_⟩
  have h1 := hδ' (x := z) hz (by simpa using hzd)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [dist_zero_right, norm_smul, norm_pow, norm_norm] at h1
  have h2 : ‖z‖ ^ (-2 : ℤ) = (‖z‖ ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  calc ‖K z‖ ≤ ‖K z - leadingTerm g a y z‖ + ‖leadingTerm g a y z‖ := norm_le_norm_sub_add _ _
    _ ≤ (‖z‖ ^ 2)⁻¹ + C * ‖z‖ ^ (-2 : ℤ) := by
        refine add_le_add ?_ (hC' y (mem_singleton y) z hz)
        rw [inv_eq_one_div, le_div_iff₀ (pow_pos hn 2), mul_comm]
        exact h1.le
    _ = (C + 1) * ‖z‖ ^ (-2 : ℤ) := by rw [h2]; ring

/-- The transposed system of a test row times the kernel is integrable. -/
theorem integrable_transpose_comp (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContinuousOn b U) {y : EuclideanSpace ℝ (Fin 3)}
        (hy : y ∈ U)
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0 ∧ y + z ∈ U})
    (hlead : Tendsto (fun z => ‖z‖ ^ 2 • (K z - leadingTerm g a y z)) (𝓝[≠] 0) (𝓝 0))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    Integrable fun x => (transposeSystem a b ψ x).comp (K (x - y)) := by
  obtain ⟨δ, C, hδ, -, hb'⟩ := exists_bound_kernel hg ha hy hlead
  obtain ⟨h1, h2, h3⟩ := transposeSystem_props hg.isOpen ha hb hψ hψc hψU
  exact integrable_comp_of_singular h1 h2 h3 hK.continuousOn hg.isOpen hδ hb'

/-- A test row times a continuous remainder is continuous with compact support. -/
theorem continuous_test_comp (hU : IsOpen U) {y : EuclideanSpace ℝ (Fin 3)}
    (hR : ContinuousOn R {z | y + z ∈ U}) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    Continuous (fun x => (ψ x).comp (R (x - y))) ∧
      HasCompactSupport fun x => (ψ x).comp (R (x - y)) := by
  have hz : ∀ x ∉ tsupport ψ, (ψ x).comp (R (x - y)) = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hsub : tsupport (fun x => (ψ x).comp (R (x - y))) ⊆ tsupport ψ :=
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) (isClosed_tsupport ψ)
  refine ⟨?_, hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  refine ContinuousOn.continuous_of_tsupport_subset ?_ hU (hsub.trans hψU)
  exact hψ.continuous.continuousOn.clm_comp
    (hR.comp (continuous_id.sub continuous_const).continuousOn fun x hx => by simpa using hx)

/-- A test row times a continuous remainder is integrable. -/
theorem integrable_test_comp (hU : IsOpen U) {y : EuclideanSpace ℝ (Fin 3)}
    (hR : ContinuousOn R {z | y + z ∈ U}) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) : Integrable fun x => (ψ x).comp (R (x - y)) :=
  (continuous_test_comp hU hR hψ hψc hψU).1.integrable_of_hasCompactSupport
    (continuous_test_comp hU hR hψ hψc hψU).2

/-- The cut-off that vanishes on the unit ball of `g y` and is one outside the ball of radius
`√2`. -/
def outerCutoff (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ) (y z : EuclideanSpace ℝ (Fin 3))
    : ℝ := 1 - profile (pairing g y z z)

/-- The cut-off is smooth. -/
theorem contDiff_outerCutoff (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (outerCutoff g y) := by
  refine contDiff_const.sub (contDiff_profile.comp ?_)
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- The derivative of the cut-off. -/
theorem fderiv_outerCutoff (hg : IsFrozenMetric U g G) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U)
    (z v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (outerCutoff g y) z v =
      -2 * deriv profile (pairing g y z z) * pairing g y z v := by
  obtain ⟨L, hL, hq⟩ := hg.hasFDerivAt_pairing_self hy z
  have h : HasFDerivAt (outerCutoff g y) (-(deriv profile (pairing g y z z) • L)) z :=
    (((contDiff_profile.differentiable (by simp)).differentiableAt
      (x := pairing g y z z)).hasDerivAt.comp_hasFDerivAt (f := fun w => pairing g y w w) z
        hq).const_sub 1
  rw [h.fderiv]
  simp [hL]
  ring

/-- Outside a ball, and inside a smaller one, the cut-off is locally constant. -/
theorem exists_fderiv_outerCutoff_eq_zero (hg : IsFrozenMetric U g G) {y : EuclideanSpace ℝ
    (Fin 3)} (hy : y ∈ U) :
    ∃ ρ R₀ : ℝ, 0 < ρ ∧ 0 < R₀ ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ < ρ → ∀ v, fderiv ℝ (outerCutoff g y) z v = 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ < ρ → outerCutoff g y z = 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖z‖ → (∀ v, fderiv ℝ (outerCutoff g y) z v = 0) ∧
        outerCutoff g y z = 1) := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 3) => pairing g y z z :=
      by unfold pairing; fun_prop
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := (0 : EuclideanSpace ℝ
      (Fin 3)))) 1 one_pos
  have hlt : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ < ρ → pairing g y z z < 1 := fun z hz => by
    have := hρ' (x := z) (by simpa using hz)
    simp only [pairing, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
      dist_zero_right, Real.norm_eq_abs] at this
    exact lt_of_abs_lt this
  have h1 : IsSymbol U g (-1) (fun (y : EuclideanSpace ℝ (Fin 3)) z => radius g y z ^ (-1 : ℤ) •
      (1 : ℝ)) :=
    .term (N := -1) (.const (c := fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) contDiffOn_const)
        (by decide) (by simp)
  obtain ⟨C, hC, hC'⟩ := h1.exists_norm_le hg (isCompact_singleton (x := y))
    (singleton_subset_iff.2 hy)
  have hgt : ∀ z : EuclideanSpace ℝ (Fin 3), 2 * C + 1 ≤ ‖z‖ → 2 < pairing g y z z := fun z hz => by
    have hn : 0 < ‖z‖ := by linarith
    have hr := hg.radius_pos hy (norm_pos_iff.1 hn)
    have h := hC' y (mem_singleton y) z (norm_pos_iff.1 hn)
    simp only [smul_eq_mul, mul_one, zpow_neg, zpow_one, norm_inv, Real.norm_eq_abs,
      abs_of_pos hr] at h
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hr hn, one_mul] at h
    rw [← hg.radius_sq hy z]
    rcases hC.eq_or_lt with rfl | hC0
    · linarith [zero_mul (radius g y z)]
    · have : 2 < radius g y z := by
        by_contra hle
        nlinarith [not_lt.1 hle]
      nlinarith
  refine ⟨ρ, 2 * C + 1, hρ, by positivity, fun z hz v => ?_, fun z hz => ?_,
    fun z hz => ⟨fun v => ?_, ?_⟩⟩
  · rw [fderiv_outerCutoff hg hy, deriv_profile_of_lt (hlt z hz)]; simp
  · simp [outerCutoff, profile_of_le (hlt z hz).le]
  · rw [fderiv_outerCutoff hg hy, deriv_profile_of_gt (hgt z hz)]; simp
  · simp [outerCutoff, profile_of_ge (hgt z hz).le]

/-- The cut-off at `y` of size `ε`. -/
def cutoffAt (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  outerCutoff g y (ε⁻¹ • (x - y))

/-- The flux of a test row and the kernel through the gradient of the cut-off of size `ε`. -/
def fluxTerm (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ) (a : Fin 3 → EuclideanSpace ℝ
    (Fin 3) → F →L[ℝ] F) (K : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F)
    (ψ : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin 3)
        (x : EuclideanSpace ℝ (Fin 3)) : F →L[ℝ] ℝ :=
  (ε⁻¹ * fderiv ℝ (outerCutoff g y) (ε⁻¹ • (x - y)) (EuclideanSpace.single i 1)) •
    ((ψ x).comp (a i x)).comp (K (x - y))

/-- The flux at scale one of the leading term. -/
def limitFlux (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ) (a : Fin 3 → EuclideanSpace ℝ
    (Fin 3) → F →L[ℝ] F) (ψ : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) : F →L[ℝ] ℝ :=
  fderiv ℝ (outerCutoff g y) w (EuclideanSpace.single i 1) •
    ((ψ y).comp (a i y)).comp (leadingTerm g a y w)

/-- The cut-off of size `ε` is smooth and lies between zero and one. -/
theorem cutoffAt_props (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ) (y : EuclideanSpace ℝ
    (Fin 3)) (ε : ℝ) :
    ContDiff ℝ ∞ (cutoffAt g y ε) ∧ ∀ x, ‖cutoffAt g y ε x‖ ≤ 1 :=
  ⟨(contDiff_outerCutoff g y).comp ((contDiff_id.sub contDiff_const).const_smul _),
    fun _ => abs_one_sub_profile_le _⟩

/-- The cut-off tends to one, so it disappears from integrals. -/
theorem tendsto_integral_cutoffAt_smul (hg : IsFrozenMetric U g G) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ U)
    {f : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] ℝ} (hf : Integrable f) :
    Tendsto (fun ε => ∫ x, cutoffAt g y ε x • f x) (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  obtain ⟨ρ, R₀, -, hR₀, -, -, hcutR⟩ := exists_fderiv_outerCutoff_eq_zero hg hy
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun ε => (cutoffAt_props g y ε).1.continuous.aestronglyMeasurable.smul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((cutoffAt_props g y ε).2 x)) hf.norm ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton y)] with x hx
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cutoffAt g y ε x = 1 := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hxy hR₀)] with ε hε
    refine (hcutR _ ?_).2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.1.le, ← div_eq_inv_mul,
      le_div_iff₀ hε.1, mul_comm]
    exact ((lt_div_iff₀ hR₀).1 hε.2).le
  exact tendsto_const_nhds.congr' (hev.mono fun ε hε => by simp [hε])

/-- A test row composed with the symbol is continuous with compact support in the open set. -/
theorem test_comp_props (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (i : Fin 3) :
    Continuous (fun x => (ψ x).comp (a i x)) ∧ HasCompactSupport (fun x => (ψ x).comp (a i x)) ∧
      tsupport (fun x => (ψ x).comp (a i x)) ⊆ U := by
  have hsub : tsupport (fun x => (ψ x).comp (a i x)) ⊆ tsupport ψ :=
    closure_minimal (fun x hx => by_contra fun h => hx (by
      simp [image_eq_zero_of_notMem_tsupport h])) (isClosed_tsupport ψ)
  exact ⟨(hψ.continuous.continuousOn.clm_comp (ha i).continuousOn).continuous_of_tsupport_subset
    hU (hsub.trans hψU), hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hψU⟩

/-- The flux is integrable. -/
theorem integrable_fluxTerm (hg : IsFrozenMetric U g G) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0 ∧ y + z ∈ U})
    (hlead : Tendsto (fun z => ‖z‖ ^ 2 • (K z - leadingTerm g a y z)) (𝓝[≠] 0) (𝓝 0))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (ε : ℝ)
    (i : Fin 3) : Integrable (fluxTerm g a K ψ y ε i) := by
  obtain ⟨δ, C, hδ, -, hKb⟩ := exists_bound_kernel hg ha hy hlead
  obtain ⟨h1, h2, h3⟩ := test_comp_props hg.isOpen ha hψ hψc hψU i
  have hd : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      ε⁻¹ * fderiv ℝ (outerCutoff g y) (ε⁻¹ • (x - y)) (EuclideanSpace.single i 1) :=
    continuous_const.mul ((((contDiff_outerCutoff g y).continuous_fderiv (by simp)).comp
      (by fun_prop)).clm_apply continuous_const)
  set f : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] ℝ := fun x =>
    (ε⁻¹ * fderiv ℝ (outerCutoff g y) (ε⁻¹ • (x - y)) (EuclideanSpace.single i 1)) •
      (ψ x).comp (a i x) with hf
  have hfc : Continuous f := hd.smul h1
  have hfs : HasCompactSupport f :=
    h2.mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      exact fun h => hx (by rw [hf]; exact (congrArg _ h).trans (smul_zero _))
  have hfU : tsupport f ⊆ U :=
    (closure_mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      exact fun h => hx (by rw [hf]; exact (congrArg _ h).trans (smul_zero _))).trans h3
  have hI : Integrable fun x => (f x).comp (K (x - y)) :=
    integrable_comp_of_singular hfc hfs hfU hK.continuousOn hg.isOpen hδ hKb
  have heq' : fluxTerm g a K ψ y ε i = fun x => (f x).comp (K (x - y)) := funext fun x =>
    (ContinuousLinearMap.smul_comp _ _ _).symm
  rw [heq']
  exact hI

/-- The divergence of the cut-off test row times the kernel. -/
theorem sum_fderiv_cutoffAt_smul (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U)
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0 ∧ y + z ∈ U})
    (heq : ∀ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 → y + z ∈ U →
      (∑ i, (a i (y + z)).comp (fderiv ℝ K z (EuclideanSpace.single i 1))) +
        (b (y + z)).comp (K z) = R z)
    (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) {ε : ℝ} :
    (∀ i, ContDiff ℝ 1 fun x => cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))) ∧
    ∀ x, ∑ i, fderiv ℝ (fun x => cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))) x
        (EuclideanSpace.single i 1) =
      (∑ i, fluxTerm g a K ψ y ε i x) -
        cutoffAt g y ε x • (transposeSystem a b ψ x).comp (K (x - y)) +
          cutoffAt g y ε x • (ψ x).comp (R (x - y)) := by
  obtain ⟨ρ, R₀, hρ, -, hcut0, hcut, -⟩ := exists_fderiv_outerCutoff_eq_zero hg hy
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 3) | z ≠ 0 ∧ y + z ∈ U} :=
    isOpen_ne.inter (hg.isOpen.preimage (continuous_const.add continuous_id))
  have hmem : ∀ x, x ≠ y → x ∈ U → x - y ∈ {z : EuclideanSpace ℝ (Fin 3) | z ≠ 0 ∧ y + z ∈ U} :=
      fun x h1 h2 =>
    ⟨sub_ne_zero.2 h1, by simpa using h2⟩
  have hnear : ∀ᶠ x in 𝓝 y, ‖ε⁻¹ • (x - y)‖ < ρ := by
    have : Continuous fun x : EuclideanSpace ℝ (Fin 3) => ‖ε⁻¹ • (x - y)‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  have hzero : ∀ i, ∀ x, x = y ∨ x ∉ tsupport ψ →
      (fun x => cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))) =ᶠ[𝓝 x]
        fun _ => (0 : F →L[ℝ] ℝ) := by
    rintro i x (rfl | hx)
    · exact hnear.mono fun w hw => by simp [cutoffAt, hcut _ hw]
    · exact (eventually_comp_eq_zero hx (a i)).mono fun w hw => by
        simp [show (ψ w).comp (a i w) = 0 from hw]
  refine ⟨fun i => contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = y ∨ x ∉ tsupport ψ
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero i x hx)
    · push Not at hx
      exact ((cutoffAt_props g y ε).1.contDiffAt.smul ((hψ.contDiffAt.clm_comp
        ((ha i).contDiffAt (hg.isOpen.mem_nhds (hψU hx.2)))).clm_comp
          ((hK.contDiffAt (hopen.mem_nhds (hmem x hx.1 (hψU hx.2)))).comp x
            (contDiffAt_id.sub contDiffAt_const)))).of_le (WithTop.coe_le_coe.2 le_top)
  by_cases hx : x = y ∨ x ∉ tsupport ψ
  · have h0 : ∀ i, fderiv ℝ
        (fun x => cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))) x = 0 := fun i => by
      rw [(hzero i x hx).fderiv_eq]; simp
    rw [Finset.sum_eq_zero fun i _ => by rw [h0 i]; rfl]
    rcases hx with rfl | hx
    · have hx0 : ‖ε⁻¹ • (x - x)‖ < ρ := by simpa using hρ
      have hc : cutoffAt g x ε x = 0 := hcut _ hx0
      have h00 : ∀ v, fderiv ℝ (outerCutoff g x) 0 v = 0 := hcut0 0 (by simpa using hρ)
      simp [fluxTerm, hc, h00]
    · simp [fluxTerm, transposeSystem, image_eq_zero_of_notMem_tsupport hx,
        (eventually_comp_eq_zero hx (a _)).fderiv_eq]
  push Not at hx
  obtain ⟨hxy, hxs⟩ := hx
  have hxU : x ∈ U := hψU hxs
  have hKd : HasFDerivAt (fun x => K (x - y)) (fderiv ℝ K (x - y)) x := by
    have h1 := ((hK.contDiffAt (hopen.mem_nhds (hmem x hxy hxU))).differentiableAt
      (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  have hηd : HasFDerivAt (cutoffAt g y ε) ((fderiv ℝ (outerCutoff g y) (ε⁻¹ • (x - y))).comp
      (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) x :=
    ((contDiff_outerCutoff g y).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const y).const_smul ε⁻¹)
  have hTd : ∀ i, DifferentiableAt ℝ (fun x => (ψ x).comp (a i x)) x := fun i =>
    (hψ.contDiffAt.clm_comp ((ha i).contDiffAt (hg.isOpen.mem_nhds hxU))).differentiableAt
      (by simp)
  have hd : ∀ i, fderiv ℝ (fun x => cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))) x
      (EuclideanSpace.single i 1) = fluxTerm g a K ψ y ε i x + cutoffAt g y ε x •
        ((fderiv ℝ (fun x => (ψ x).comp (a i x)) x (EuclideanSpace.single i 1)).comp (K (x - y)) +
          ((ψ x).comp (a i x)).comp (fderiv ℝ K (x - y) (EuclideanSpace.single i 1))) := fun i => by
    have hd' : HasFDerivAt
        (fun x => cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))) _ x :=
      hηd.smul ((hTd i).hasFDerivAt.clm_comp hKd)
    rw [hd'.fderiv]
    simp only [fluxTerm, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    module
  have hR' : (ψ x).comp (R (x - y)) =
      (∑ i, ((ψ x).comp (a i x)).comp (fderiv ℝ K (x - y) (EuclideanSpace.single i 1))) +
        ((ψ x).comp (b x)).comp (K (x - y)) := by
    have := heq (x - y) (sub_ne_zero.2 hxy) (by simpa using hxU)
    rw [add_sub_cancel] at this
    rw [← this, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.comp_assoc]
    rfl
  simp only [hd, Finset.sum_add_distrib, ← Finset.smul_sum, hR', transposeSystem,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.finsetSum_comp]
  module

/-- The identity with the cut-off of size `ε`. -/
theorem integral_cutoffAt_smul_eq (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContinuousOn b U) {y : EuclideanSpace ℝ (Fin 3)}
        (hy : y ∈ U)
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0 ∧ y + z ∈ U}) (hR : ContinuousOn R {z | y + z ∈ U})
    (heq : ∀ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 → y + z ∈ U →
      (∑ i, (a i (y + z)).comp (fderiv ℝ K z (EuclideanSpace.single i 1))) +
        (b (y + z)).comp (K z) = R z)
    (hlead : Tendsto (fun z => ‖z‖ ^ 2 • (K z - leadingTerm g a y z)) (𝓝[≠] 0) (𝓝 0))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (ε : ℝ) :
    ∫ x, cutoffAt g y ε x • (transposeSystem a b ψ x).comp (K (x - y)) =
      (∑ i, ∫ x, fluxTerm g a K ψ y ε i x) +
        ∫ x, cutoffAt g y ε x • (ψ x).comp (R (x - y)) := by
  obtain ⟨hC, hpt⟩ := sum_fderiv_cutoffAt_smul hg ha hy hK heq hψ hψU
  set Φ : Fin 3 → EuclideanSpace ℝ (Fin 3) → (F →L[ℝ] ℝ) := fun i x =>
    cutoffAt g y ε x • ((ψ x).comp (a i x)).comp (K (x - y))
  have hΦs : ∀ i, HasCompactSupport (Φ i) := fun i =>
    hψc.mono' fun x hx => by_contra fun h => hx (by
      simp [Φ, image_eq_zero_of_notMem_tsupport h])
  have hM := fun i => integrable_fluxTerm hg ha hy hK hlead hψ hψc hψU ε i
  have hbd := (cutoffAt_props g y ε)
  have hA : Integrable fun x => cutoffAt g y ε x • (transposeSystem a b ψ x).comp (K (x - y)) :=
    (integrable_transpose_comp hg ha hb hy hK hlead hψ hψc hψU).bdd_smul 1
    hbd.1.continuous.aestronglyMeasurable (Eventually.of_forall hbd.2)
  have hB : Integrable fun x => cutoffAt g y ε x • (ψ x).comp (R (x - y)) :=
    (integrable_test_comp hg.isOpen hR hψ hψc hψU).bdd_smul 1
    hbd.1.continuous.aestronglyMeasurable (Eventually.of_forall hbd.2)
  have h0 : ∫ x, ∑ i, fderiv ℝ (Φ i) x (EuclideanSpace.single i 1) = 0 := by
    rw [integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport
      (((hC i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ((hΦs i).fderiv_apply ℝ _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := Manifold.integral_fderiv_apply_add_trace_smul_eq_zero (volume : Measure
        (EuclideanSpace ℝ (Fin 3)))
      isOpen_univ (hC i) (hΦs i) (subset_univ _)
      (Y := fun _ => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) contDiffOn_const
    simpa using this
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add ((integrable_finsetSum _ fun i _ => hM i).sub' hA) hB,
    integral_sub (integrable_finsetSum _ fun i _ => hM i) hA,
    integral_finsetSum _ fun i _ => hM i] at h0
  exact ((sub_eq_zero.1 (by rw [← h0]; abel)).symm)

/-- The leading flux is integrable. -/
theorem integrable_limitFlux (hg : IsFrozenMetric U g G) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) (i : Fin 3) : Integrable (limitFlux g a ψ y i) := by
  obtain ⟨ρ, R₀, hρ, -, hcut0, -, hcutR⟩ := exists_fderiv_outerCutoff_eq_zero hg hy
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)
        fun w hw => ?_)
  · refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      refine (continuousAt_const (y := (0 : F →L[ℝ] ℝ))).congr ?_
      have : ∀ᶠ v : EuclideanSpace ℝ (Fin 3) in 𝓝 0, ‖v‖ < ρ :=
        (continuous_norm.continuousAt).eventually_lt continuousAt_const (by simpa using hρ)
      exact this.mono fun v hv => by simp [limitFlux, hcut0 v hv]
    · exact (((contDiff_outerCutoff g y).continuous_fderiv (by simp)).clm_apply
        continuous_const).continuousAt.smul (continuousAt_const.clm_comp
          ((isSymbol_leadingTerm hg ha).differentiableAt_snd hg hy hw).continuousAt)
  · have hw' : R₀ ≤ ‖w‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hw
      exact hw.le
    simp [limitFlux, (hcutR w hw').1]

/-- The leading flux adds up to the value of the test diagram. -/
theorem sum_integral_limitFlux (hg : IsFrozenMetric U g G) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hcl : ∀ y ∈ U, ∀ i j v, a i y (a j y v) + a j y (a i y v) = (-2 * G y i j) • v)
        {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ U) : ∑ i, ∫ w, limitFlux g a ψ y i w = ψ y := by
  rw [← integral_finsetSum _ fun i _ => integrable_limitFlux hg ha hy i]
  have hval : ∀ w, ∑ i, limitFlux g a ψ y i w =
      (-2 * deriv profile (pairing g y w w) / radius g y w) • leadingCoeff g y • ψ y := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [limitFlux, fderiv_outerCutoff hg hy, deriv_profile_of_lt, pairing]
    have h := congrArg (fun L : F →L[ℝ] F => (-2 * deriv profile (pairing g y w w)) •
      (ψ y).comp L) (sum_pairing_smul_comp_leadingTerm hg hcl hy hw)
    simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, Finset.smul_sum, smul_smul] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.trans ?_)
    · simp [limitFlux, fderiv_outerCutoff hg hy, ContinuousLinearMap.comp_assoc]
    · rw [smul_smul]; congr 1; ring
  rw [integral_congr_ae (Eventually.of_forall hval), integral_smul_const,
    integral_profile_deriv_div_radius hg hy, leadingCoeff, smul_smul]
  have hd := Real.sqrt_pos.2 (det_pos_of_isFrozenMetric hg hy)
  rw [div_mul_div_comm, mul_comm (√_), div_self (by positivity), one_smul]

/-- The flux tends to the flux of the leading term at scale one. -/
theorem tendsto_integral_fluxTerm (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U)
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0 ∧ y + z ∈ U})
    (hlead : Tendsto (fun z => ‖z‖ ^ 2 • (K z - leadingTerm g a y z)) (𝓝[≠] 0) (𝓝 0))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (i : Fin 3) :
    Tendsto (fun ε => ∫ x, fluxTerm g a K ψ y ε i x) (𝓝[>] 0)
      (𝓝 (∫ w, limitFlux g a ψ y i w)) := by
  obtain ⟨ρ, R₀, hρ, hR₀, hcut0, -, hcutR⟩ := exists_fderiv_outerCutoff_eq_zero hg hy
  obtain ⟨δ, C, hδ, hC, hKb⟩ := exists_bound_kernel hg ha hy hlead
  obtain ⟨hTc, hTs, -⟩ := test_comp_props hg.isOpen ha hψ hψc hψU i
  set T : EuclideanSpace ℝ (Fin 3) → (F →L[ℝ] ℝ) := fun x => (ψ x).comp (a i x)
  set D : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => fderiv ℝ (outerCutoff g y) w
      (EuclideanSpace.single i 1)
  set J : ℝ → EuclideanSpace ℝ (Fin 3) → (F →L[ℝ] ℝ) := fun ε w => D w • (T (y + ε • w)).comp
      (ε ^ 2 • K (ε • w))
  have hJ : ∀ ε, 0 < ε → J ε = fun w => ε ^ 3 • fluxTerm g a K ψ y ε i (y + ε • w) := fun ε hε => by
    funext w
    simp only [J, T, D, fluxTerm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne',
      one_smul, ContinuousLinearMap.comp_smul]
    congr 1
    field_simp
  have hscale : ∀ ε, 0 < ε → ∫ x, fluxTerm g a K ψ y ε i x = ∫ w, J ε w := fun ε hε => by
    rw [hJ ε hε, integral_smul, Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ
        (Fin 3)))
      (fun v => fluxTerm g a K ψ y ε i (y + v)) ε, finrank_euclideanSpace_fin, smul_smul,
      integral_add_left_eq_self (fun x => fluxTerm g a K ψ y ε i x) y,
      abs_of_pos (inv_pos.2 (pow_pos hε 3)), mul_inv_cancel₀ (pow_pos hε 3).ne', one_smul]
  have hsupp : ∀ w, D w ≠ 0 → ρ ≤ ‖w‖ ∧ ‖w‖ < R₀ := fun w h =>
    ⟨not_lt.1 fun h' => h (hcut0 w h' _), not_le.1 fun h' => h ((hcutR w h').1 _)⟩
  have hDc : Continuous D :=
    ((contDiff_outerCutoff g y).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : HasCompactSupport D :=
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀) fun w hw => by
      by_contra h
      exact hw (by simpa using (hsupp w h).2.le)
  obtain ⟨B, hB'⟩ := hTc.bounded_above_of_compact_support hTs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' y)
  refine (tendsto_congr' (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ))
    fun ε hε => hscale ε hε)).2 ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w => ‖D w‖ * (B * C * ρ ^ (-2 : ℤ))) ?_ ?_
    ((hDc.norm.integrable_of_hasCompactSupport hDs.norm).mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmp := (integrable_fluxTerm hg ha hy hK hlead hψ hψc hψU ε i).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving
        ((measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 3)))
            y).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin 3)))
              hε.ne'))
    rw [hJ ε hε]
    exact hmp.const_smul (ε ^ 3)
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR₀)] with ε hε
    refine Eventually.of_forall fun w => ?_
    rw [norm_smul]
    by_cases hD : D w = 0
    · simp [hD]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨h1, h2⟩ := hsupp w hD
    have hw : w ≠ 0 := norm_pos_iff.1 (hρ.trans_le h1)
    have hsm : ‖ε • w‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      exact (mul_lt_mul_of_pos_left h2 hε.1).trans ((lt_div_iff₀ hR₀).1 hε.2)
    calc ‖(T (y + ε • w)).comp (ε ^ 2 • K (ε • w))‖
        ≤ B * (ε ^ 2 * (C * ‖ε • w‖ ^ (-2 : ℤ))) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hB' _) ?_ (norm_nonneg _) hB0)
          rw [norm_smul, norm_pow, Real.norm_of_nonneg hε.1.le]
          exact mul_le_mul_of_nonneg_left (hKb _ (smul_ne_zero hε.1.ne' hw) hsm) (sq_nonneg ε)
      _ = B * C * ‖w‖ ^ (-2 : ℤ) := by
          rw [norm_smul, Real.norm_of_nonneg hε.1.le, mul_zpow,
            show ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ by rw [zpow_neg]; norm_cast]
          rw [show B * (ε ^ 2 * (C * ((ε ^ 2)⁻¹ * ‖w‖ ^ (-2 : ℤ)))) =
            B * C * ‖w‖ ^ (-2 : ℤ) * (ε ^ 2 * (ε ^ 2)⁻¹) by ring,
            mul_inv_cancel₀ (pow_ne_zero 2 hε.1.ne'), mul_one]
      _ ≤ B * C * ρ ^ (-2 : ℤ) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0 hC)
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos hρ 2) (zpow_le_zpow_left₀ (by norm_num) hρ.le h1)
  · refine Eventually.of_forall fun w => ?_
    by_cases hD : D w = 0
    · simp [J, limitFlux, hD, show fderiv ℝ (outerCutoff g y) w (EuclideanSpace.single i 1) = 0
        from hD]
    have hw : w ≠ 0 := norm_pos_iff.1 (hρ.trans_le (hsupp w hD).1)
    have h1 : Tendsto (fun ε : ℝ => ε • w) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε =>
        smul_ne_zero (ne_of_gt hε) hw⟩
      have : Tendsto (fun ε : ℝ => ε • w) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const w
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => ε ^ 2 • K (ε • w)) (𝓝[>] 0)
        (𝓝 (leadingTerm g a y w)) := by
      have h3 := ((hlead.comp h1).const_smul (‖w‖ ^ 2)⁻¹).add_const (leadingTerm g a y w)
      rw [smul_zero, zero_add] at h3
      refine h3.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
      simp only [Function.comp_apply]
      rw [(isSymbol_leadingTerm hg ha).map_smul hg hy hε hw, norm_smul, smul_smul, mul_pow,
        Real.norm_of_nonneg hε.le,
        show (‖w‖ ^ 2)⁻¹ * (ε ^ 2 * ‖w‖ ^ 2) = ε ^ 2 by field_simp, smul_sub, smul_smul,
        zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        mul_inv_cancel₀ (pow_pos hε 2).ne', one_smul, sub_add_cancel]
    have h4 : Tendsto (fun ε : ℝ => T (y + ε • w)) (𝓝[>] 0) (𝓝 (T y)) := by
      have : Tendsto (fun ε : ℝ => y + ε • w) (𝓝[>] 0) (𝓝 y) := by
        simpa using (h1.mono_right nhdsWithin_le_nhds).const_add y
      exact (hTc.tendsto y).comp this
    exact (((ContinuousLinearMap.compL ℝ F F ℝ).continuous₂.tendsto
      (T y, leadingTerm g a y w)).comp (h4.prodMk_nhds h2)).const_smul (D w)

/-- **The delta identity.** -/
theorem integral_transpose_comp_eq (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContinuousOn b U)
    (hcl : ∀ y ∈ U, ∀ i j v, a i y (a j y v) + a j y (a i y v) = (-2 * G y i j) • v)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0 ∧ y + z ∈ U})
    (hR : ContinuousOn R {z | y + z ∈ U})
    (heq : ∀ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 → y + z ∈ U →
      (∑ i, (a i (y + z)).comp (fderiv ℝ K z (EuclideanSpace.single i 1))) +
        (b (y + z)).comp (K z) = R z)
    (hlead : Tendsto (fun z => ‖z‖ ^ 2 • (K z - leadingTerm g a y z)) (𝓝[≠] 0) (𝓝 0))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x, (transposeSystem a b ψ x).comp (K (x - y)) =
      ψ y + ∫ x, (ψ x).comp (R (x - y)) := by
  have hA := integrable_transpose_comp hg ha hb hy hK hlead hψ hψc hψU
  refine tendsto_nhds_unique (tendsto_integral_cutoffAt_smul hg hy hA) ?_
  rw [← sum_integral_limitFlux (ψ := ψ) hg ha hcl hy]
  exact ((tendsto_finsetSum _ fun i _ =>
    tendsto_integral_fluxTerm hg ha hy hK hlead hψ hψc hψU i).add
      (tendsto_integral_cutoffAt_smul hg hy (integrable_test_comp hg.isOpen hR hψ hψc hψU))).congr'
    (Eventually.of_forall fun ε =>
      (integral_cutoffAt_smul_eq hg ha hb hy hK hR heq hlead hψ hψc hψU ε).symm)

end Gauge.AxelrodSinger.Parametrix
