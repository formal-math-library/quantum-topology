/-
The parametrix of the derivative plus the codifferential in a chart of a three-manifold.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.DeltaPolar
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Existence
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.HodgeSystem

/-!
# The parametrix of the Hodge system

In a chart at `c`, read in the positive orthonormal frame, `d + δ` has a kernel `K y z`, the point
of the chart being `y + z`, which it kills up to a smooth remainder.  Its first term is Clifford
multiplication by the gradient of `1 / (4 π |z|)` in the metric at `y`, with the density of the
frame; the next one is that term moved by the connection of the frame.  Forms with values in a
flat bundle read in a parallel section have the same kernel tensored with the identity.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.IsHodgeParametrix`: a parametrix with two leading terms.

## Main results

* `Gauge.AxelrodSinger.Parametrix.dirac_inv_radius_eq`: the first term in closed form.
* `Gauge.AxelrodSinger.Parametrix.exists_isHodgeParametrix`: existence.
* `Gauge.AxelrodSinger.Parametrix.IsHodgeParametrix.integral_transposeSystem_comp`: the delta
  identity.
-/

open Set Gauge.Symbol
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

/-- The gradient of a multiple of the inverse radius, contracted with the symbol. -/
theorem dirac_inv_radius_eq {n : ℕ} {W : Type*} [NormedRing W] [NormedAlgebra ℝ W]
    {U : Set (EuclideanSpace ℝ (Fin n))} {g G : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    (hg : IsFrozenMetric U g G) (a : Fin n → EuclideanSpace ℝ (Fin n) → W)
    (κ : EuclideanSpace ℝ (Fin n) → ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y))
        (fun y z => radius g y z ^ (-1 : ℤ) • κ y • (1 : W)) y z =
      -((κ y * radius g y z ^ (-3 : ℤ)) •
        ∑ i, pairing g y z (EuclideanSpace.single i 1) • a i y) := by
  obtain ⟨hd, hv⟩ := hg.fderiv_radius_zpow hy hz (-1)
  have hf : fderiv ℝ (fun w => radius g y w ^ (-1 : ℤ) • κ y • (1 : W)) z =
      (fderiv ℝ (fun w => radius g y w ^ (-1 : ℤ)) z).smulRight (κ y • (1 : W)) :=
    fderiv_smul_const hd _
  unfold dirac
  beta_reduce
  rw [hf]
  simp only [ContinuousLinearMap.smulRight_apply, hv,
    ContinuousLinearMap.mul_apply', mul_smul_comm, mul_one, smul_smul, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num
  ring_nf

/-- **A parametrix of a system in an algebra**, the first term being the contraction
of the gradient of a multiple of the inverse radius with the symbol. -/
theorem exists_parametrix_gradient {W : Type*} [NormedRing W] [NormedAlgebra ℝ W]
    [CompleteSpace W] {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → W} {b : EuclideanSpace ℝ (Fin 3) → W}
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContDiffOn ℝ ∞ b U) (hκ : ContDiffOn ℝ ∞ κ U)
    (hcl : ∀ y ∈ U, ∀ i j, a i y * a j y + a j y * a i y = (-2 * G y i j) • 1) :
    ∃ (K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W)
      (P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → W),
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => K p.1 p.2)
        (U ×ˢ {0}ᶜ) ∧
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => R p.1 p.2)
        {p | p.1 ∈ U ∧ p.1 + p.2 ∈ U} ∧
      ContDiffOn ℝ ∞ P {q | q.1 ∈ U ∧ q.2.2 ≠ 0} ∧
      (∀ y ∈ U, ∀ z, z ≠ 0 → y + z ∈ U →
        (∑ i, a i (y + z) * fderiv ℝ (K y) z (EuclideanSpace.single i 1)) + b (y + z) * K y z =
          R y z) ∧
      (∀ y ∈ U, ∀ t : ℝ, 0 < t → ∀ u, u ≠ 0 → t ^ 2 • K y (t • u) = P (y, t, u)) ∧
      (∀ y ∈ U, ∀ u, u ≠ 0 → P (y, 0, u) = -((κ y * radius g y u ^ (-3 : ℤ)) •
        ∑ i, pairing g y u (EuclideanSpace.single i 1) • a i y)) ∧
      ∀ y ∈ U, ∀ (Ω : EuclideanSpace ℝ (Fin 3) →L[ℝ] W)
        (Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)),
        (∀ i u, fderiv ℝ (a i) y u = Ω u * a i y - a i y * Ω u -
          ∑ m, Γ u (EuclideanSpace.single m 1) i • a m y) →
        b y = -∑ i, a i y * Ω (EuclideanSpace.single i 1) →
        (∀ v w, Γ v w = Γ w v) → ∀ u, u ≠ 0 →
          deriv (fun t => P (y, t, u)) 0 =
            Ω u * -((κ y * radius g y u ^ (-3 : ℤ)) •
                ∑ i, pairing g y u (EuclideanSpace.single i 1) • a i y) +
              (1 / 2 : ℝ) • fderiv ℝ (fun z => -((κ y * radius g y z ^ (-3 : ℤ)) •
                ∑ i, pairing g y z (EuclideanSpace.single i 1) • a i y)) u (Γ u u) := by
  have hA : ∀ i, ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.mul ℝ W (a i y)) U :=
    fun i => (ContinuousLinearMap.mul ℝ W).contDiff.comp_contDiffOn (ha i)
  have hr : IsSymbol U g (-1) fun y z => radius g y z ^ (-1 : ℤ) • κ y • (1 : W) :=
    IsSymbol.term (IsPolySymbol.const (hκ.smul contDiffOn_const)) (by decide) (by simp)
  have hclA : ∀ y ∈ U, ∀ i j (w : W), ContinuousLinearMap.mul ℝ W (a i y)
      (ContinuousLinearMap.mul ℝ W (a j y) w) +
        ContinuousLinearMap.mul ℝ W (a j y)
          (ContinuousLinearMap.mul ℝ W (a i y) w) = (-2 * G y i j) • w :=
    fun y hy i j w => by
      show a i y * (a j y * w) + a j y * (a i y * w) = _
      rw [← mul_assoc, ← mul_assoc, ← add_mul, hcl y hy i j, smul_mul_assoc, one_mul]
  exact exists_parametrix hg ha hb hcl
    ((hr.dirac hg hA).congr fun y hy z hz => dirac_inv_radius_eq hg a κ hy hz) fun y hy z hz => by
      rw [dirac_congr (F' := dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y))
        fun y z => radius g y z ^ (-1 : ℤ) • κ y • (1 : W))
        (fun w hw => (dirac_inv_radius_eq hg a κ hy hw).symm) hz]
      exact dirac_dirac_inv_radius hg hclA (hκ.smul contDiffOn_const) hy hz

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) (c : M)

/-- The functions `K`, `R`, `P` of `(y, z)` and `(y, r, u)` form a parametrix of the Hodge system
in the chart at `c`: the system applied to `K y` at `y + z` is the smooth `R y z` off `z = 0`, and
`r ^ 2 K y (r u)` is the smooth `P (y, r, u)`, whose value and derivative at depth zero are the
leading term and that term moved by the connection of the frame. -/
structure IsHodgeParametrix
    (K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3)
    (P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
        FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3) :
    Prop where
  /-- The kernel is smooth off the diagonal. -/
  smooth : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => K p.1 p.2)
    ((extChartAt (𝓡 3) c).target ×ˢ {0}ᶜ)
  /-- The remainder is smooth, across the diagonal too. -/
  smooth_remainder : ContDiffOn ℝ ∞
    (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => R p.1 p.2)
    {p | p.1 ∈ (extChartAt (𝓡 3) c).target ∧ p.1 + p.2 ∈ (extChartAt (𝓡 3) c).target}
  /-- The polar form is smooth, for a depth of either sign. -/
  smooth_polar : ContDiffOn ℝ ∞ P {q | q.1 ∈ (extChartAt (𝓡 3) c).target ∧ q.2.2 ≠ 0}
  /-- The system kills the kernel up to the remainder. -/
  equation : ∀ y ∈ (extChartAt (𝓡 3) c).target, ∀ z, z ≠ 0 →
    y + z ∈ (extChartAt (𝓡 3) c).target →
      (∑ i, (Manifold.operatorSymbol g o c i (y + z)).comp
          (fderiv ℝ (K y) z (EuclideanSpace.single i 1))) +
        (Manifold.operatorZero g o c (y + z)).comp (K y z) = R y z
  /-- The polar form of the kernel. -/
  polar : ∀ y ∈ (extChartAt (𝓡 3) c).target, ∀ r : ℝ, 0 < r → ∀ u, u ≠ 0 →
    r ^ 2 • K y (r • u) = P (y, r, u)
  /-- The first order. -/
  polar_zero : ∀ y ∈ (extChartAt (𝓡 3) c).target, ∀ u, u ≠ 0 →
    P (y, 0, u) = leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y u
  /-- The second order. -/
  polar_deriv : ∀ y ∈ (extChartAt (𝓡 3) c).target,
    ∀ (Ω : EuclideanSpace ℝ (Fin 3) →L[ℝ] FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3)
      (Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)),
      (∀ i u, fderiv ℝ (Manifold.operatorSymbol g o c i) y u =
        Ω u * Manifold.operatorSymbol g o c i y - Manifold.operatorSymbol g o c i y * Ω u -
          ∑ m, Γ u (EuclideanSpace.single m 1) i • Manifold.operatorSymbol g o c m y) →
      Manifold.operatorZero g o c y =
        -∑ i, Manifold.operatorSymbol g o c i y * Ω (EuclideanSpace.single i 1) →
      (∀ v w, Γ v w = Γ w v) → ∀ u, u ≠ 0 →
        deriv (fun t => P (y, t, u)) 0 =
          Ω u * leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y u +
            (1 / 2 : ℝ) • fderiv ℝ
              (leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y) u (Γ u u)

variable {g o c}

/-- The leading term of the Hodge system in closed form. -/
theorem leadingTerm_hodge_eq {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) c).target) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y z =
      (-(|(Manifold.positiveFrameInChart g o c y).det|⁻¹ / (4 * Real.pi) *
          radius (hodgeMetric g o c) y z ^ (-3 : ℤ))) •
        ∑ i, pairing (hodgeMetric g o c) y z (EuclideanSpace.single i 1) •
          Manifold.operatorSymbol g o c i y := by
  rw [leadingTerm_eq isFrozenMetric_hodgeMetric _ hy hz, leadingCoeff, sqrt_det_hodgeMetric hy]

variable (g o c) in
/-- **The Hodge system of a chart has a parametrix.** -/
theorem exists_isHodgeParametrix :
    ∃ (K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3)
      (P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
          FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3),
      IsHodgeParametrix g o c K R P := by
  have hg : IsFrozenMetric (extChartAt (𝓡 3) c).target (hodgeMetric g o c)
      (hodgeInverseMetric g o c) := isFrozenMetric_hodgeMetric
  obtain ⟨K, R, P, hK, hR, hP, heq, hPK, hP0, hP1⟩ :=
    exists_parametrix_gradient hg (fun i => Manifold.contDiffOn_operatorSymbol c i)
      (Manifold.contDiffOn_operatorZero c) (contDiffOn_leadingCoeff hg)
      fun y _ i j => operatorSymbol_mul_add y i j
  refine ⟨K, R, P, hK, hR, hP, heq, hPK, fun y hy u hu => ?_, fun y hy Ω Γ h1 h2 h3 u hu => ?_⟩
  · rw [leadingTerm_eq hg _ hy hu, neg_smul]
    exact hP0 y hy u hu
  · rw [leadingTerm_eq hg _ hy hu, neg_smul, Filter.EventuallyEq.fderiv_eq
      (f := fun z => -((leadingCoeff (hodgeMetric g o c) y *
        radius (hodgeMetric g o c) y z ^ (-3 : ℤ)) •
          ∑ i, pairing (hodgeMetric g o c) y z (EuclideanSpace.single i 1) •
            Manifold.operatorSymbol g o c i y))
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hu) fun z hz => by
        rw [leadingTerm_eq hg _ hy hz, neg_smul])]
    exact hP1 y hy Ω Γ h1 h2 h3 u hu

namespace IsHodgeParametrix

variable {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
      FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}

/-- The kernel is the leading term up to `o (‖z‖ ^ (-2))`. -/
theorem tendsto_leadingTerm (h : IsHodgeParametrix g o c K R P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) c).target) :
    Filter.Tendsto (fun z => ‖z‖ ^ 2 • (K y z -
      leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y z))
      (𝓝[≠] 0) (𝓝 0) :=
  tendsto_norm_sq_smul_sub_of_polar hy h.smooth_polar.continuousOn (fun _ ht _ hu =>
    (isSymbol_leadingTerm isFrozenMetric_hodgeMetric fun i =>
      Manifold.contDiffOn_operatorSymbol c i).map_smul isFrozenMetric_hodgeMetric hy ht hu)
    (h.polar y hy) (h.polar_zero y hy)

/-- **The delta identity**: the transposed system applied to a test row, paired with the kernel,
gives the row at `y` plus the pairing with the remainder. -/
theorem integral_transposeSystem_comp (h : IsHodgeParametrix g o c K R P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) c).target)
    {ψ : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3 →L[ℝ] ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ (extChartAt (𝓡 3) c).target) :
    MeasureTheory.Integrable (fun x => (transposeSystem (Manifold.operatorSymbol g o c)
        (Manifold.operatorZero g o c) ψ x).comp (K y (x - y))) ∧
      MeasureTheory.Integrable (fun x => (ψ x).comp (R y (x - y))) ∧
      ∫ x, (transposeSystem (Manifold.operatorSymbol g o c) (Manifold.operatorZero g o c)
          ψ x).comp (K y (x - y)) = ψ y + ∫ x, (ψ x).comp (R y (x - y)) := by
  have hg : IsFrozenMetric (extChartAt (𝓡 3) c).target (hodgeMetric g o c)
      (hodgeInverseMetric g o c) := isFrozenMetric_hodgeMetric
  have ha := fun i => Manifold.contDiffOn_operatorSymbol (g := g) (o := o) c i
  have hb := (Manifold.contDiffOn_operatorZero (g := g) (o := o) c).continuousOn
  have hK : ContDiffOn ℝ ∞ (K y) {z | z ≠ 0 ∧ y + z ∈ (extChartAt (𝓡 3) c).target} :=
    h.smooth.comp (contDiff_prodMk_right y).contDiffOn fun z hz => ⟨hy, hz.1⟩
  have hR : ContinuousOn (R y) {z | y + z ∈ (extChartAt (𝓡 3) c).target} :=
    h.smooth_remainder.continuousOn.comp (f := fun z => (y, z))
      (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨hy, hz⟩
  have hl := h.tendsto_leadingTerm hy
  exact ⟨integrable_transpose_comp hg ha hb hy hK hl hψ hψc hψU,
    integrable_test_comp hg.isOpen hR hψ hψc hψU,
    integral_transpose_comp_eq hg ha hb
      (fun z hz i j v => by
        have := congrArg (fun L => L v) (operatorSymbol_mul_add (g := g) (o := o) (c := c) z i j)
        simpa using this)
      hy hK hR (fun z => h.equation y hy z) hl hψ hψc hψU⟩

end IsHodgeParametrix

end Gauge.AxelrodSinger.Parametrix

end
