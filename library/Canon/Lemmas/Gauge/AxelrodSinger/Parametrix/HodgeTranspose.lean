/-
The transposed Hodge system of a row paired by the Riemannian volume.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.HodgeKernel
import Canon.Lemmas.Manifold.HodgeDecomposition.Symmetry
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The delta identity in the pairing of forms

The system `d + δ` in a chart is symmetric for the pairing with the density `ρ` of the volume, so
its formal adjoint for `ρ` is itself.  Hence the transposed system of the row `ρ ⟪w, -⟫` is the row
`ρ ⟪(d + δ) w, -⟫`, and the kernel of the parametrix inverts the system in that pairing up to its
remainder.

## Main results

* `Gauge.AxelrodSinger.Parametrix.formalAdjointZero_hodge`: the term of order zero is symmetric.
* `Gauge.AxelrodSinger.Parametrix.transposeSystem_hodge`: the transposed system of such a row.
* `Gauge.AxelrodSinger.Parametrix.IsHodgeParametrix.integral_inner_system_comp`: the delta
  identity in the pairing.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {c : M}

variable (g o c) in
/-- The density of the volume in the chart at `c`. -/
def hodgeDensity (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |(Manifold.positiveFrameInChart g o c z).det|⁻¹

/-- The density is smooth and positive on the chart. -/
theorem contDiffOn_hodgeDensity :
    ContDiffOn ℝ ∞ (hodgeDensity g o c) (extChartAt (𝓡 3) c).target ∧
      ∀ z ∈ (extChartAt (𝓡 3) c).target, 0 < hodgeDensity g o c z := by
  obtain ⟨hdet, hne⟩ := Manifold.contDiffOn_det_positiveFrameInChart (g := g) (o := o) c
  exact ⟨((hdet.norm ℝ hne).inv fun z hz => norm_ne_zero_iff.2 (hne z hz)).congr
    fun z _ => by simp [hodgeDensity, Real.norm_eq_abs],
    fun z hz => inv_pos.2 (abs_pos.2 (hne z hz))⟩

/-- The symbol is skew. -/
theorem adjoint_operatorSymbol (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    -ContinuousLinearMap.adjoint (Manifold.operatorSymbol g o c i z) =
      Manifold.operatorSymbol g o c i z := by
  refine ContinuousLinearMap.ext fun p => ext_inner_left ℝ fun q => ?_
  rw [neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  simp only [Manifold.operatorSymbol, sum_apply, smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, FormCoeff.inner_clifford_left, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- **The term of order zero is its own formal adjoint for the density.** -/
theorem formalAdjointZero_hodge {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (extChartAt (𝓡 3) c).target) :
    DiracSystem.formalAdjointZero (fun i => EuclideanSpace.single i (1 : ℝ))
        (hodgeDensity g o c) (Manifold.operatorSymbol g o c) (Manifold.operatorZero g o c) x =
      Manifold.operatorZero g o c x := by
  set U := (extChartAt (𝓡 3) c).target with hU'
  have hU : IsOpen U := isOpen_extChartAt_target c
  set a := Manifold.operatorSymbol g o c
  set b := Manifold.operatorZero g o c
  obtain ⟨hρ, hρ0⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  set b' := DiracSystem.formalAdjointZero (fun i => EuclideanSpace.single i (1 : ℝ))
    (hodgeDensity g o c) a b with hb'
  have ha : ∀ i, ContDiffOn ℝ ∞ (a i) U := Manifold.contDiffOn_operatorSymbol c
  have hb : ContDiffOn ℝ ∞ b U := Manifold.contDiffOn_operatorZero c
  have hb's : ContDiffOn ℝ ∞ b' U :=
    DiracSystem.contDiffOn_formalAdjointZero hU _ hρ (fun y hy => (hρ0 y hy).ne') ha hb
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun p => ?_
  set f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z => hodgeDensity g o c z * (⟪p, b' z v⟫ - ⟪p, b z v⟫) with hf
  have hfc : ContinuousOn f U :=
    hρ.continuousOn.mul ((continuousOn_const.inner (hb's.continuousOn.clm_apply
      continuousOn_const)).sub (continuousOn_const.inner (hb.continuousOn.clm_apply
        continuousOn_const)))
  have hzero : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ z, φ z • f z = 0 := by
    intro φ hφ hφc hφU
    set w : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3 := fun z => φ z • v with hw
    have hws : HasCompactSupport w := hφc.smul_right
    have hwU : tsupport w ⊆ U := (tsupport_smul_subset_left φ fun _ => v).trans hφU
    have h1 := Manifold.integral_inner_operator_symm (g := g) (o := o) c
      (f := fun _ => p) (w := w) contDiffOn_const (hφ.smul contDiff_const) hws hwU
    have h2 := DiracSystem.integral_inner_formalAdjoint (μ := volume) hU hws hwU
      (fun i => EuclideanSpace.single i (1 : ℝ)) (hρ.of_le (by simp))
      (fun y hy => (hρ0 y hy).ne') (fun i => (ha i).of_le (by simp)) hb.continuousOn
      (u := fun _ => p) (w := w) contDiffOn_const
      ((hφ.smul contDiff_const).contDiffOn.of_le (by simp))
      (Or.inr fun z hz => image_eq_zero_of_notMem_tsupport hz)
    have e : ∀ z, FormCoeff.stdBasis 3 z = EuclideanSpace.single z (1 : ℝ) := stdBasis_three
    have hρe : ∀ z ∈ U, (Manifold.formCharts g o).chartDensity c z = hodgeDensity g o c z :=
      fun z hz => Manifold.chartDensity_formCharts c hz
    have hout : ∀ z ∉ U, w z = 0 ∧ fderiv ℝ w z = 0 := fun z hz =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hwU h),
        fderiv_of_notMem_tsupport ℝ fun h => hz (hwU h)⟩
    have e1 : ∀ z, (Manifold.formCharts g o).chartDensity c z * ⟪(∑ i, a i z
        (fderiv ℝ (fun _ => p) z (FormCoeff.stdBasis 3 i))) + b z p, w z⟫ =
        hodgeDensity g o c z * ⟪(∑ i, a i z
          (fderiv ℝ (fun _ => p) z (EuclideanSpace.single i 1))) + b z p, w z⟫ := fun z => by
      by_cases hz : z ∈ U
      · simp [hρe z hz]
      · simp [(hout z hz).1]
    have e2 : ∀ z, (Manifold.formCharts g o).chartDensity c z * ⟪p, (∑ i, a i z
        (fderiv ℝ w z (FormCoeff.stdBasis 3 i))) + b z (w z)⟫ =
        hodgeDensity g o c z * ⟪p, (∑ i, a i z
          (fderiv ℝ w z (EuclideanSpace.single i 1))) + b z (w z)⟫ := fun z => by
      by_cases hz : z ∈ U
      · simp only [hρe z hz, e]
      · simp [hout z hz]
    simp only [adjoint_operatorSymbol, e1, e2, a, b] at h1 h2
    rw [h2] at h1
    have hd : ∀ z, φ z • f z =
        hodgeDensity g o c z * ⟪p, (∑ i, a i z (fderiv ℝ w z (EuclideanSpace.single i 1))) +
            b' z (w z)⟫ -
          hodgeDensity g o c z * ⟪p, (∑ i, a i z (fderiv ℝ w z (EuclideanSpace.single i 1))) +
            b z (w z)⟫ := fun z => by
      simp only [hf, hw, map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul]
      ring
    have hi : ∀ B : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3,
        ContinuousOn B U → Integrable fun z => hodgeDensity g o c z *
          ⟪p, (∑ i, a i z (fderiv ℝ w z (EuclideanSpace.single i 1))) + B z (w z)⟫ :=
      fun B hB => by
      refine (ContinuousOn.continuous_of_tsupport_subset ?_ hU ((closure_minimal
        (Function.support_subset_iff'.2 fun z hzw => by
          simp [image_eq_zero_of_notMem_tsupport hzw, fderiv_of_notMem_tsupport ℝ hzw])
        (isClosed_tsupport w)).trans hwU)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hws fun z hzw => by
            simp [image_eq_zero_of_notMem_tsupport hzw, fderiv_of_notMem_tsupport ℝ hzw])
      have hwc : ContDiffOn ℝ ∞ w U := (hφ.smul contDiff_const).contDiffOn
      exact hρ.continuousOn.mul (continuousOn_const.inner ((continuousOn_finsetSum _ fun i _ =>
        (ha i).continuousOn.clm_apply ((hwc.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
          continuousOn_const)).add (hB.clm_apply hwc.continuousOn)))
    simp only [hd]
    rw [integral_sub (hi _ hb's.continuousOn) (hi _ hb.continuousOn), sub_eq_zero]
    exact h1
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hfc.locallyIntegrableOn hU.measurableSet) hzero
  have hfx : f x = 0 :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae) hU hfc
      continuousOn_const hx
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfx).resolve_left (hρ0 x hx).ne')

/-- **The transposed system of a row paired by the density.** -/
theorem transposeSystem_hodge {w : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (extChartAt (𝓡 3) c).target)
    (hw : DifferentiableAt ℝ w x) :
    transposeSystem (Manifold.operatorSymbol g o c) (Manifold.operatorZero g o c)
        (fun z => hodgeDensity g o c z • innerSL ℝ (w z)) x =
      hodgeDensity g o c x • innerSL ℝ ((∑ i, Manifold.operatorSymbol g o c i x
        (fderiv ℝ w x (EuclideanSpace.single i 1))) + Manifold.operatorZero g o c x (w x)) := by
  obtain ⟨hρ, hρ0⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  have hU := (isOpen_extChartAt_target (I := 𝓡 3) c).mem_nhds hx
  set ρ := hodgeDensity g o c
  refine ContinuousLinearMap.ext fun p => ?_
  have hd : ∀ i, fderiv ℝ (fun z => (ρ z • innerSL ℝ (w z)).comp
      (Manifold.operatorSymbol g o c i z)) x (EuclideanSpace.single i 1) p =
        ρ x * ⟪fderiv ℝ w x (EuclideanSpace.single i 1), Manifold.operatorSymbol g o c i x p⟫ +
          ⟪w x, fderiv ℝ (fun z => ρ z • Manifold.operatorSymbol g o c i z) x
            (EuclideanSpace.single i 1) p⟫ := fun i => by
    have dρa : HasFDerivAt (fun z => ρ z • Manifold.operatorSymbol g o c i z) _ x :=
      (((hρ.smul (Manifold.contDiffOn_operatorSymbol (g := g) (o := o) c i)).contDiffAt
        hU).differentiableAt
      (by simp)).hasFDerivAt
    have dcomp := ((innerSL ℝ).hasFDerivAt.comp x hw.hasFDerivAt).clm_comp dρa
    rw [show (fun z => (ρ z • innerSL ℝ (w z)).comp (Manifold.operatorSymbol g o c i z)) =
      fun z => ((innerSL ℝ ∘ w) z).comp (ρ z • Manifold.operatorSymbol g o c i z) from
        funext fun z => by simp, dcomp.fderiv]
    simp [Pi.smul_def']
    change ⟪w x, _⟫ + ρ x * ⟪fderiv ℝ w x _, _⟫ = _
    ring
  have hadj := congrArg (fun A => ⟪A (w x), p⟫) (formalAdjointZero_hodge (g := g) (o := o) hx)
  simp only [DiracSystem.formalAdjointZero, ContinuousLinearMap.adjoint_inner_left, sub_apply,
    smul_apply, sum_apply, inner_sub_right, inner_sum, real_inner_smul_right] at hadj
  have hs : ∀ i (u : FormCoeff.Coeff 3), ⟪u, Manifold.operatorSymbol g o c i x p⟫ =
      -⟪Manifold.operatorSymbol g o c i x u, p⟫ := fun i u => by
    conv_rhs => rw [← adjoint_operatorSymbol, neg_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  simp only [transposeSystem, sub_apply, sum_apply, ContinuousLinearMap.comp_apply, hd,
    smul_apply, innerSL_apply_apply, smul_eq_mul, Finset.sum_add_distrib, hs,
    inner_add_left, sum_inner, mul_add, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, ← hadj,
    mul_sub]
  simp only [← mul_assoc, ρ, mul_inv_cancel₀ (hρ0 x hx).ne', one_mul]
  ring

namespace IsHodgeParametrix

variable {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}

/-- **The delta identity in the pairing of forms.** -/
theorem integral_inner_system_comp (h : IsHodgeParametrix g o c K R P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) c).target)
    {w : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ (extChartAt (𝓡 3) c).target) :
    Integrable (fun x => (hodgeDensity g o c x • innerSL ℝ ((∑ i,
        Manifold.operatorSymbol g o c i x (fderiv ℝ w x (EuclideanSpace.single i 1))) +
          Manifold.operatorZero g o c x (w x))).comp (K y (x - y))) ∧
      Integrable (fun x => (hodgeDensity g o c x • innerSL ℝ (w x)).comp (R y (x - y))) ∧
      ∫ x, (hodgeDensity g o c x • innerSL ℝ ((∑ i,
          Manifold.operatorSymbol g o c i x (fderiv ℝ w x (EuclideanSpace.single i 1))) +
            Manifold.operatorZero g o c x (w x))).comp (K y (x - y)) =
        hodgeDensity g o c y • innerSL ℝ (w y) +
          ∫ x, (hodgeDensity g o c x • innerSL ℝ (w x)).comp (R y (x - y)) := by
  set U := (extChartAt (𝓡 3) c).target
  have hU : IsOpen U := isOpen_extChartAt_target c
  obtain ⟨hρ, -⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  set ψ : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3 →L[ℝ] ℝ :=
    fun x => hodgeDensity g o c x • innerSL ℝ (w x) with hψ
  have hψ0 : ∀ x ∉ tsupport w, ψ x = 0 := fun x hx => by
    simp [hψ, image_eq_zero_of_notMem_tsupport hx]
  have hsub : tsupport ψ ⊆ tsupport w :=
    closure_minimal (fun x hx => by_contra fun h' => hx (hψ0 x h')) (isClosed_tsupport w)
  have hψs : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact (hρ.contDiffAt (hU.mem_nhds hx)).smul
        ((innerSL ℝ).contDiff.contDiffAt.comp x hw.contDiffAt)
    · exact (contDiffAt_const (c := (0 : FormCoeff.Coeff 3 →L[ℝ] ℝ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isClosed_tsupport w).isOpen_compl.mem_nhds
          fun h' => hx (hwU h')) fun z hz => hψ0 z hz)
  have heq : ∀ x, transposeSystem (Manifold.operatorSymbol g o c) (Manifold.operatorZero g o c)
      ψ x = hodgeDensity g o c x • innerSL ℝ ((∑ i, Manifold.operatorSymbol g o c i x
        (fderiv ℝ w x (EuclideanSpace.single i 1))) + Manifold.operatorZero g o c x (w x)) := by
    intro x
    by_cases hx : x ∈ U
    · exact transposeSystem_hodge hx (hw.differentiable (by simp) x)
    · have hxw : x ∉ tsupport w := fun h' => hx (hwU h')
      have hxψ : x ∉ tsupport ψ := fun h' => hxw (hsub h')
      simp [transposeSystem, hψ0 x hxw, image_eq_zero_of_notMem_tsupport hxw,
        fderiv_of_notMem_tsupport ℝ hxw, (eventually_comp_eq_zero hxψ _).fderiv_eq]
  obtain ⟨h1, h2, h3⟩ := h.integral_transposeSystem_comp hy hψs
    (hwc.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hsub) (hsub.trans hwU)
  simp only [heq] at h1 h3
  exact ⟨h1, h2, h3⟩

end IsHodgeParametrix

end Gauge.AxelrodSinger.Parametrix

end
