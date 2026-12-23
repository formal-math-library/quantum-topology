/-
A propagator kernel is closed off the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BlockValues
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ReadingBox
import Canon.Lemmas.Gauge.CovariantSquare

/-!
# A propagator kernel is closed off the diagonal

If the twisted Laplace equation is solvable then `K = d* Δ⁻¹` satisfies `d K + K d = 1`.  Read on
forms supported in a chart away from a point, differentiated under the integral and integrated by
parts, this says in each of the four bidegrees that the exterior derivative of the kernel vanishes
at pairs of distinct points.

## Main results

* `Gauge.AxelrodSinger.extDeriv_kernelSectionForm_eq_zero`.
-/

open MulOpposite MeasureTheory Module Set Filter
open Jacobi.ConfigurationPartition (coordinateSign)
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

variable {U W : Set M} {s t : M → P.E} {x₀ c : M} {A O : Set (EuclideanSpace ℝ (Fin 3))} {σ : ℝ}
  (hbox : IsReadingBox Θ o L U W s t x₀ c A O σ)

include hbox

variable (hL : IsPropagatorKernel Θ g o B L)
  (hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
    IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)

include hL hsolve

/-- What `d K + K d = 1` says on a form supported in the box, in positive degree. -/
theorem IsReadingBox.homotopy_eq {k : ℕ}
    {θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : ContDiff ℝ ∞ θ) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCO : C ⊆ O)
    (hθ0 : ∀ z ∉ C, θ z = 0) (hu : extChartAt (𝓡 3) x₀ x₀ ∈ A) (ξ ζ : E) :
    ∃ J : EuclideanSpace ℝ (Fin 3) → (Fin k → EuclideanSpace ℝ (Fin 3)) → ℝ,
      (∀ u ∈ A, ∀ v, J u v = ∫ z in C, kernelPairing
        (fun _ _ => kernelReading L s t x₀ c (u, z)) (fun _ => scalarTimes (θ z) ζ)
        (s ((extChartAt (𝓡 3) x₀).symm u)) (t ((extChartAt (𝓡 3) c).symm z)) ξ v
        fun i => EuclideanSpace.single i 1) ∧
      ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
          fderiv ℝ (fun u => J u (i.removeNth v)) (extChartAt (𝓡 3) x₀ x₀) (v i) +
        ∫ z in C, kernelPairing
          (fun _ _ => kernelReading L s t x₀ c (extChartAt (𝓡 3) x₀ x₀, z))
          (fun _ => scalarTimes (_root_.extDeriv θ z) ζ)
          (s x₀) (t ((extChartAt (𝓡 3) c).symm z)) ξ v
          (fun i => EuclideanSpace.single i 1) = 0 := by
  obtain ⟨hs, ht⟩ := hbox.section_left, hbox.section_right
  have hCt : C ⊆ (extChartAt (𝓡 3) c).target := fun z hz => (hbox.subset_right (hCO hz)).1
  have hCW : (extChartAt (𝓡 3) c).symm '' C ⊆ W := by
    rintro x ⟨z, hz, rfl⟩
    exact (hbox.subset_right (hCO hz)).2
  have hsign : ∀ x ∈ (extChartAt (𝓡 3) c).symm '' C, coordinateSign o c x = σ := by
    rintro x ⟨z, hz, rfl⟩
    exact hbox.sign z (hCO hz)
  set ψ := chartExtension I W t c θ ζ
  have hψ := isAdjointForm_chartExtension ζ ht hθ hC hCt hCW hθ0
  obtain ⟨φ, hφ, hΔ⟩ := hsolve ψ hψ
  set η := twistedCodiff g o Θ φ
  set u₀ := extChartAt (𝓡 3) x₀ x₀ with hu₀
  let Λ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.flip ξ)
  let ηc := Manifold.formInChartB (𝓡 3) x₀ (sectionForm η s)
  have hrep : ∀ u ∈ A, ∀ v : Fin k → EuclideanSpace ℝ (Fin 3),
      Λ (ηc u v) = σ * ∫ z in C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u, z))
        (fun _ => scalarTimes (θ z) ζ) (s ((extChartAt (𝓡 3) x₀).symm u))
        (t ((extChartAt (𝓡 3) c).symm z)) ξ v fun i => EuclideanSpace.single i 1 := by
    intro u hu v
    refine bilin_formInChartB_twistedCodiff hL hφ hψ hΔ s ht hC hCt hCW
      (fun p hp => chartExtension_eq_zero ζ ht hθ0 hp) hsign (χ := fun z => scalarTimes (θ z) ζ)
      (fun z hz => ?_) (hbox.subset_left hu).1 ξ v
    refine ContinuousAlternatingMap.ext fun w => ?_
    refine (chartExtension_apply ζ ht (hCW ⟨z, hz, rfl⟩)
      ((extChartAt (𝓡 3) c).map_target (hCt hz)) _).trans ?_
    exact congrArg (· • ζ) (DFunLike.congr_fun
      (Manifold.LocalCohomology.formInChartB_chartForm c θ (hCt hz)) w)
  have hrep' : ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3),
      Λ (twistedCodiff g o Θ (twistedDeriv Θ φ) (s x₀) v) = σ * ∫ z in C, kernelPairing
        (fun _ _ => kernelReading L s t x₀ c (u₀, z))
        (fun _ => scalarTimes (_root_.extDeriv θ z) ζ) (s x₀)
        (t ((extChartAt (𝓡 3) c).symm z)) ξ v fun i => EuclideanSpace.single i 1 := by
    intro v
    have h := bilin_formInChartB_twistedCodiff hL (isAdjointForm_twistedDeriv hφ)
      (isAdjointForm_twistedDeriv hψ) (isTwistedLaplacian_twistedDeriv hφ hΔ) s ht hC hCt hCW
      (fun p hp => twistedDeriv_chartExtension_eq_zero ζ ht hθ hC hCt hCW hθ0 hp) hsign
      (χ := fun z => scalarTimes (_root_.extDeriv θ z) ζ) (fun z hz => ?_)
      (hbox.subset_left hu).1 ξ v
    · rw [Manifold.formInChart_extChartAt_self, hu₀, extChartAt_to_inv] at h
      exact h
    · refine ContinuousAlternatingMap.ext fun w => ?_
      refine (twistedDeriv_chartExtension_apply ζ ht hθ hC hCt hCW hθ0 (hCW ⟨z, hz, rfl⟩)
        ((extChartAt (𝓡 3) c).map_target (hCt hz)) _).trans ?_
      exact congrArg (· • ζ) (DFunLike.congr_fun
        (Manifold.LocalCohomology.formInChartB_chartForm c (_root_.extDeriv θ) (hCt hz)) w)
  refine ⟨fun u v => σ⁻¹ * Λ (ηc u v), fun u hu v => ?_, fun v => ?_⟩
  · show σ⁻¹ * Λ (ηc u v) = _
    rw [hrep u hu v, inv_mul_cancel_left₀ hbox.sign_ne]
  have hx₀ : x₀ ∈ U := by
    have := (hbox.subset_left hu).2
    rwa [mem_preimage, hu₀, extChartAt_to_inv] at this
  have hηd : DifferentiableAt ℝ ηc u₀ := by
    have hsm := (isSmoothFormOn_sectionForm (isAdjointForm_twistedCodiff g o hφ) hs x₀
      hx₀).differentiableWithinAt (by simp)
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hsm
  have hd : twistedDeriv Θ η (s x₀) = _root_.extDeriv ηc u₀ := by
    rw [twistedDeriv_apply (isAdjointForm_twistedCodiff g o hφ) hs hx₀]
    show extDerivWithin ηc (range (𝓡 3)) u₀ = _
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  have hzero : ψ (s x₀) = 0 := chartExtension_eq_zero ζ ht hθ0 (by
    rw [(hs.2.2 x₀ hx₀).1]
    rintro ⟨z, hz, he⟩
    have hne := hbox.ne u₀ hu z (hCO hz)
    rw [hu₀, extChartAt_to_inv] at hne
    exact hne he.symm)
  have hv := congrArg (fun q : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E =>
    Λ (q (s x₀) v)) (eq_homotopy hφ hΔ)
  rw [show Λ (ψ (s x₀) v) = 0 by rw [hzero]; exact map_zero Λ] at hv
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, map_add, hrep', hd,
    _root_.extDeriv_apply hηd, map_sum] at hv
  have hterm : ∀ i : Fin (k + 1),
      fderiv ℝ (fun u => σ⁻¹ * Λ (ηc u (i.removeNth v))) u₀ (v i) =
        σ⁻¹ * Λ (fderiv ℝ (fun u => ηc u (i.removeNth v)) u₀ (v i)) := fun i => by
    have hdi : DifferentiableAt ℝ (fun u => ηc u (i.removeNth v)) u₀ :=
      (ContinuousAlternatingMap.apply ℝ _ E (i.removeNth v)).differentiableAt.comp u₀ hηd
    have h := ((Λ.hasFDerivAt.comp u₀ hdi.hasFDerivAt).const_mul σ⁻¹).fderiv
    exact congrArg (· (v i)) h
  simp only [hterm]
  refine mul_left_cancel₀ hbox.sign_ne ?_
  rw [mul_zero, mul_add, Finset.mul_sum, hv]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  have hσ := hbox.sign_ne
  simp only [zsmul_eq_mul, map_zsmul]
  push_cast
  field_simp

/-- What `K d = 1` says on a function supported in the box. -/
theorem IsReadingBox.integral_zero_eq {θ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ}
    (hθ : ContDiff ℝ ∞ θ) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCO : C ⊆ O)
    (hθ0 : ∀ z ∉ C, θ z = 0) (hu : extChartAt (𝓡 3) x₀ x₀ ∈ A) (ξ ζ : E) :
    ∫ z in C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (extChartAt (𝓡 3) x₀ x₀, z))
      (fun _ => scalarTimes (_root_.extDeriv θ z) ζ) (s x₀) (t ((extChartAt (𝓡 3) c).symm z)) ξ
      ![] (fun i => EuclideanSpace.single i 1) = 0 := by
  obtain ⟨hs, ht⟩ := hbox.section_left, hbox.section_right
  have hCt : C ⊆ (extChartAt (𝓡 3) c).target := fun z hz => (hbox.subset_right (hCO hz)).1
  have hCW : (extChartAt (𝓡 3) c).symm '' C ⊆ W := by
    rintro x ⟨z, hz, rfl⟩
    exact (hbox.subset_right (hCO hz)).2
  have hψ := isAdjointForm_chartExtension ζ ht hθ hC hCt hCW hθ0
  obtain ⟨φ, hφ, hΔ⟩ := hsolve _ hψ
  have hx₀ : x₀ ∈ U := by
    have := (hbox.subset_left hu).2
    rwa [mem_preimage, extChartAt_to_inv] at this
  have h := bilin_formInChartB_twistedCodiff hL (isAdjointForm_twistedDeriv hφ)
    (isAdjointForm_twistedDeriv hψ) (isTwistedLaplacian_twistedDeriv hφ hΔ) s ht hC hCt hCW
    (fun p hp => twistedDeriv_chartExtension_eq_zero ζ ht hθ hC hCt hCW hθ0 hp)
    (σ := σ) (by rintro x ⟨z, hz, rfl⟩; exact hbox.sign z (hCO hz))
    (χ := fun z => scalarTimes (_root_.extDeriv θ z) ζ) (fun z hz => ?_)
    (hbox.subset_left hu).1 ξ ![]
  · rw [Manifold.formInChart_extChartAt_self, extChartAt_to_inv,
      ← eq_twistedCodiff_twistedDeriv hφ hΔ] at h
    have h0 : chartExtension I W t c θ ζ (s x₀) = 0 := chartExtension_eq_zero ζ ht hθ0 (by
      rw [(hs.2.2 x₀ hx₀).1]
      rintro ⟨z, hz, he⟩
      have hne := hbox.ne _ hu z (hCO hz)
      rw [extChartAt_to_inv] at hne
      exact hne he.symm)
    have hl : B (sectionForm (chartExtension I W t c θ ζ) s x₀ ![]) ξ = 0 := by
      show B (chartExtension I W t c θ ζ (s x₀) ![]) ξ = 0
      rw [h0]
      simp
    exact (mul_eq_zero.1 (h.symm.trans hl)).resolve_left hbox.sign_ne
  · refine ContinuousAlternatingMap.ext fun w => ?_
    refine (twistedDeriv_chartExtension_apply ζ ht hθ hC hCt hCW hθ0 (hCW ⟨z, hz, rfl⟩)
      ((extChartAt (𝓡 3) c).map_target (hCt hz)) _).trans ?_
    exact congrArg (· • ζ) (DFunLike.congr_fun
      (Manifold.LocalCohomology.formInChartB_chartForm c (_root_.extDeriv θ) (hCt hz)) w)

/-- The bidegree `(0,3)` of the derivative vanishes. -/
theorem IsReadingBox.extDeriv_secondThree (hu : extChartAt (𝓡 3) x₀ x₀ ∈ A)
    (hz : extChartAt (𝓡 3) c c ∈ O) (ξ ζ : E) :
    _root_.extDeriv (kernelReading L s t x₀ c) (extChartAt (𝓡 3) x₀ x₀, extChartAt (𝓡 3) c c)
      ![(0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1),
        (0, EuclideanSpace.single 2 1)] ξ ζ = 0 := by
  set u₀ := extChartAt (𝓡 3) x₀ x₀
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun j =>
    (0, EuclideanSpace.single j 1)
  let G : Fin 3 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun j =>
    kernelCoefficient L s t x₀ c ξ ζ (a (j + 1)) (a (j + 2))
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ∑ j, fderiv ℝ (G j) (u₀, z) (a j)
  have hR : R (extChartAt (𝓡 3) c c) = 0 := by
    refine eq_zero_of_forall_test (μ := volume) hbox.open_right (continuousOn_finsetSum _ fun j _ =>
      hbox.continuousOn_fderiv ξ ζ _ _ hu _) (fun f C hf hC hCO hfC => ?_) hz
    have h := hbox.integral_zero_eq hL hsolve (θ := fun z => f z • coordWedge Fin.elim0)
      (hf.smul contDiff_const) hC hCO (fun z hz => by simp [hfC z hz]) hu ξ ζ
    have hcG : ∀ j, ContinuousOn (fun z => G j (u₀, z)) O := fun j =>
      hbox.continuousOn_coefficient ξ ζ _ _ hu
    have hP : ∀ z ∈ C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u₀, z))
        (fun _ => scalarTimes (_root_.extDeriv (fun z => f z • coordWedge Fin.elim0) z) ζ) (s x₀)
        (t ((extChartAt (𝓡 3) c).symm z)) ξ ![] (fun i => EuclideanSpace.single i 1) =
          ∑ j, fderiv ℝ f z (EuclideanSpace.single j 1) * G j (u₀, z) := by
      intro z _
      rw [extDeriv_smul_coordWedge (hf.differentiable (by simp) z), scalarTimes_sum,
        kernelPairing_sum Finset.univ (fun j _ => scalarTimes
          (fderiv ℝ f z (EuclideanSpace.single j 1) • coordWedge ![coordinate j]) ζ) _ _ _ ?_ ξ]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [scalarTimes_smul, kernelPairing_coordOne, map_smul, smul_eq_mul]
        rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 3
    rw [setIntegral_congr_fun hC.isClosed.measurableSet hP,
      integral_finsetSum _ fun j _ => integrableOn_test_mul
        (((hf.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv one_ne_zero).clm_apply
          continuous_const) hC hCO (hcG j),
      Finset.sum_congr rfl fun j _ => hbox.integral_fderiv_mul hf hC hCO hfC ξ ζ _ _ hu _,
      Finset.sum_neg_distrib, neg_eq_zero] at h
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => integrableOn_test_mul hf.continuous hC hCO
      (hbox.continuousOn_fderiv ξ ζ _ _ hu _)]
    exact h
  have e12 : kernelCoefficient L s t x₀ c ξ ζ (a 0) (a 2) = fun w => -G 1 w := funext fun w => by
    have hsw := ((kernelReading L s t x₀ c w).toAlternatingMap.map_swap ![a 2, a 0]
      (show (0 : Fin 2) ≠ 1 by decide))
    rw [show ![a 2, a 0] ∘ Equiv.swap (0 : Fin 2) 1 = ![a 0, a 2] from
      funext fun i => by fin_cases i <;> rfl] at hsw
    exact congrArg (fun b : E →L[ℝ] E →L[ℝ] ℝ => b ξ ζ) hsw
  rw [hbox.extDeriv_apply (mk_mem_prod hu hz), e12, fderiv_fun_neg]
  simpa [R, G, a, Fin.sum_univ_three] using hR

/-- The bidegree `(1,2)` of the derivative vanishes. -/
theorem IsReadingBox.extDeriv_secondTwo (hu : extChartAt (𝓡 3) x₀ x₀ ∈ A)
    (hz : extChartAt (𝓡 3) c c ∈ O) (d : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    _root_.extDeriv (kernelReading L s t x₀ c) (extChartAt (𝓡 3) x₀ x₀, extChartAt (𝓡 3) c c)
      ![(x, 0), (0, EuclideanSpace.single (d + 1) 1), (0, EuclideanSpace.single (d + 2) 1)]
        ξ ζ = 0 := by
  set u₀ := extChartAt (𝓡 3) x₀ x₀
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
  let g₀ := kernelCoefficient L s t x₀ c ξ ζ ((0 : EuclideanSpace ℝ (Fin 3)), e (d + 1))
    ((0 : EuclideanSpace ℝ (Fin 3)), e (d + 2))
  let g₁ := kernelCoefficient L s t x₀ c ξ ζ (x, (0 : EuclideanSpace ℝ (Fin 3)))
    ((0 : EuclideanSpace ℝ (Fin 3)), e (d + 1))
  let g₂ := kernelCoefficient L s t x₀ c ξ ζ (x, (0 : EuclideanSpace ℝ (Fin 3)))
    ((0 : EuclideanSpace ℝ (Fin 3)), e (d + 2))
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => fderiv ℝ g₀ (u₀, z) (x, 0) -
    fderiv ℝ g₂ (u₀, z) (0, e (d + 1)) + fderiv ℝ g₁ (u₀, z) (0, e (d + 2))
  have hR : R (extChartAt (𝓡 3) c c) = 0 := by
    refine eq_zero_of_forall_test (μ := volume) hbox.open_right
      (((hbox.continuousOn_fderiv ξ ζ _ _ hu _).sub
      (hbox.continuousOn_fderiv ξ ζ _ _ hu _)).add (hbox.continuousOn_fderiv ξ ζ _ _ hu _))
      (fun f C hf hC hCO hfC => ?_) hz
    obtain ⟨J, hJ, hh⟩ := hbox.homotopy_eq hL hsolve (k := 0)
      (θ := fun z => f z • coordWedge ![coordinate d]) (hf.smul contDiff_const) hC hCO
      (fun z hz => by simp [hfC z hz]) hu ξ ζ
    have h := hh ![x]
    rw [Fin.sum_univ_one] at h
    have hJ' : (fun u => J u ((0 : Fin 1).removeNth ![x])) =ᶠ[𝓝 u₀]
        fun u => ∫ z in C, f z * g₀ (u, z) := by
      refine eventually_of_mem (hbox.open_left.mem_nhds hu) fun u huA => ?_
      dsimp only
      rw [hJ u huA]
      refine setIntegral_congr_fun hC.isClosed.measurableSet fun z _ => ?_
      rw [scalarTimes_smul, Subsingleton.elim ((0 : Fin 1).removeNth ![x]) ![],
        kernelPairing_coordOne, map_smul, smul_eq_mul]
      rfl
    rw [hJ'.fderiv_eq, (fderiv_integral_mul (μ := volume) hbox.open_left hbox.open_right
      hf.continuous hC hCO ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) hu _).2] at h
    have hP : ∀ z ∈ C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u₀, z))
        (fun _ => scalarTimes (_root_.extDeriv (fun z => f z • coordWedge ![coordinate d]) z) ζ)
        (s x₀) (t ((extChartAt (𝓡 3) c).symm z)) ξ ![x] (fun i => EuclideanSpace.single i 1) =
          fderiv ℝ f z (e (d + 1)) * g₂ (u₀, z) - fderiv ℝ f z (e (d + 2)) * g₁ (u₀, z) := by
      intro z _
      have hsum : ∀ F : Fin 3 → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ,
          ∑ j, F j = F d + F (d + 1) + F (d + 2) := fun F => by
        fin_cases d <;> simp [Fin.sum_univ_three] <;> abel
      have hc0 : coordWedge (Fin.cons (coordinate d) ![coordinate d]) = 0 :=
        coordWedge_eq_zero (i := 0) (j := 1) (by decide) rfl
      have e3 : ∀ d : Fin 3, d + 2 + 1 = d ∧ d + 2 + 2 = d + 1 ∧ d + 1 + 1 = d + 2 ∧
          d + 1 + 2 = d := by decide
      obtain ⟨f1, f2, f3, f4⟩ := e3 d
      let w₁ := fderiv ℝ f z (e (d + 1))
      let w₂ := fderiv ℝ f z (e (d + 2))
      rw [extDeriv_smul_coordWedge (hf.differentiable (by simp) z), hsum, hc0, smul_zero,
        zero_add, kernelPairing_sum (Finset.univ : Finset (Fin 2))
          (![fun _ => scalarTimes (coordWedge ![coordinate (d + 2 + 1), coordinate (d + 2 + 2)])
              ((-w₁) • ζ),
            fun _ => scalarTimes (coordWedge ![coordinate (d + 1 + 1), coordinate (d + 1 + 2)])
              (w₂ • ζ)]) _ _ _ ?_ ξ]
      · rw [Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [kernelPairing_coordTwo, kernelPairing_coordTwo, map_smul, map_smul]
        simp only [smul_eq_mul, neg_mul, neg_neg, ← sub_eq_add_neg]
        rfl
      · ext v
        simp [Fin.sum_univ_two, f1, f2, f3, f4, scalarTimes_apply, coordWedge_apply,
          Matrix.det_fin_two, w₁, w₂, e, add_smul, smul_smul]
        module
    rw [setIntegral_congr_fun hC.isClosed.measurableSet hP, integral_sub
      (integrableOn_test_mul (((hf.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv
        one_ne_zero).clm_apply continuous_const) hC hCO (hbox.continuousOn_coefficient ξ ζ _ _ hu))
      (integrableOn_test_mul (((hf.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv
        one_ne_zero).clm_apply continuous_const) hC hCO (hbox.continuousOn_coefficient ξ ζ _ _ hu)),
      hbox.integral_fderiv_mul hf hC hCO hfC ξ ζ _ _ hu,
      hbox.integral_fderiv_mul hf hC hCO hfC ξ ζ _ _ hu] at h
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
    have i0 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ g₀ (u₀, z) (x, 0)) hf.continuous hC
      hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    have i1 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ g₂ (u₀, z) (0, e (d + 1)))
      hf.continuous hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    have i2 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ g₁ (u₀, z) (0, e (d + 2)))
      hf.continuous hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    rw [integral_add (i0.sub' i1) i2, integral_sub i0 i1]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero] at h
    linarith
  rw [hbox.extDeriv_apply (mk_mem_prod hu hz)]
  exact hR

/-- The bidegree `(2,1)` of the derivative vanishes. -/
theorem IsReadingBox.extDeriv_secondOne (hu : extChartAt (𝓡 3) x₀ x₀ ∈ A)
    (hz : extChartAt (𝓡 3) c c ∈ O) (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    _root_.extDeriv (kernelReading L s t x₀ c) (extChartAt (𝓡 3) x₀ x₀, extChartAt (𝓡 3) c c)
      ![(x, 0), (y, 0), (0, EuclideanSpace.single i 1)] ξ ζ = 0 := by
  set u₀ := extChartAt (𝓡 3) x₀ x₀
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let gx := kernelCoefficient L s t x₀ c ξ ζ (x, (0 : EuclideanSpace ℝ (Fin 3)))
    ((0 : EuclideanSpace ℝ (Fin 3)), e)
  let gy := kernelCoefficient L s t x₀ c ξ ζ (y, (0 : EuclideanSpace ℝ (Fin 3)))
    ((0 : EuclideanSpace ℝ (Fin 3)), e)
  let g₀ := kernelCoefficient L s t x₀ c ξ ζ (x, (0 : EuclideanSpace ℝ (Fin 3)))
    (y, (0 : EuclideanSpace ℝ (Fin 3)))
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => fderiv ℝ gy (u₀, z) (x, 0) -
    fderiv ℝ gx (u₀, z) (y, 0) + fderiv ℝ g₀ (u₀, z) (0, e)
  have hR : R (extChartAt (𝓡 3) c c) = 0 := by
    refine eq_zero_of_forall_test (μ := volume) hbox.open_right
      (((hbox.continuousOn_fderiv ξ ζ _ _ hu _).sub
      (hbox.continuousOn_fderiv ξ ζ _ _ hu _)).add (hbox.continuousOn_fderiv ξ ζ _ _ hu _))
      (fun f C hf hC hCO hfC => ?_) hz
    obtain ⟨J, hJ, hh⟩ := hbox.homotopy_eq hL hsolve (k := 1)
      (θ := fun z => f z • coordWedge ![coordinate (i + 1), coordinate (i + 2)])
      (hf.smul contDiff_const) hC hCO (fun z hz => by simp [hfC z hz]) hu ξ ζ
    have h := hh ![x, y]
    rw [Fin.sum_univ_two] at h
    have hJ' : ∀ w : EuclideanSpace ℝ (Fin 3), (fun u => J u ![w]) =ᶠ[𝓝 u₀]
        fun u => ∫ z in C, (-f z) *
          kernelCoefficient L s t x₀ c ξ ζ (w, (0 : EuclideanSpace ℝ (Fin 3)))
            ((0 : EuclideanSpace ℝ (Fin 3)), e) (u, z) := by
      intro w
      refine eventually_of_mem (hbox.open_left.mem_nhds hu) fun u huA => ?_
      dsimp only
      rw [hJ u huA]
      refine setIntegral_congr_fun hC.isClosed.measurableSet fun z _ => ?_
      rw [scalarTimes_smul, kernelPairing_coordTwo, map_smul, smul_eq_mul, neg_mul]
      rfl
    rw [show (0 : Fin 2).removeNth ![x, y] = ![y] by funext j; fin_cases j; rfl,
      show (1 : Fin 2).removeNth ![x, y] = ![x] by funext j; fin_cases j; rfl,
      (hJ' y).fderiv_eq, (hJ' x).fderiv_eq,
      (fderiv_integral_mul (μ := volume) (f := fun z => -f z) hbox.open_left hbox.open_right
        hf.continuous.neg hC hCO
        ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) hu _).2,
      (fderiv_integral_mul (μ := volume) (f := fun z => -f z) hbox.open_left hbox.open_right
        hf.continuous.neg hC hCO
        ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) hu _).2] at h
    have hP : ∀ z ∈ C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u₀, z))
        (fun _ => scalarTimes (_root_.extDeriv
          (fun z => f z • coordWedge ![coordinate (i + 1), coordinate (i + 2)]) z) ζ)
        (s x₀) (t ((extChartAt (𝓡 3) c).symm z)) ξ ![x, y] (fun i => EuclideanSpace.single i 1) =
          fderiv ℝ f z e * g₀ (u₀, z) := by
      intro z _
      have h0 : ∀ j, j ≠ i → coordWedge
          (Fin.cons (coordinate j) ![coordinate (i + 1), coordinate (i + 2)]) = 0 := fun j hj => by
        have : j = i + 1 ∨ j = i + 2 :=
          (show ∀ i j : Fin 3, j ≠ i → j = i + 1 ∨ j = i + 2 by decide) i j hj
        rcases this with rfl | rfl
        · exact coordWedge_eq_zero (i := 0) (j := 1) (by decide) rfl
        · exact coordWedge_eq_zero (i := 0) (j := 2) (by decide) rfl
      rw [extDeriv_smul_coordWedge (hf.differentiable (by simp) z),
        Fintype.sum_eq_single i (fun j hj => by rw [h0 j hj, smul_zero]), scalarTimes_smul]
      have hc := coordWedge_cyclic i
      rw [show (Fin.cons (coordinate i) ![coordinate (i + 1), coordinate (i + 2)] :
          Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
        ![coordinate i, coordinate (i + 1), coordinate (i + 2)] from rfl, hc,
        kernelPairing_coordThree, map_smul, smul_eq_mul]
      rfl
    rw [setIntegral_congr_fun hC.isClosed.measurableSet hP,
      hbox.integral_fderiv_mul hf hC hCO hfC ξ ζ _ _ hu] at h
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
    have i0 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ gy (u₀, z) (x, 0)) hf.continuous hC
      hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    have i1 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ gx (u₀, z) (y, 0))
      hf.continuous hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    have i2 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ g₀ (u₀, z) (0, e))
      hf.continuous hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    rw [integral_add (i0.sub' i1) i2, integral_sub i0 i1]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, integral_neg,
      neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  rw [hbox.extDeriv_apply (mk_mem_prod hu hz)]
  exact hR

/-- The bidegree `(3,0)` of the derivative vanishes. -/
theorem IsReadingBox.extDeriv_firstThree (hu : extChartAt (𝓡 3) x₀ x₀ ∈ A)
    (hz : extChartAt (𝓡 3) c c ∈ O) (x y w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    _root_.extDeriv (kernelReading L s t x₀ c) (extChartAt (𝓡 3) x₀ x₀, extChartAt (𝓡 3) c c)
      ![(x, 0), (y, 0), (w, 0)] ξ ζ = 0 := by
  set u₀ := extChartAt (𝓡 3) x₀ x₀
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun a b =>
    kernelCoefficient L s t x₀ c ξ ζ (a, (0 : EuclideanSpace ℝ (Fin 3)))
      (b, (0 : EuclideanSpace ℝ (Fin 3)))
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => fderiv ℝ (g y w) (u₀, z) (x, 0) -
    fderiv ℝ (g x w) (u₀, z) (y, 0) + fderiv ℝ (g x y) (u₀, z) (w, 0)
  have hR : R (extChartAt (𝓡 3) c c) = 0 := by
    refine eq_zero_of_forall_test (μ := volume) hbox.open_right
      (((hbox.continuousOn_fderiv ξ ζ _ _ hu _).sub
      (hbox.continuousOn_fderiv ξ ζ _ _ hu _)).add (hbox.continuousOn_fderiv ξ ζ _ _ hu _))
      (fun f C hf hC hCO hfC => ?_) hz
    obtain ⟨J, hJ, hh⟩ := hbox.homotopy_eq hL hsolve (k := 2)
      (θ := fun z => f z • coordWedge coordinate)
      (hf.smul contDiff_const) hC hCO (fun z hz => by simp [hfC z hz]) hu ξ ζ
    have h := hh ![x, y, w]
    rw [Fin.sum_univ_three] at h
    have hJ' : ∀ a b : EuclideanSpace ℝ (Fin 3), (fun u => J u ![a, b]) =ᶠ[𝓝 u₀]
        fun u => ∫ z in C, f z * g a b (u, z) := by
      intro a b
      refine eventually_of_mem (hbox.open_left.mem_nhds hu) fun u huA => ?_
      dsimp only
      rw [hJ u huA]
      refine setIntegral_congr_fun hC.isClosed.measurableSet fun z _ => ?_
      rw [scalarTimes_smul, kernelPairing_coordThree, map_smul, smul_eq_mul]
      rfl
    have hP : ∀ z ∈ C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u₀, z))
        (fun _ => scalarTimes (_root_.extDeriv (fun z => f z • coordWedge coordinate) z) ζ)
        (s x₀) (t ((extChartAt (𝓡 3) c).symm z)) ξ ![x, y, w]
        (fun i => EuclideanSpace.single i 1) = 0 := by
      intro z _
      refine kernelPairing_of_eq_zero ?_ _ _ _ _
      rw [eq_zero_of_three_lt (by norm_num) (_root_.extDeriv _ z)]
      ext v
      simp [scalarTimes_apply]
    rw [show (0 : Fin 3).removeNth ![x, y, w] = ![y, w] by funext j; fin_cases j <;> rfl,
      show (1 : Fin 3).removeNth ![x, y, w] = ![x, w] by funext j; fin_cases j <;> rfl,
      show (2 : Fin 3).removeNth ![x, y, w] = ![x, y] by funext j; fin_cases j <;> rfl,
      (hJ' y w).fderiv_eq, (hJ' x w).fderiv_eq, (hJ' x y).fderiv_eq,
      (fderiv_integral_mul (μ := volume) hbox.open_left hbox.open_right hf.continuous hC hCO
        ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) hu _).2,
      (fderiv_integral_mul (μ := volume) hbox.open_left hbox.open_right hf.continuous hC hCO
        ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) hu _).2,
      (fderiv_integral_mul (μ := volume) hbox.open_left hbox.open_right hf.continuous hC hCO
        ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) hu _).2,
      setIntegral_congr_fun hC.isClosed.measurableSet hP, integral_zero, add_zero] at h
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
    have i0 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ (g y w) (u₀, z) (x, 0)) hf.continuous
      hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    have i1 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ (g x w) (u₀, z) (y, 0))
      hf.continuous hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    have i2 := integrableOn_test_mul (μ := volume)
      (R := fun z => fderiv ℝ (g x y) (u₀, z) (w, 0))
      hf.continuous hC hCO (hbox.continuousOn_fderiv ξ ζ _ _ hu _)
    rw [integral_add (i0.sub' i1) i2, integral_sub i0 i1]
    simpa [sub_eq_add_neg] using h
  rw [hbox.extDeriv_apply (mk_mem_prod hu hz)]
  exact hR

omit hL hsolve hbox

/-- An alternating three-form on pairs of vectors of three-space is zero when it vanishes in each
bidegree on the standard vectors. -/
theorem eq_zero_of_bidegrees {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 3]→L[ℝ] V)
    (h₀ : D ![(0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1),
      (0, EuclideanSpace.single 2 1)] = 0)
    (h₁ : ∀ (d : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), D ![(x, 0),
      (0, EuclideanSpace.single (d + 1) 1), (0, EuclideanSpace.single (d + 2) 1)] = 0)
    (h₂ : ∀ (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)),
      D ![(x, 0), (y, 0), (0, EuclideanSpace.single i 1)] = 0)
    (h₃ : ∀ x y w : EuclideanSpace ℝ (Fin 3), D ![(x, 0), (y, 0), (w, 0)] = 0) : D = 0 := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hperm : ∀ (v : Fin 3 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (σ : Equiv.Perm (Fin 3)), D v = 0 → D (v ∘ σ) = 0 := fun v σ hv => by
    refine (D.toAlternatingMap.map_perm v σ).trans ?_
    rw [show D.toAlternatingMap v = 0 from hv, smul_zero]
  have h01 : ∀ x a c, a ≠ c →
      D ![(x, 0), (0, EuclideanSpace.single a 1), (0, EuclideanSpace.single c 1)] = 0 := by
    intro x a c hac
    have e3 : ∀ a : Fin 3, a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by decide
    rcases (show ∀ a c : Fin 3, a ≠ c → c = a + 1 ∨ a = c + 1 by decide) a c hac with rfl | rfl
    · have h := h₁ (a + 2) x
      rwa [(e3 a).1, (e3 a).2] at h
    · have h := h₁ (c + 2) x
      rw [(e3 c).1, (e3 c).2] at h
      refine Eq.trans ?_ (hperm _ (Equiv.swap (1 : Fin 3) 2) h)
      congr 1
      funext j
      fin_cases j <;> rfl
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((b.prod b).ext_alternating fun a ha => ?_)
  show D (fun i => b.prod b (a i)) = 0
  have hl : ∀ i, b.prod b (Sum.inl i) = (EuclideanSpace.single i 1, 0) := fun i => by
    ext <;> simp [b]
  have hr : ∀ i, b.prod b (Sum.inr i) = (0, EuclideanSpace.single i 1) := fun i => by
    ext <;> simp [b]
  have hv : ∀ (v : Fin 3 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (σ : Equiv.Perm (Fin 3)), D (v ∘ σ) = 0 → D v = 0 := fun v σ h => by
    have := hperm _ σ⁻¹ h
    rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
      Function.comp_id] at this
  have hne : ∀ i j : Fin 3, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
  rw [show (fun i => b.prod b (a i)) = ![b.prod b (a 0), b.prod b (a 1), b.prod b (a 2)] by
    funext i; fin_cases i <;> rfl]
  rcases h0 : a 0 with i | i <;> rcases h1 : a 1 with j | j <;> rcases h2 : a 2 with l | l <;>
    simp only [hl, hr]
  · exact h₃ _ _ _
  · exact h₂ _ _ _
  · refine hv _ (Equiv.swap (1 : Fin 3) 2) (Eq.trans ?_ (h₂ j (EuclideanSpace.single i 1)
      (EuclideanSpace.single l 1)))
    congr 1
    funext m
    fin_cases m <;> rfl
  · exact h01 _ j l fun e => hne 1 2 (by decide) (by rw [h1, h2, e])
  · refine hv _ (finRotate 3) (Eq.trans ?_ (h₂ i (EuclideanSpace.single j 1)
      (EuclideanSpace.single l 1)))
    congr 1
    funext m
    fin_cases m <;> rfl
  · refine hv _ (finRotate 3) (Eq.trans ?_ (h01 (EuclideanSpace.single j 1) l i
      fun e => hne 2 0 (by decide) (by rw [h2, h0, e])))
    congr 1
    funext m
    fin_cases m <;> rfl
  · refine hv _ (finRotate 3 * finRotate 3) (Eq.trans ?_ (h01 (EuclideanSpace.single l 1) i j
      fun e => hne 0 1 (by decide) (by rw [h0, h1, e])))
    congr 1
    funext m
    fin_cases m <;> rfl
  · obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), ∀ m, ![i, j, l] m = σ m := by
      refine ⟨Equiv.ofBijective ![i, j, l] (Finite.injective_iff_bijective.1 fun p q hpq => ha ?_),
        fun m => rfl⟩
      have hs : ∀ m, a m = Sum.inr (![i, j, l] m) := fun m => by
        fin_cases m <;> [exact h0; exact h1; exact h2]
      rw [hs p, hs q, hpq]
    refine Eq.trans ?_ (hperm _ σ h₀)
    congr 1
    funext m
    have hstd : ∀ r : Fin 3, (![((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 (1 : ℝ)),
        (0, EuclideanSpace.single 1 1), (0, EuclideanSpace.single 2 1)] :
          Fin 3 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) r =
        (0, EuclideanSpace.single r 1) := fun r => by fin_cases r <;> rfl
    rw [Function.comp_apply, hstd, ← hσ m]
    fin_cases m <;> rfl

/-- **A propagator kernel is closed off the diagonal.** -/
theorem extDeriv_kernelSectionForm_eq_zero (hL : IsPropagatorKernel Θ g o B L)
    (hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    {U W : Set M} {s t : M → P.E} (hs : IsParallelSection Θ U s)
    (ht : IsParallelSection Θ W t) {z : M × M} (hx : z.1 ∈ U) (hc : z.2 ∈ W) (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      (kernelSectionForm L s t) z = 0 := by
  obtain ⟨x₀, c⟩ := z
  obtain ⟨A, O, σ, hbox, hu, hz⟩ := exists_isReadingBox hL hs ht hx hc hne
  show extDerivWithin (kernelReading L s t x₀ c) (range ((𝓡 3).prod (𝓡 3)))
    (extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, c) (x₀, c)) = 0
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ,
    show extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, c) (x₀, c) =
      (extChartAt (𝓡 3) x₀ x₀, extChartAt (𝓡 3) c c) by rw [extChartAt_prod]; rfl]
  refine eq_zero_of_bidegrees _ ?_ (fun d x => ?_) (fun i x y => ?_) fun x y w => ?_ <;>
    refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_
  · exact hbox.extDeriv_secondThree hL hsolve hu hz ξ ζ
  · exact hbox.extDeriv_secondTwo hL hsolve hu hz d x ξ ζ
  · exact hbox.extDeriv_secondOne hL hsolve hu hz i x y ξ ζ
  · exact hbox.extDeriv_firstThree hL hsolve hu hz x y w ξ ζ

end Gauge.AxelrodSinger

end
