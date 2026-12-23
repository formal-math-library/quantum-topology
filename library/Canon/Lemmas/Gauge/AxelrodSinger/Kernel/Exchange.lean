/-
A propagator kernel changes sign when its two points are exchanged.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.AdjointPairing
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BlockValues
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ReadingBox
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold3.KKT.Anomaly.OnePointIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The exchange of the two points of a propagator kernel

As `d* Δ⁻¹` is self-adjoint up to sign for the integral pairing, the coefficients of the kernel at
two distinct points and at the same points in the other order, tested against forms supported
in charts around them, agree up to sign.  Hence a propagator kernel changes sign under the
exchange of its points.

## Main results

* `Gauge.AxelrodSinger.kernel_swap_eq_neg`.
-/

open MulOpposite MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.AxelrodSinger

/-- The volume form on the standard vectors. -/
theorem coordWedge_coordinate_single :
    coordWedge coordinate (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) = 1 := by
  rw [coordWedge_apply, Matrix.det_fin_three]
  simp [coordinate_apply]

/-- A coordinate on a standard vector. -/
theorem coordWedge_one_single (d m : Fin 3) :
    coordWedge ![coordinate d] ![EuclideanSpace.single m (1 : ℝ)] = if d = m then 1 else 0 := by
  simp [coordWedge_apply, coordinate_apply]

/-- The product of two coordinates on two standard vectors. -/
theorem coordWedge_two_single (i m : Fin 3) :
    coordWedge ![coordinate (i + 1), coordinate (i + 2)]
        ![EuclideanSpace.single (m + 1) (1 : ℝ), EuclideanSpace.single (m + 2) 1] =
      if i = m then 1 else 0 := by
  fin_cases i <;> fin_cases m <;>
    simp [coordWedge_apply, Matrix.det_fin_two, coordinate_apply]

/-- A test function integrated after the integral of another against a function of two variables
is the same in the other order. -/
theorem integral_mul_integral_swap {f h : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f)
    (hh : Continuous h) {C C' : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hC' : IsCompact C') {G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : ContinuousOn G (C ×ˢ C')) :
    ∫ u in C', h u * ∫ z in C, f z * G (z, u) = ∫ z in C, f z * ∫ u in C', h u * G (z, u) := by
  have hi : IntegrableOn (fun w => f w.1 * h w.2 * G w) (C ×ˢ C') (volume.prod volume) :=
    ((((hf.comp continuous_fst).mul (hh.comp continuous_snd)).continuousOn).mul
      hG).integrableOn_compact (hC.prod hC')
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  simp only [← integral_const_mul]
  refine Eq.trans ?_ ((integral_integral_swap
    (f := fun z u => f z * h u * G (z, u)) hi).symm.trans ?_)
  · exact setIntegral_congr_fun hC'.isClosed.measurableSet fun u _ =>
      setIntegral_congr_fun hC.isClosed.measurableSet fun z _ => by ring
  · exact setIntegral_congr_fun hC.isClosed.measurableSet fun z _ =>
      setIntegral_congr_fun hC'.isClosed.measurableSet fun u _ => by ring

/-- Functions of two variables in opposite orders whose integrals against pairs of test functions
add up to zero add up to zero. -/
theorem add_eq_zero_of_forall_test {A O : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsOpen A)
    (hO : IsOpen O) {G G' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : ContDiffOn ℝ 1 G (A ×ˢ O)) (hG' : ContDiffOn ℝ 1 G' (O ×ˢ A))
    (h : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (C : Set (EuclideanSpace ℝ (Fin 3)))
      (h : EuclideanSpace ℝ (Fin 3) → ℝ) (C' : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ f → IsCompact C → C ⊆ O → (∀ z ∉ C, f z = 0) →
      ContDiff ℝ ∞ h → IsCompact C' → C' ⊆ A → (∀ u ∉ C', h u = 0) →
      (∫ u in C', h u * ∫ z in C, f z * G (u, z)) +
        ∫ z in C, f z * ∫ u in C', h u * G' (z, u) = 0)
    {u z : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ A) (hz : z ∈ O) : G (u, z) + G' (z, u) = 0 := by
  have hsw : ContDiffOn ℝ 1 (fun w => G' (w.2, w.1)) (A ×ˢ O) :=
    hG'.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun w hw => ⟨hw.2, hw.1⟩
  have hsec : ∀ u ∈ A,
      MapsTo (fun z : EuclideanSpace ℝ (Fin 3) => (u, z)) O (A ×ˢ O) := fun u hu z hz => ⟨hu, hz⟩
  refine eq_zero_of_forall_test (μ := volume) hO (R := fun z => G (u, z) + G' (z, u))
    ((hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (hsec u hu)).add
      (hsw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (hsec u hu)))
    (fun f C hf hC hCO hf0 => ?_) hz
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => ∫ z in C, f z * G (u, z)
  let F' : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => ∫ z in C, f z * G' (z, u)
  have hF : ContinuousOn F A := fun u hu =>
    (fderiv_integral_mul (μ := volume) hA hO hf.continuous hC hCO hG hu
      0).1.continuousAt.continuousWithinAt
  have hF' : ContinuousOn F' A := fun u hu =>
    (fderiv_integral_mul (μ := volume) hA hO hf.continuous hC hCO hsw hu
      0).1.continuousAt.continuousWithinAt
  have hsum : F u + F' u = 0 := by
    refine eq_zero_of_forall_test (μ := volume) hA (R := fun u => F u + F' u) (hF.add hF')
      (fun k C' hk hC' hC'A hk0 => ?_) hu
    simp only [mul_add]
    rw [integral_add (integrableOn_test_mul hk.continuous hC' hC'A hF)
      (integrableOn_test_mul hk.continuous hC' hC'A hF'), integral_mul_integral_swap hf.continuous
        hk.continuous hC hC' (hG'.continuousOn.mono (prod_mono hCO hC'A))]
    exact h f C k C' hf hC hCO hf0 hk hC' hC'A hk0
  have hi : ∀ {R : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ},
      ContDiffOn ℝ 1 R (A ×ˢ O) → IntegrableOn (fun z => f z * R (u, z)) C := fun hR =>
    integrableOn_test_mul hf.continuous hC hCO
      (hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (hsec u hu))
  simp only [mul_add]
  rw [integral_add (hi hG) (hi hsw)]
  exact hsum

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

variable {U W : Set M} {s t : M → P.E} {x₀ c : M} {A O : Set (EuclideanSpace ℝ (Fin 3))}
  {σ σ' : ℝ}

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- Smaller open sets of coordinates form a reading box. -/
theorem IsReadingBox.mono (hbox : IsReadingBox Θ o L U W s t x₀ c A O σ)
    {A' O' : Set (EuclideanSpace ℝ (Fin 3))} (hA' : IsOpen A') (hO' : IsOpen O') (hA : A' ⊆ A)
    (hO : O' ⊆ O) : IsReadingBox Θ o L U W s t x₀ c A' O' σ :=
  ⟨hbox.section_left, hbox.section_right, hA', hO', hA.trans hbox.subset_left,
    hO.trans hbox.subset_right, fun u hu z hz => hbox.ne u (hA hu) z (hO hz),
    hbox.smooth.mono (prod_mono hA hO), fun z hz => hbox.sign z (hO hz), hbox.sign_ne⟩

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The integral of a smooth three-form supported in a box in the chart there. -/
theorem IsReadingBox.integral_eq (hbox : IsReadingBox Θ o L U W s t x₀ c A O σ)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCO : C ⊆ O)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (hβ0 : ∀ x ∉ (extChartAt (𝓡 3) c).symm '' C, β x = 0) :
    Manifold.integral (𝓡 3) o β = σ * ∫ z in C,
      Manifold.formInChartB (𝓡 3) c β z fun i => EuclideanSpace.single i 1 := by
  have hCt : C ⊆ (extChartAt (𝓡 3) c).target := fun z hz => (hbox.subset_right (hCO hz)).1
  refine (integral_eq_mul_of_supported
    (Manifold3.KKT.isIntegralOverConfigurations_onePoint o hβ.continuousInCharts)
    (K := (extChartAt (𝓡 3) c).symm '' C)
    ((hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)).isClosed)
    (by rintro x ⟨z, hz, rfl⟩; exact (extChartAt (𝓡 3) c).map_target (hCt hz))
    (fun y u hy => by rw [hβ0 _ hy]; rfl)
    (σ := σ) (by rintro x ⟨z, hz, rfl⟩; exact hbox.sign z (hCO hz))).trans ?_
  refine congrArg (σ * ·) ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_extChartAt_target c).measurableSet hCt fun z hz => ?_]
  · rfl
  · show β ((extChartAt (𝓡 3) c).symm z) _ = 0
    rw [hβ0 _ ?_]
    · rfl
    · rintro ⟨z', hz', he⟩
      exact hz.2
        ((extChartAt (𝓡 3) c).symm.injOn (by simpa using hCt hz') (by simpa using hz.1) he ▸ hz')

omit [T2Space G] [CompactSpace G] in
/-- A solution of the Laplace equation for a form supported in a box: the form, its reading and
the reading of the codifferential of the solution. -/
theorem IsReadingBox.exists_solution (hbox : IsReadingBox Θ o L U W s t x₀ c A O σ)
    (hL : IsPropagatorKernel Θ g o B L)
    (hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    {k : ℕ} {θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : ContDiff ℝ ∞ θ) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCO : C ⊆ O)
    (hθ0 : ∀ z ∉ C, θ z = 0) (ζ : E) :
    ∃ φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E,
      IsAdjointForm Θ φ ∧ IsAdjointForm Θ ψ ∧ IsTwistedLaplacian Θ g o φ ψ ∧
      (∀ p, P.proj p ∉ (extChartAt (𝓡 3) c).symm '' C → ψ p = 0) ∧
      (∀ z ∈ C, Manifold.formInChartB (𝓡 3) c (sectionForm ψ t) z = scalarTimes (θ z) ζ) ∧
      ∀ u ∈ A, ∀ (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)),
        B (Manifold.formInChartB (𝓡 3) x₀ (sectionForm (twistedCodiff g o Θ φ) s) u v) ξ =
          σ * ∫ z in C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u, z))
            (fun _ => scalarTimes (θ z) ζ) (s ((extChartAt (𝓡 3) x₀).symm u))
            (t ((extChartAt (𝓡 3) c).symm z)) ξ v fun i => EuclideanSpace.single i 1 := by
  have ht := hbox.section_right
  have hCt : C ⊆ (extChartAt (𝓡 3) c).target := fun z hz => (hbox.subset_right (hCO hz)).1
  have hCW : (extChartAt (𝓡 3) c).symm '' C ⊆ W := by
    rintro x ⟨z, hz, rfl⟩
    exact (hbox.subset_right (hCO hz)).2
  have hψ := isAdjointForm_chartExtension ζ ht hθ hC hCt hCW hθ0
  obtain ⟨φ, hφ, hΔ⟩ := hsolve _ hψ
  have h0 : ∀ p, P.proj p ∉ (extChartAt (𝓡 3) c).symm '' C → chartExtension I W t c θ ζ p = 0 :=
    fun p hp => chartExtension_eq_zero ζ ht hθ0 hp
  have hread : ∀ z ∈ C, Manifold.formInChartB (𝓡 3) c
      (sectionForm (chartExtension I W t c θ ζ) t) z = scalarTimes (θ z) ζ := fun z hz => by
    refine ContinuousAlternatingMap.ext fun w => ?_
    refine (chartExtension_apply ζ ht (hCW ⟨z, hz, rfl⟩)
      ((extChartAt (𝓡 3) c).map_target (hCt hz)) _).trans ?_
    exact congrArg (· • ζ) (DFunLike.congr_fun
      (Manifold.LocalCohomology.formInChartB_chartForm c θ (hCt hz)) w)
  refine ⟨φ, _, hφ, hψ, hΔ, h0, hread, fun u hu ξ v => ?_⟩
  exact bilin_formInChartB_twistedCodiff hL hφ hψ hΔ s ht hC hCt hCW h0
    (σ := σ) (by rintro x ⟨z, hz, rfl⟩; exact hbox.sign z (hCO hz))
    (χ := fun z => scalarTimes (θ z) ζ) hread (hbox.subset_left hu).1 ξ v

section Box

variable (hbox : IsReadingBox Θ o L U W s t x₀ c A O σ)
  (hbox' : IsReadingBox Θ o L W U t s c x₀ O A σ') (hL : IsPropagatorKernel Θ g o B L)
  (hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
    IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)

include hbox hbox' hL hsolve

/-- The components of bidegree `(0,2)` in one order and `(2,0)` in the other cancel. -/
theorem IsReadingBox.coefficient_add_swap_eq_zero {u z : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ A)
    (hz : z ∈ O) (d : Fin 3) (ξ ζ : E) :
    kernelCoefficient L s t x₀ c ξ ζ
        ((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single (d + 1) 1)
        ((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single (d + 2) 1) (u, z) +
      kernelCoefficient L t s c x₀ ζ ξ
        (EuclideanSpace.single (d + 1) 1, (0 : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single (d + 2) 1, (0 : EuclideanSpace ℝ (Fin 3))) (z, u) = 0 := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  set K := kernelCoefficient L s t x₀ c ξ ζ ((0 : EuclideanSpace ℝ (Fin 3)), e (d + 1))
    ((0 : EuclideanSpace ℝ (Fin 3)), e (d + 2))
  set K' := kernelCoefficient L t s c x₀ ζ ξ (e (d + 1), (0 : EuclideanSpace ℝ (Fin 3)))
    (e (d + 2), (0 : EuclideanSpace ℝ (Fin 3)))
  refine add_eq_zero_of_forall_test hbox.open_left hbox.open_right (G := K) (G' := K')
    ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) ((hbox'.contDiffOn ζ ξ _ _).of_le (by simp))
    (fun f C h C' hf hC hCO hf0 hh hC' hC'A hh0 => ?_) hu hz
  obtain ⟨φ, α, hφ, hα, hΔ, hα0, hαr, hφr⟩ := hbox.exists_solution hL hsolve
    (θ := fun z => f z • coordWedge ![coordinate d]) (hf.smul contDiff_const) hC hCO
    (fun z hz => by simp [hf0 z hz]) ζ
  obtain ⟨χ, β, hχ, hβ, hΔ', hβ0, hβr, hχr⟩ := hbox'.exists_solution hL hsolve
    (θ := fun u => h u • coordWedge coordinate) (hh.smul contDiff_const) hC' hC'A
    (fun u hu => by simp [hh0 u hu]) ξ
  have hB := hL.1.2.2
  have hsy : ∀ x y, B x y = B y x := fun x y => hL.1.1.eq x y
  have hlhs : Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ) β) =
      σ' * (σ * ∫ u in C', h u * ∫ z in C, f z * K (u, z)) := by
    refine (hbox'.integral_eq hC' hC'A
      (isSmoothForm_adjointPairing hB (isAdjointForm_twistedCodiff g o hφ) hβ) fun x hx => ?_).trans
        (congrArg (σ' * ·) ?_)
    · show pairAt B _ (β (Function.surjInv P.surjective_proj x)) = 0
      rw [hβ0 _ (by rwa [Function.surjInv_eq P.surjective_proj x])]
      exact pairAt_zero_right B _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hC'.isClosed.measurableSet fun u hu' => ?_
    rw [formInChartB_adjointPairing hB (isAdjointForm_twistedCodiff g o hφ).1 hβ.1
      (hbox.section_left.2.2 _ (hbox.subset_left (hC'A hu')).2).1, hβr u hu']
    refine (pairAt_zero_three B _ _ _).trans ?_
    rw [scalarTimes_apply, map_smul, ContinuousAlternatingMap.smul_apply,
      coordWedge_coordinate_single, smul_eq_mul, smul_eq_mul, mul_one, hφr u (hC'A hu') ξ ![],
      ← mul_left_comm σ]
    refine congrArg (σ * ·) (congrArg (h u * ·) ?_)
    refine setIntegral_congr_fun hC.isClosed.measurableSet fun z _ => ?_
    rw [scalarTimes_smul, kernelPairing_coordOne, map_smul, smul_eq_mul]
    rfl
  have hrhs : Manifold.integral (𝓡 3) o (adjointPairing B α (twistedCodiff g o Θ χ)) =
      σ * (σ' * ∫ z in C, f z * ∫ u in C', h u * K' (z, u)) := by
    refine (hbox.integral_eq hC hCO
      (isSmoothForm_adjointPairing hB hα (isAdjointForm_twistedCodiff g o hχ)) fun x hx => ?_).trans
        (congrArg (σ * ·) ?_)
    · show pairAt B (α (Function.surjInv P.surjective_proj x)) _ = 0
      rw [hα0 _ (by rwa [Function.surjInv_eq P.surjective_proj x])]
      exact pairAt_zero_left B _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hC.isClosed.measurableSet fun z hz' => ?_
    rw [formInChartB_adjointPairing hB hα.1 (isAdjointForm_twistedCodiff g o hχ).1
      (hbox.section_right.2.2 _ (hbox.subset_right (hCO hz')).2).1, hαr z hz']
    refine (pairAt_one_two B _ _ _).trans ?_
    have hval : ∀ m : Fin 3, B (scalarTimes (f z • coordWedge ![coordinate d]) ζ ![e m])
        (Manifold.formInChartB (𝓡 3) c (sectionForm (twistedCodiff g o Θ χ) t) z
          ![e (m + 1), e (m + 2)]) = if d = m then f z * (σ' * ∫ u in C', h u * K' (z, u))
            else 0 := by
      intro m
      rw [scalarTimes_apply, map_smul, LinearMap.smul_apply, ContinuousAlternatingMap.smul_apply,
        coordWedge_one_single, smul_eq_mul, smul_eq_mul]
      split_ifs with hm
      · subst hm
        rw [mul_one, hsy, hχr z (hCO hz') ζ]
        refine congrArg (f z * ·) (congrArg (σ' * ·) ?_)
        refine setIntegral_congr_fun hC'.isClosed.measurableSet fun u _ => ?_
        rw [scalarTimes_smul, kernelPairing_coordThree, map_smul, smul_eq_mul]
        rfl
      · ring
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hval 0) (hval 1)) (hval 2)).trans ?_
    fin_cases d <;> simp [mul_left_comm]
  have key := integral_adjointPairing_propagator_zero hB hφ hχ hΔ hΔ'
  rw [show Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ) β) = _ from hlhs,
    show Manifold.integral (𝓡 3) o (adjointPairing B α (twistedCodiff g o Θ χ)) = _ from hrhs]
    at key
  refine (mul_eq_zero.1 (?_ : σ * σ' * _ = 0)).resolve_left
    (mul_ne_zero hbox.sign_ne hbox'.sign_ne)
  linear_combination key

/-- The components of bidegree `(1,1)` in the two orders agree. -/
theorem IsReadingBox.coefficient_mixed_eq_swap {u z : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ A)
    (hz : z ∈ O) (i j : Fin 3) (ξ ζ : E) :
    kernelCoefficient L s t x₀ c ξ ζ
        (EuclideanSpace.single j 1, (0 : EuclideanSpace ℝ (Fin 3)))
        ((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single i 1) (u, z) =
      kernelCoefficient L t s c x₀ ζ ξ
        (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin 3)))
        ((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single j 1) (z, u) := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  set K := kernelCoefficient L s t x₀ c ξ ζ (e j, (0 : EuclideanSpace ℝ (Fin 3)))
    ((0 : EuclideanSpace ℝ (Fin 3)), e i)
  set K' := kernelCoefficient L t s c x₀ ζ ξ (e i, (0 : EuclideanSpace ℝ (Fin 3)))
    ((0 : EuclideanSpace ℝ (Fin 3)), e j)
  refine eq_of_add_neg_eq_zero
    (add_eq_zero_of_forall_test hbox.open_left hbox.open_right (G := K) (G' := fun w => -K' w)
    ((hbox.contDiffOn ξ ζ _ _).of_le (by simp)) ((hbox'.contDiffOn ζ ξ _ _).of_le (by simp)).neg
    (fun f C h C' hf hC hCO hf0 hh hC' hC'A hh0 => ?_) hu hz)
  obtain ⟨φ, α, hφ, hα, hΔ, hα0, hαr, hφr⟩ := hbox.exists_solution hL hsolve
    (θ := fun z => f z • coordWedge ![coordinate (i + 1), coordinate (i + 2)])
    (hf.smul contDiff_const) hC hCO (fun z hz => by simp [hf0 z hz]) ζ
  obtain ⟨χ, β, hχ, hβ, hΔ', hβ0, hβr, hχr⟩ := hbox'.exists_solution hL hsolve
    (θ := fun u => h u • coordWedge ![coordinate (j + 1), coordinate (j + 2)])
    (hh.smul contDiff_const) hC' hC'A (fun u hu => by simp [hh0 u hu]) ξ
  have hB := hL.1.2.2
  have hside : ∀ {U W : Set M} {s t : M → P.E} {x₀ c : M}
      {A O : Set (EuclideanSpace ℝ (Fin 3))} {σ σ' : ℝ}
      (hbox' : IsReadingBox Θ o L W U t s c x₀ O A σ')
      (hU : ∀ u ∈ A, P.proj (s ((extChartAt (𝓡 3) x₀).symm u)) = (extChartAt (𝓡 3) x₀).symm u)
      {f h : EuclideanSpace ℝ (Fin 3) → ℝ} {C C' : Set (EuclideanSpace ℝ (Fin 3))}
      (hC : IsCompact C) (hC' : IsCompact C') (hC'A : C' ⊆ A) (i j : Fin 3) (ξ ζ : E)
      {a : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E} (ha : IsAdjointForm Θ a)
      {β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (1 + 1)]→L[ℝ] E} (hβ : IsAdjointForm Θ β)
      (hβ0 : ∀ p, P.proj p ∉ (extChartAt (𝓡 3) x₀).symm '' C' → β p = 0)
      (hβr : ∀ u ∈ C', Manifold.formInChartB (𝓡 3) x₀ (sectionForm β s) u =
        scalarTimes (h u • coordWedge ![coordinate (j + 1), coordinate (j + 2)]) ξ)
      (har : ∀ u ∈ A, ∀ v : Fin 1 → EuclideanSpace ℝ (Fin 3),
        B (Manifold.formInChartB (𝓡 3) x₀ (sectionForm a s) u v) ξ =
          σ * ∫ z in C, kernelPairing (fun _ _ => kernelReading L s t x₀ c (u, z))
            (fun _ => scalarTimes (f z • coordWedge ![coordinate (i + 1), coordinate (i + 2)]) ζ)
            (s ((extChartAt (𝓡 3) x₀).symm u)) (t ((extChartAt (𝓡 3) c).symm z)) ξ v
            fun m => EuclideanSpace.single m 1),
      Manifold.integral (𝓡 3) o (adjointPairing B a β) =
        -(σ' * (σ * ∫ u in C', h u * ∫ z in C, f z * kernelCoefficient L s t x₀ c ξ ζ
          (e j, (0 : EuclideanSpace ℝ (Fin 3))) ((0 : EuclideanSpace ℝ (Fin 3)), e i) (u, z))) := by
    intro U W s t x₀ c A O σ σ' hbox' hU f h C C' hC hC' hC'A i j ξ ζ a ha β hβ hβ0 hβr har
    refine (hbox'.integral_eq hC' hC'A (isSmoothForm_adjointPairing hB ha hβ) fun x hx => ?_).trans
        ?_
    · show pairAt B _ (β (Function.surjInv P.surjective_proj x)) = 0
      rw [hβ0 _ (by rwa [Function.surjInv_eq P.surjective_proj x])]
      exact pairAt_zero_right B _
    rw [← mul_neg, ← mul_neg, ← integral_neg, ← integral_const_mul σ]
    refine congrArg (σ' * ·) (setIntegral_congr_fun hC'.isClosed.measurableSet fun u hu' => ?_)
    rw [formInChartB_adjointPairing hB ha.1 hβ.1 (hU u (hC'A hu')), hβr u hu']
    refine (pairAt_one_two B _ _ _).trans ?_
    have hval : ∀ m : Fin 3, B (Manifold.formInChartB (𝓡 3) x₀ (sectionForm a s) u ![e m])
        (scalarTimes (h u • coordWedge ![coordinate (j + 1), coordinate (j + 2)]) ξ
          ![e (m + 1), e (m + 2)]) = if j = m then σ * -(h u * ∫ z in C, f z *
            kernelCoefficient L s t x₀ c ξ ζ (e j, (0 : EuclideanSpace ℝ (Fin 3)))
              ((0 : EuclideanSpace ℝ (Fin 3)), e i) (u, z)) else 0 := by
      intro m
      rw [scalarTimes_apply, map_smul, ContinuousAlternatingMap.smul_apply,
        coordWedge_two_single, smul_eq_mul, smul_eq_mul]
      split_ifs with hm
      · subst hm
        rw [mul_one, har u (hC'A hu'), ← mul_neg, ← mul_left_comm σ, ← integral_neg]
        refine congrArg (σ * ·) (congrArg (h u * ·) ?_)
        refine setIntegral_congr_fun hC.isClosed.measurableSet fun z _ => ?_
        rw [scalarTimes_smul, kernelPairing_coordTwo, map_smul, smul_eq_mul]
        rfl
      · ring
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hval 0) (hval 1)) (hval 2)).trans ?_
    fin_cases j <;> simp
  have key := integral_adjointPairing_propagator_one hB hL.1.1 hφ hχ hΔ hΔ'
  rw [show Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ) β) = _ from
      hside hbox' (fun u hu => (hbox.section_left.2.2 _ (hbox.subset_left hu).2).1) hC hC' hC'A i j
        ξ ζ (isAdjointForm_twistedCodiff g o hφ) hβ hβ0 hβr fun u hu => hφr u hu ξ,
    show Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ χ) α) = _ from
      hside hbox (fun z hz => (hbox.section_right.2.2 _ (hbox.subset_right hz).2).1) hC' hC hCO j i
        ζ ξ (isAdjointForm_twistedCodiff g o hχ) hα hα0 hαr fun z hz => hχr z hz ζ] at key
  simp only [mul_neg, integral_neg]
  refine (mul_eq_zero.1 (?_ : σ * σ' * _ = 0)).resolve_left
    (mul_ne_zero hbox.sign_ne hbox'.sign_ne)
  linear_combination -key

end Box

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [ChartedSpace H G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [ChartedSpace H' P.E] [IsManifold I' ∞ P.E] in
/-- A coefficient at the centres of the charts is a value of the kernel. -/
theorem kernelCoefficient_center (s t : M → P.E) (x₀ c : M) (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    kernelCoefficient L s t x₀ c ξ ζ a b (extChartAt (𝓡 3) x₀ x₀, extChartAt (𝓡 3) c c) =
      L (s x₀) (t c) ![a, b] ξ ζ := by
  have h := Manifold.formInChart_extChartAt_self (I := (𝓡 3).prod (𝓡 3))
    (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) (kernelSectionForm L s t) (x₀, c)
  rw [extChartAt_prod] at h
  exact congrArg (fun l : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ) => l ![a, b] ξ ζ) h

/-- The values at standard vectors of both points, as the coefficients above give them. -/
theorem kernel_swap_values (hL : IsPropagatorKernel Θ g o B L)
    (hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    {p q : P.E} (h : P.proj p ≠ P.proj q) (ξ ζ : E) (i j : Fin 3) :
    L p q ![(0, EuclideanSpace.single (i + 1) 1), (0, EuclideanSpace.single (i + 2) 1)] ξ ζ +
        L q p ![(EuclideanSpace.single (i + 1) 1, 0), (EuclideanSpace.single (i + 2) 1, 0)] ζ ξ = 0
      ∧ L p q ![(EuclideanSpace.single j 1, 0), (0, EuclideanSpace.single i 1)] ξ ζ =
        L q p ![(EuclideanSpace.single i 1, 0), (0, EuclideanSpace.single j 1)] ζ ξ := by
  obtain ⟨U, s, -, hxU, hs, hsp⟩ := exists_isParallelSection (Θ := Θ) p isOpen_univ trivial
  obtain ⟨W, t, -, hcW, ht, htq⟩ := exists_isParallelSection (Θ := Θ) q isOpen_univ trivial
  obtain ⟨A₁, O₁, σ, hb, hu₁, hz₁⟩ := exists_isReadingBox hL hs ht hxU hcW h
  obtain ⟨O₂, A₂, σ', hb', hz₂, hu₂⟩ := exists_isReadingBox hL ht hs hcW hxU h.symm
  have hA := hb.open_left.inter hb'.open_right
  have hO := hb.open_right.inter hb'.open_left
  have hbox := hb.mono hA hO inter_subset_left inter_subset_left
  have hbox' := hb'.mono hO hA inter_subset_right inter_subset_right
  have h0 := hbox.coefficient_add_swap_eq_zero hbox' hL hsolve ⟨hu₁, hu₂⟩ ⟨hz₁, hz₂⟩ i ξ ζ
  have h1 := hbox.coefficient_mixed_eq_swap hbox' hL hsolve ⟨hu₁, hu₂⟩ ⟨hz₁, hz₂⟩ i j ξ ζ
  rw [kernelCoefficient_center, kernelCoefficient_center, hsp, htq] at h0 h1
  exact ⟨h0, h1⟩

/-- **A propagator kernel changes sign when its two points are exchanged.** -/
theorem kernel_swap_eq_neg (hL : IsPropagatorKernel Θ g o B L)
    (hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    {p q : P.E} (h : P.proj p ≠ P.proj q)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    L q p (fun i => (v i).swap) ζ ξ = -L p q v ξ ζ := by
  set S : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
  let ev : E → E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := fun ξ ζ =>
    (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)
  let D : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
    (ev ξ ζ).compContinuousAlternatingMap (L p q) +
      ((ev ζ ξ).compContinuousAlternatingMap (L q p)).compContinuousLinearMap S
  suffices hD : D = 0 from eq_neg_of_add_eq_zero_right (DFunLike.congr_fun hD v)
  have happ : ∀ a b, D ![a, b] = L p q ![a, b] ξ ζ + L q p ![a.swap, b.swap] ζ ξ := fun a b => by
    show L p q ![a, b] ξ ζ + L q p (⇑S ∘ ![a, b]) ζ ξ = _
    congr 4
    funext m
    fin_cases m <;> rfl
  have hanti : ∀ a b, D ![b, a] = -D ![a, b] := fun a b => by
    have h := D.toAlternatingMap.map_swap ![a, b] (show (0 : Fin 2) ≠ 1 by decide)
    rwa [show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] from
      funext fun m => by fin_cases m <;> rfl] at h
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hl : ∀ i, b.prod b (Sum.inl i) = (EuclideanSpace.single i 1, 0) := fun i => by
    ext <;> simp [b]
  have hr : ∀ i, b.prod b (Sum.inr i) = (0, EuclideanSpace.single i 1) := fun i => by
    ext <;> simp [b]
  have hcases : ∀ a c : Fin 3, a ≠ c → ∃ d : Fin 3,
      a = d + 1 ∧ c = d + 2 ∨ a = d + 2 ∧ c = d + 1 := by decide
  have hmix : ∀ i j : Fin 3,
      D ![(EuclideanSpace.single j 1, 0), (0, EuclideanSpace.single i 1)] = 0 := fun i j => by
    have h1 := (kernel_swap_values hL hsolve h ξ ζ i j).2
    have h2 := ((ev ζ ξ).compContinuousAlternatingMap (L q p)).toAlternatingMap.map_swap
      ![((EuclideanSpace.single i (1 : ℝ)), (0 : EuclideanSpace ℝ (Fin 3))),
        (0, EuclideanSpace.single j 1)] (show (0 : Fin 2) ≠ 1 by decide)
    rw [happ]
    refine (congrArg₂ (· + ·) h1 ?_).trans (add_neg_cancel _)
    refine Eq.trans ?_ h2
    show L q p _ ζ ξ = L q p (![_, _] ∘ Equiv.swap (0 : Fin 2) 1) ζ ξ
    congr 3
    funext m
    fin_cases m <;> rfl
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((b.prod b).ext_alternating fun a ha => ?_)
  show D (fun i => b.prod b (a i)) = 0
  rw [show (fun i => b.prod b (a i)) = ![b.prod b (a 0), b.prod b (a 1)] by
    funext i; fin_cases i <;> rfl]
  have hne : a 0 ≠ a 1 := fun e => absurd (ha e) (by decide)
  rcases h0 : a 0 with i | i <;> rcases h1 : a 1 with j | j <;> simp only [hl, hr]
  · obtain ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      hcases i j fun e => hne (by rw [h0, h1, e])
    on_goal 2 => rw [hanti, neg_eq_zero]
    all_goals
      rw [happ, add_comm]
      exact (kernel_swap_values hL hsolve h.symm ζ ξ d d).1
  · exact hmix j i
  · rw [hanti, hmix i j, neg_zero]
  · obtain ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      hcases i j fun e => hne (by rw [h0, h1, e])
    on_goal 2 => rw [hanti, neg_eq_zero]
    all_goals
      rw [happ]
      exact (kernel_swap_values hL hsolve h ξ ζ d d).1

end Gauge.AxelrodSinger

end
