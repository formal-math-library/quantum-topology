/-
Compact bounds on annihilators from a frame on the whole region of a chart.
-/
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Frame
import Canon.Lemmas.Gauge.NahmPole.Refine.ExtendValue

/-!
# Annihilators over a region

The extensions by zero provide what the bound on a piece asks for: values of the equations given
on the region of a chart extend to elements supported over its core, and pairs of smooth
one-forms with compact support there are read by elements supported in a compact part of it.  So
a frame on the region and a bound on the fields orthogonal to its system give the compact bound.

## Main results

* `KapustinWitten.EdgeSobolev.exists_of_smooth`: the element of a pair of test forms.
* `KapustinWitten.IsLinearisationOn.hasCompactBoundOn_region`: the bound from a frame.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}

omit [T2Space W] [CompleteSpace 𝔸] in
/-- The jet of a smooth one-form is its weak gradient, and its weighted jet with compact support
in a region is square integrable. -/
theorem isWeakGradientOn_jet {c : Fin 𝒰.size} {η : Coord → Fin 4 → 𝔸} (hη : ContDiff ℝ ∞ η)
    (hηs : HasCompactSupport η) (hηU : tsupport η ⊆ 𝒰.region c) (lam : ℝ) :
    MemLp (fun z => weightJet lam (z 3) (jet η z)) 2 (volume.restrict (𝒰.region c)) ∧
      IsWeakGradientOn (𝒰.region c)
        (fun z => (unweight lam (z 3) (weightJet lam (z 3) (jet η z))).1)
        (fun μ z => (unweight lam (z 3) (weightJet lam (z 3) (jet η z))).2 μ) := by
  set R := 𝒰.region c
  have hR : IsOpen R := 𝒰.isOpen_region c
  have hRpos : R ⊆ {z | 0 < z 3} := fun z hz => hz.2
  have hd : Continuous fun z => jet η z := by
    refine hη.continuous.prodMk (continuous_pi fun μ => continuous_pi fun ν => ?_)
    exact ((contDiff_pi.1 hη ν).continuous_fderiv (by simp)).clm_apply continuous_const
  have h0 : ∀ z ∉ tsupport η, jet η z = 0 := fun z hz => by
    have he : η =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hz)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    refine Prod.ext he.eq_of_nhds (funext₂ fun μ ν => ?_)
    have he' : (fun y => η y ν) =ᶠ[𝓝 z] fun _ => (0 : 𝔸) := he.mono fun y hy => by simp [hy]
    show fderiv ℝ (fun y => η y ν) z (Pi.single μ 1) = 0
    rw [he'.fderiv_eq]
    simp
  constructor
  · have hw0 : ∀ z ∉ tsupport η, weightJet lam (z 3) (jet η z) = 0 := fun z hz => by
      rw [h0 z hz]
      simp [weightJet, Prod.ext_iff, funext_iff]
    have hp : ∀ p : ℝ, ∀ z ∈ R, ContinuousAt (fun y : Coord => y 3 ^ p) z := fun p z hz =>
      (continuous_apply 3).continuousAt.rpow_const (Or.inl (ne_of_gt (hRpos hz)))
    refine ((continuous_of_tsupport fun z hz => ?_).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hηs hw0)).restrict R
    have hzR : z ∈ R := hηU (closure_minimal (fun y hy => by
      by_contra h'
      exact hy (hw0 y h')) (isClosed_tsupport η) hz)
    refine ContinuousAt.prodMk ((hp _ z hzR).smul (continuous_fst.continuousAt.comp hd.continuousAt))
      (continuousAt_pi.2 fun μ => continuousAt_pi.2 fun ν => ?_)
    exact ((hp _ z hzR).smul (((continuous_apply ν).comp ((continuous_apply μ).comp
        continuous_snd)).continuousAt.comp hd.continuousAt)).sub
      (((hp _ z hzR).smul (((continuous_apply ν).comp continuous_fst).continuousAt.comp
        hd.continuousAt)).const_smul (if μ = 3 then lam else (0 : ℝ)))
  · refine (IsWeakGradientOn.congr_ae (f' := fun z => (unweight lam (z 3)
      (weightJet lam (z 3) (jet η z))).1) (g' := fun μ z => (unweight lam (z 3)
      (weightJet lam (z 3) (jet η z))).2 μ) (f := η) (g := fun μ z => (jet η z).2 μ) ?_
      (Eventually.of_forall fun z hz => by rw [unweight_weightJet lam (hRpos hz)]; rfl)
      fun μ => Eventually.of_forall fun z hz => by rw [unweight_weightJet lam (hRpos hz)])
    intro χ hχ hχs _ μ
    have he : ∀ z, (jet η z).2 μ = fderiv ℝ η z (Pi.single μ 1) := fun z => by
      funext ν
      show fderiv ℝ (fun y => η y ν) z (Pi.single μ 1) = _
      rw [show (fun y => η y ν) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν) ∘ η from rfl,
        fderiv_comp z (ContinuousLinearMap.differentiableAt _) (hη.differentiable (by simp) z),
        ContinuousLinearMap.fderiv]
      rfl
    simp only [he]
    have := FiniteDimensional.complete ℝ (Fin 4 → 𝔸)
    rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        hη.continuous).integrable_of_hasCompactSupport hηs.smul_left)
      ((hχ.continuous.smul ((hη.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hηs.fderiv_apply ℝ _).smul_left)
      ((hχ.continuous.smul hη.continuous).integrable_of_hasCompactSupport hηs.smul_left)
      (fun z _ => hχ.differentiable (by simp) z) fun z _ => hη.differentiable (by simp) z, neg_neg]

/-- **The element of a pair of test forms.**  Smooth one-forms with compact support in a region
and values in the Lie algebra are read by an element supported over the core. -/
theorem EdgeSobolev.exists_of_smooth (c : Fin 𝒰.size) {η : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η) (hηU : tsupport η ⊆ 𝒰.region c)
    (hηG : ∀ z, η z ∈ fieldValues G) (lam : ℝ) :
    ∃ f : EdgeSobolev 𝒰 lam,
      (∀ d, ∀ᵐ z ∂volume.restrict (𝒰.region d),
        param (𝒰.chart d) z ∉ 𝒰.core c → f.rep d z = 0) ∧
      ∀ᵐ z ∂volume.restrict (𝒰.region c),
        (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2) =
          (jet (fun y => (η y).1) z, jet (fun y => (η y).2) z) := by
  set S : Set W := param (𝒰.chart c) '' tsupport η
  have hS : IsClosed S := (hηs.isCompact.image_of_continuousOn
    (((contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn).mono
      fun z hz => (hηU hz).1.1)).isClosed
  have hSc : S ⊆ 𝒰.core c := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hηU hz).1.2
  have hts : ∀ (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) → Fin 4 → 𝔸), p 0 = 0 →
      tsupport (fun z => p (η z)) ⊆ tsupport η := fun p hp =>
    closure_mono (Function.support_comp_subset hp η)
  obtain ⟨M, -, hM⟩ := EdgeSobolev.exists_extend (𝒰 := 𝒰) (lam := lam) c hS hSc
  obtain ⟨m1, g1⟩ := isWeakGradientOn_jet (contDiff_fst.comp hη) (hηs.comp_left rfl)
    ((hts Prod.fst rfl).trans hηU) lam
  obtain ⟨m2, g2⟩ := isWeakGradientOn_jet (contDiff_snd.comp hη) (hηs.comp_left rfl)
    ((hts Prod.snd rfl).trans hηU) lam
  have hzero : ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∉ S →
      (weightJet lam (z 3) (jet (fun y => (η y).1) z),
        weightJet lam (z 3) (jet (fun y => (η y).2) z)) = 0 := by
    refine Eventually.of_forall fun z hzS => ?_
    have hz : z ∉ tsupport η := fun h => hzS ⟨z, h, rfl⟩
    have he : η =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hz)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hj : ∀ (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) → Fin 4 → 𝔸), p 0 = 0 →
        weightJet lam (z 3) (jet (fun y => p (η y)) z) = 0 := fun p hp => by
      have e2 : ∀ ν μ, fderiv ℝ (fun y => p (η y) ν) z (Pi.single μ 1) = 0 := fun ν μ => by
        have he' : (fun y => p (η y) ν) =ᶠ[𝓝 z] fun _ => (0 : 𝔸) :=
          he.mono fun y hy => by simp [hy, hp]
        rw [he'.fderiv_eq]
        simp
      simp [weightJet, jet, he.eq_of_nhds, hp, e2, Prod.ext_iff, funext_iff]
    exact Prod.ext (hj Prod.fst rfl) (hj Prod.snd rfl)
  obtain ⟨f, hf, hfS, -⟩ := hM (fun z => (weightJet lam (z 3) (jet (fun y => (η y).1) z),
      weightJet lam (z 3) (jet (fun y => (η y).2) z))) (memLp_prod_iff.2 ⟨m1, m2⟩)
    (Eventually.of_forall fun z ν => ⟨Submodule.smul_mem _ _ (hηG z ν).1,
      Submodule.smul_mem _ _ (hηG z ν).2⟩) g1 g2 hzero
  refine ⟨f, fun d => ?_, ?_⟩
  · filter_upwards [hfS d] with z hz hzc using hz fun h => hzc (hSc h)
  · filter_upwards [hf, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzc
    rw [hz]
    exact Prod.ext (unweight_weightJet lam hzc.2 _) (unweight_weightJet lam hzc.2 _)

/-- **The bound from a frame on a region.** -/
theorem IsLinearisationOn.hasCompactBoundOn_region
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {F : Fields P} {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (hT : IsLinearisationOn g F T)
    (A : Submodule ℝ (StrongDual ℝ (EdgeLebesgue 𝒰 (lam - 1)))) [CompleteSpace A]
    (hA : ∀ ℓ ∈ A, ℓ.comp T = 0) (c : Fin 𝒰.size) {B : Type*} [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {M : Coord → B →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hM : ContDiffOn ℝ ∞ M (𝒰.region c))
    (hMG : ∀ z ∈ 𝒰.region c, ∀ x, M z x ∈ fieldValues G)
    {N : Coord → B →L[ℝ] Target 𝔸} {N' : Coord → Target 𝔸 →L[ℝ] B}
    (hNc : ContinuousOn N (𝒰.region c)) (hN'c : ContinuousOn N' (𝒰.region c)) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hNb : ∀ z ∈ 𝒰.region c, ‖N z‖ ≤ C₁ ∧ ‖N' z‖ ≤ C₁)
    (hNG : ∀ z ∈ 𝒰.region c, ∀ x, N z x ∈ equationValues G)
    (hNN' : ∀ z ∈ 𝒰.region c, ∀ v ∈ equationValues G, N z (N' z v) = v)
    {a : Fin 4 → Coord → B →L[ℝ] B} {γ : Fin 4 → Fin 4 → Coord → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (𝒰.region c))
    (hsym : ∀ i j, ∀ x ∈ 𝒰.region c, ∀ p q : B,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * γ i j x * ⟪p, q⟫)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (γ i j) (𝒰.region c))
    (hpos : ∀ x ∈ 𝒰.region c, ∀ p : Fin 4 → B, p ≠ 0 →
      0 < ∑ i, ∑ j, γ i j x * ⟪p i, p j⟫)
    {β : Coord → B →L[ℝ] B} (hβ : ContDiffOn ℝ ∞ β (𝒰.region c))
    (hsys : ∀ z ∈ 𝒰.region c, ∀ (w : B) (dw : Fin 4 → B),
      linearization g F (𝒰.chart c) (𝒰.triv c) z
          (((M z w).1, fun μ => (M z (dw μ) + fderiv ℝ M z (Pi.single μ 1) w).1),
            ((M z w).2, fun μ => (M z (dw μ) + fderiv ℝ M z (Pi.single μ 1) w).2)) =
        N z ((∑ i, a i z (dw i)) + β z w))
    {S : Set W} (hS : S ⊆ 𝒰.core c) {χ : Coord → ℝ} (hχ : Continuous χ)
    (hχs : HasCompactSupport χ)
    (hSχ : ∀ z ∈ 𝒰.region c, param (𝒰.chart c) z ∈ S → χ z = 1)
    {κ : Type*} [Fintype κ] {ρ : κ → Coord → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρs : ∀ j, HasCompactSupport (ρ j))
    (hρU : ∀ j, tsupport (ρ j) ∩ {z | 0 < z 3} ⊆ 𝒰.region c) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ k : Coord → B, MemLp k 2 (volume.restrict (𝒰.region c)) →
      (∀ ψ : Coord → B, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ 𝒰.region c →
        ∫ z, ⟪(∑ i, a i z (fderiv ℝ ψ z (Pi.single i 1))) + β z (ψ z),
          z 3 ^ (1 - lam) • k z⟫ = 0) →
      ∫ z in 𝒰.region c, ‖χ z • k z‖ ^ 2 ≤
        C * ∑ j, ∫ z in 𝒰.region c, ‖(ρ j z * z 3) • k z‖ ^ 2) :
    EdgeLebesgue.HasCompactBoundOn A (κ → Lp B 2 (volume : Measure Coord)) S := by
  have hm := (𝒰.isOpen_region c).measurableSet
  obtain ⟨E, hES, hEc⟩ := EdgeLebesgue.exists_extend_clm (𝒰 := 𝒰) (lam - 1)
    (S := 𝒰.core c) (k := c) subset_rfl hm subset_rfl (fun z hz => hz.1.2)
    (hNc.aestronglyMeasurable hm)
    ((ae_restrict_iff' hm).2 (ae_of_all _ fun z hz => (hNb z hz).1))
    ((ae_restrict_iff' hm).2 (ae_of_all _ fun z hz => hNG z hz))
  exact hT.hasCompactBoundOn A hA hS subset_rfl (𝒰.isOpen_region c) subset_rfl hN'c hC₁
    (fun z hz => (hNb z hz).2) hNN' E hES hEc ha hsym hγ hpos hβ
    (fun ψ hψ hψs hψU => exists_field_of_frame (𝒰.isOpen_region c) hM hMG hsys
      (fun η h1 h2 h3 h4 => EdgeSobolev.exists_of_smooth c h1 h2 h3 h4 lam) hψ hψs hψU)
    hχ hχs (fun z hz hzS => ⟨hz, hSχ z hz hzS⟩) hρ hρs hρU hC hest

end KapustinWitten

end
