/-
The one-forms of the Cauchy kernels on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelCovector
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Primitive

/-!
# The one-form of the Cauchy kernel

For a smooth family of points of Teichmüller space the covectors of the Cauchy kernels are one-forms
on the moduli space of irreducible representations that are smooth in the parameter and the class of
the representation together.

## Main result

* `FurtherTheory.Faithful.exists_kernelOneForm`
-/

open Complex Matrix MeasureTheory Set Filter Topology Function
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Manifold
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The form of the constant term is smooth in parameters. -/
theorem contDiffOn_kernelForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} (hU : IsOpen U) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {χ : P → ℂ → ℝ}
    (hχ : ContDiffOn ℝ ∞ (uncurry χ) (U ×ˢ univ)) (hχL : ∀ q ∈ U, tsupport (χ q) ⊆ L)
    {N : P → ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    (hN : ContDiffOn ℝ ∞ (uncurry N) (U ×ˢ upperHalfPlaneSet)) {Φ : P → ℂ → MatrixVec n}
    (hΦ : ContDiffOn ℝ ∞ (uncurry Φ) (U ×ˢ upperHalfPlaneSet)) :
    ContDiffOn ℝ ∞ (fun q => kernelForm (χ q) (N q) fun z => toVec.symm (Φ q z)) U := by
  let T : MatrixVec n →L[ℝ] MatrixVec n →L[ℂ] MatrixVec n := LinearMap.toContinuousLinearMap
    ((bracketCLM n).toLinearMap.restrictScalars ℝ ∘ₗ toVec.symm.toLinearMap.restrictScalars ℝ ∘ₗ
      (starVec n).toLinearMap)
  have hT : ∀ v, T v = bracketCLM n (star (toVec.symm v)) := fun v => by
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    change bracketCLM n (toVec.symm (starVec n (toVec Y))) = _
    rw [starVec_toVec, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h1 : ContDiffOn ℝ ∞ (fun p : P × ℂ => χ p.1 p.2 • traceCLM (MatrixVec n)
      (N p.1 p.2 ∘L bracketCLM n (star (toVec.symm (Φ p.1 p.2))))) (U ×ˢ upperHalfPlaneSet) := by
    simp only [← hT]
    intro p hp
    have hp' := (hU.prod isOpen_upperHalfPlaneSet).mem_nhds hp
    exact ((hχ.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)).smul
      (((traceCLM (MatrixVec n)).restrictScalars ℝ).contDiff.contDiffAt.comp p
        (contDiffAt_clm_comp (hN.contDiffAt hp')
          (T.contDiff.contDiffAt.comp p (hΦ.contDiffAt hp'))))).contDiffWithinAt
  refine (ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) hU
    isOpen_upperHalfPlaneSet.uniqueDiffOn hL hLU (w := fun _ => 1) continuousOn_const h1).congr
    fun q hq => ?_
  simp only [one_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun hn => hz (hχL q hq hn), zero_smul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The one-forms of the Cauchy kernels** of a smooth family of points of Teichmüller space. -/
theorem exists_kernelOneForm (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {h : V → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ y, IsTeichmullerPoint (h y))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j) :
    ∃ β : V → (m : irreducibleModuli g n d) →
        TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothFormFamily (𝓡 (moduliDim g n)) β ∧
      ∀ y (ρ : IrreducibleRep g n d) L (c : ρ.tangentCocycles) Ψ χ K, IsTangentMap ρ L →
        IsHarmonicPrimitive (h y) ρ c.1 Ψ → IsCutoff (markingHom (h y)) χ →
        IsCauchyKernel (markingHom (h y)) (adjointRep ρ) (traceFreeCLM n) K →
        β y ρ.toModuli ![L c] =
          -2 * (kernelForm χ (fun z => K z z) fun z => toVec.symm (dz Ψ z)).re := by
  choose b hb using fun y m => exists_kernelCovector hA hg (hh y) m
  refine ⟨fun y m => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (b y m), fun x₀ => ?_,
    fun y ρ L c Ψ χ K hL hΨ hχ hK => hb y _ ρ L c Ψ χ K rfl hL hΨ hχ hK⟩
  set φ := extChartAt (𝓡 (moduliDim g n)) x₀ with hφ
  let Λ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (F := ℝ) (0 : Fin 1)
  suffices H : ContDiffOn ℝ ∞ (fun z : V × EuclideanSpace ℝ (Fin (moduliDim g n)) =>
      Λ.symm (formInChartB (𝓡 (moduliDim g n)) x₀ (fun m => Λ (b z.1 m)) z.2))
      (univ ×ˢ φ.target) from
    (Λ.contDiff.comp_contDiffOn H).congr fun z _ => (Λ.apply_symm_apply _).symm
  refine contDiffOn_clm_apply.2 fun v => ?_
  rintro ⟨y₀, z₀⟩ ⟨-, hz₀⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hval : ∀ y, ∀ z ∈ φ.target,
      Λ.symm (formInChartB (𝓡 (moduliDim g n)) x₀ (fun m => Λ (b y m)) z) v =
        b y (φ.symm z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n))
          φ.symm z v) := fun y z hz => by
    have hx : φ.symm z ∈ (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) x₀).source := by
      rw [← extChartAt_source (𝓡 (moduliDim g n)) x₀]
      exact φ.map_target hz
    have h2 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 (moduliDim g n)) hx
    rw [φ.right_inv hz, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h2
    rw [h2]
    rfl
  -- the representations over the chart
  obtain ⟨ρ₀, hρ₀⟩ := isOpenQuotientMap_toModuli.surjective (φ.symm z₀)
  obtain ⟨U₀, σ, hU₀, hmU, -, hσ⟩ := hA.exists_section (by omega) ρ₀
  rw [hρ₀] at hmU
  set W : Set (EuclideanSpace ℝ (Fin (moduliDim g n))) := φ.target ∩ φ.symm ⁻¹' U₀
  have hW : IsOpen W := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) hU₀
  set G : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrreducibleRep g n d := fun z => σ (φ.symm z)
  have hG : ∀ z ∈ W, IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) G z :=
    fun z hz => (hσ _ hz.2).2.comp ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz.1))
  have hGm : ∀ z ∈ W, (G z).toModuli = φ.symm z := fun z hz => (hσ _ hz.2).1
  have hS : IsSurfaceFamily (fun q : V × EuclideanSpace ℝ (Fin (moduliDim g n)) => h q.1)
      (fun q => G q.2) (univ ×ˢ W) :=
    ⟨isOpen_univ.prod hW, fun q _ => hh _, fun q _ x i j => (hs x i j).contDiffAt.comp q
      contDiffAt_fst, fun q hq => (hG _ hq.2).comp contDiff_snd.contMDiff.contMDiffAt⟩
  have hT := fun q (_ : q ∈ univ ×ˢ W) =>
    isProperCocompact_markingHom hg (hh (q : V × EuclideanSpace ℝ (Fin (moduliDim g n))).1)
  have hc : ∀ q ∈ (univ ×ˢ W : Set (V × EuclideanSpace ℝ (Fin (moduliDim g n)))),
      variation (fun z => holonomyHom (G z)) q.2 v ∈ (G q.2).tangentCocycles := fun q hq =>
    variation_mem_tangentCocycles (eventually_of_mem (hW.mem_nhds hq.2) hG) v
  obtain ⟨Ψ, hΨs, hΨ⟩ := hS.exists_harmonicPrimitive hg hc fun q hq w i j => by
    have h1 := (((hG _ hq.2).contDiffAt_holonomyHom w).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := v))
    exact ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _
      (h1.mul ((hG _ hq.2).contDiffAt_holonomyHom w⁻¹))).comp q contDiffAt_snd
  obtain ⟨U', L, χ, hU', hq₀, hU'U, hL, hLU, hχ, hχ'⟩ := exists_cutoffFamily (q₀ := (y₀, z₀))
    hS.isOpen hT (fun q hq γ i j => hS.contDiffAt_markingHom hg hq γ i j) ⟨trivial, hz₀, hmU⟩
  obtain ⟨K, B, hK⟩ := (isKernelFamily_adjointRep hg hS.isOpen hT
    (fun q hq γ i j => hS.contDiffAt_markingHom hg hq γ i j)
    hS.isSmoothFamilyAt).exists_isCauchyFamily
  have hN : ContDiffOn ℝ ∞ (uncurry fun q z => K q z z) (U' ×ˢ upperHalfPlaneSet) := fun p hp => by
    have h1 := (hK.contDiffAt_sub p.1 (hU'U hp.1) p.2 hp.2).comp p
      (f := fun p : (V × EuclideanSpace ℝ (Fin (moduliDim g n))) × ℂ => (p.1, p.2, p.2))
      (by fun_prop)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).contDiffWithinAt
    simp [uncurry]
  have key := contDiffOn_kernelForm hU' hL hLU hχ (fun q hq => (hχ' q hq).2) hN
    ((contDiffOn_dz_param hS.isOpen hΨs).1.mono (prod_mono_left hU'U))
  refine ((contDiffOn_const (c := (-2 : ℝ))).mul (Complex.reCLM.contDiff.comp_contDiffOn
    key)).contDiffAt (hU'.mem_nhds hq₀) |>.congr_of_eventuallyEq ?_
  filter_upwards [hU'.mem_nhds hq₀] with q hq
  have hq' := hU'U hq
  have hGq := eventually_of_mem (hW.mem_nhds hq'.2) hG
  obtain ⟨T, hT⟩ := hA.exists_isTangentMap (by omega) (G q.2)
  have h1 := hT.mfderiv_family hGq
    (hA.contMDiffAt_toModuli (by omega) (hG _ hq'.2) |>.mdifferentiableAt (by simp)) v
  rw [Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hW.mem_nhds hq'.2) hGm)] at h1
  rw [hval q.1 q.2 hq'.2.1]
  refine (congrArg (b q.1 (φ.symm q.2)) h1).trans ?_
  exact hb q.1 _ _ T ⟨_, hc q hq'⟩ (Ψ q) (χ q) (K q) (hGm _ hq'.2) hT (hΨ q hq') (hχ' q hq).1
    (hK.isCauchyKernel q hq')

end FurtherTheory.Faithful
