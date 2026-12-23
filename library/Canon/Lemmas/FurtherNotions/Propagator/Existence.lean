/-
Every flat connection over a closed framed three-manifold has a propagator kernel.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSumFlux
import Canon.Lemmas.FurtherNotions.Propagator.LocalKernel
import Canon.Lemmas.StatementNotions.AxelrodSinger.IteratedIntegral

/-!
# Propagator kernels of flat connections with cohomology

The conditions on a propagator kernel are affine over each first point, so kernels over small sets
of first points are glued by a partition of unity.  This needs no uniqueness, and so no hypothesis
on the cohomology of the connection: a propagator kernel exists whether or not the connection is
acyclic.

## Main results

* `FurtherNotions.Propagator.exists_isPropagatorKernel`.
-/

open MulOpposite Module Set Manifold Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.Propagator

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
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A kernel over an open set of first points, times a smooth function of the first point supported
there, is smooth off the diagonal over all first points. -/
theorem contDiffOn_smul_kernelSectionForm {V : Set M} (hV : IsOpen V) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfV : tsupport f ⊆ V)
    {K : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)} (hK : IsKernelOn Θ g o B V K) {U W : Set M} {s t : M → P.E}
    (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t) (p₀ : M × M) :
    ContDiffOn ℝ ∞ (fun y => f ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm y).1 •
      Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm K s t) y)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2}) := by
  set J := (𝓡 3).prod (𝓡 3)
  have hfst : ContDiffOn ℝ ∞ (fun y => f ((extChartAt J p₀).symm y).1) (extChartAt J p₀).target :=
    (hf.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p₀))).contDiffOn
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  by_cases hzV : ((extChartAt J p₀).symm z).1 ∈ V
  · refine ⟨(extChartAt J p₀).target ∩ (extChartAt J p₀).symm ⁻¹' {y | y.1 ∈ V},
      (continuousOn_extChartAt_symm p₀).isOpen_inter_preimage (isOpen_extChartAt_target p₀)
        (hV.preimage continuous_fst), ⟨hz.1, hzV⟩, ?_⟩
    refine (hfst.mono fun y hy => hy.1.1).smul
      ((hK.smooth (U ∩ V) W s t (hs.mono (hs.1.inter hV) inter_subset_left) ht
        inter_subset_right p₀).mono ?_)
    rintro y ⟨⟨hy, h1, h2, h3⟩, -, h4⟩
    exact ⟨hy, ⟨h1, h4⟩, h2, h3⟩
  · refine ⟨(extChartAt J p₀).target ∩ (extChartAt J p₀).symm ⁻¹' {y | y.1 ∈ (tsupport f)ᶜ},
      (continuousOn_extChartAt_symm p₀).isOpen_inter_preimage (isOpen_extChartAt_target p₀)
        ((isClosed_tsupport f).isOpen_compl.preimage continuous_fst),
      ⟨hz.1, fun h => hzV (hfV h)⟩, ?_⟩
    refine (contDiffOn_const (c := 0)).congr fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy.2.2, zero_smul]

/-- The values of a combination of two-forms on pairs with bilinear forms as coefficients. -/
theorem sum_smul_apply_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f : ι → ℝ) (T : ι → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    (∑ i, f i • T i) v ξ ζ = ∑ i, f i * T i v ξ ζ := by
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, sum_apply,
    smul_apply, smul_eq_mul]

/-- The pullback of a combination of two-forms. -/
theorem sum_smul_compContinuousLinearMap {A N ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [Fintype ι] (f : ι → ℝ) (T : ι → A [⋀^Fin 2]→L[ℝ] N)
    (c : A →L[ℝ] A) : (∑ i, f i • T i).compContinuousLinearMap c =
      ∑ i, f i • (T i).compContinuousLinearMap c :=
  ContinuousAlternatingMap.ext fun v => by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The reading of a combination of kernels, with coefficients depending on the first point. -/
theorem formInChartB_sum_smul {ι : Type*} [Fintype ι] (f : ι → M → ℝ) (K : ι → P.E → P.E →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) (t : M → P.E) (p₀ : M × M)
    {y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hy : ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm y).1 ∈ U) :
    Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm (fun p q => ∑ i, f i (P.proj p) • K i p q) s t) y =
      ∑ i, f i ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm y).1 •
        Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
          (kernelSectionForm (K i) s t) y := by
  have h : ∀ (z : M × M) (c : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)), z.1 ∈ U →
      (∑ i, f i (P.proj (s z.1)) • K i (s z.1) (t z.2)).compContinuousLinearMap c =
        ∑ i, f i z.1 • (K i (s z.1) (t z.2)).compContinuousLinearMap c := fun z c hz => by
    rw [(hs.2.2 _ hz).1, sum_smul_compContinuousLinearMap]
  exact h _ _ hy

/-- The pairing with a form of a combination of kernels, with coefficients depending on the first
point. -/
theorem kernelPairing_sum_smul {M E G : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] [Group G] {P : PrincipalBundle G M} {ι : Type*}
    [Fintype ι] (f : ι → M → ℝ) (K : ι → P.E → P.E →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing (fun a b => ∑ i, f i (P.proj a) • K i a b) ψ p q ξ v w =
      ∑ i, f i (P.proj p) * kernelPairing (K i) ψ p q ξ v w := by
  simp only [kernelPairing, sum_smul_apply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

/-- **Every flat connection over a closed framed three-manifold has a propagator kernel**, acyclic
or not. -/
theorem exists_isPropagatorKernel
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hτo : IsOrthonormalFraming g o τ) : ∃ L, IsPropagatorKernel Θ g o B L := by
  classical
  choose V K hV hxV hK using fun x₁ : M => exists_isKernelOn (Θ := Θ) (o := o) hB hτo x₁
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ V hV
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  have hfin : {i : M | (Function.support (ρ i)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hρV : ∀ i x, x ∉ V i → ρ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hρ i h)
  have hsum : ∀ x, ∑ i : hfin.toFinset, ρ i x = 1 := fun x => by
    rw [Finset.sum_coe_sort hfin.toFinset fun i => ρ i x, ← ρ.sum_eq_one (mem_univ x)]
    exact (finsum_eq_sum_of_support_subset _ fun i hi =>
      Finset.mem_coe.2 (hfin.mem_toFinset.2 ⟨x, hi⟩)).symm
  refine ⟨fun p q => ∑ i : hfin.toFinset, ρ i (P.proj p) • K i p q,
    ⟨LinearMap.BilinForm.isSymm_iff.1 hB.1, hB.2⟩, fun a b p q v ξ ζ => ?_,
    fun U W s t hs ht p₀ => ?_, fun k φ ψ η hφ hψ hΔ hη p ξ v q hq => ?_⟩
  · refine (sum_smul_apply_apply _ _ v ξ ζ).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sum_smul_apply_apply _ _ v _ _).symm)
    rw [P.proj_smul]
    by_cases hi : P.proj p ∈ V i
    · rw [(hK i).equivariant a b p q hi]
    · rw [hρV i _ hi, zero_mul, zero_mul]
  · refine (ContDiffOn.sum fun (i : hfin.toFinset) (_ : i ∈ Finset.univ) =>
      contDiffOn_smul_kernelSectionForm (hV i) (ρ i).contMDiff (hρ i) (hK i) hs ht p₀).congr
        fun y hy => formInChartB_sum_smul (ι := hfin.toFinset) (fun i x => ρ i x) (fun i => K i) hs
          t p₀ hy.2.1
  · simp only [kernelPairing_sum_smul]
    have h : ∀ i : hfin.toFinset, Jacobi.Diagram.IsIntegralOverConfigurations o
        (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
          ρ i (P.proj p) * kernelPairing (K i) ψ p (q (y 0)) ξ v fun i => u (0, i))
        (ρ i (P.proj p) * B (η p v) ξ) := fun i => by
      by_cases hi : P.proj p ∈ V i
      · exact StatementNotions.AxelrodSinger.isIntegralOverConfigurations_const_mul
          ((hK i).integral k φ ψ η hφ hψ hΔ hη p hi ξ v q hq) _
      · simp only [hρV i _ hi, zero_mul]
        exact Jacobi.Diagram.isIntegralOverConfigurations_zero fun _ _ => rfl
    have h' := Manifold3.KKT.isIntegralOverConfigurations_finsetSum h
    rwa [← Finset.sum_mul, hsum, one_mul] at h'

end FurtherNotions.Propagator
