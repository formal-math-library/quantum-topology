/-
The propagator kernel glued from kernels over small sets of first points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChartPairDomain
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Polar
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelOn
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Gluing local kernels

Kernels over open sets of first points agree at pairs of distinct points where both are given, so
the kernel of the set about the first point is a propagator kernel.  Its extensions to depth zero
in polar coordinates, local in the first point, glue by a partition of unity, and at depth zero
they keep the common boundary value.

## Main results

* `Gauge.AxelrodSinger.exists_isPropagatorKernel_of_isKernelOn`: the glued kernel.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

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
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}

/-- **A propagator kernel from local ones.**  About every point of the domain of a parallel
section and a chart there is a kernel over an open set of first points with a polar extension
there; then there is a propagator kernel with polar extensions over every such domain, whose
boundary value on two vectors of the face, the second vertical, is minus the inner product times
the angular form. -/
theorem exists_isPropagatorKernel_of_isKernelOn
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hsolve : ∀ (n : ℕ) (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (n + 1)]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    (hloc : ∀ (c : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s →
      ∀ x₁ ∈ U, x₁ ∈ (extChartAt (𝓡 3) c).source →
        ∃ (V : Set M) (L : P.E → P.E →
            (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
              (E →L[ℝ] E →L[ℝ] ℝ)),
          IsOpen V ∧ x₁ ∈ V ∧ V ⊆ U ∧ IsKernelOn Θ g o B V L ∧
            HasPolarExtensionOn B hτ c U V s L) :
    ∃ L, IsPropagatorKernel Θ g o B L ∧
      ∀ (x₀ : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
        ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
          ContDiffOn ℝ ∞ F (chartPairDomain x₀ U) ∧
          (∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
            F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
              (kernelComponent L s ξ ζ) q) ∧
          ∀ q ∈ chartPairDomain x₀ U, q.2.1 = 0 → ∀ a b : PolarSpace,
            a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
              F q ![a, b] = -(B ξ ζ * angularForm
                (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
                (polarConnection hτ x₀) q ![a, b]) := by
  classical
  have hat : ∀ x : M, ∃ (V : Set M) (L : P.E → P.E →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ)),
      IsOpen V ∧ x ∈ V ∧ IsKernelOn Θ g o B V L := fun x => by
    obtain ⟨p, rfl⟩ := P.surjective_proj x
    obtain ⟨U, s, -, hxU, hs, -⟩ := exists_isParallelSection Θ p isOpen_univ (mem_univ _)
    obtain ⟨V, L, hV, hxV, -, hL, -⟩ := hloc _ U s hs _ hxU (mem_extChartAt_source _)
    exact ⟨V, L, hV, hxV, hL⟩
  choose V K hV hxV hK using hat
  let L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) := fun p q => K (P.proj p) p q
  have huniq : ∀ {V' : Set M} {L' : P.E → P.E →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ)},
      IsOpen V' → IsKernelOn Θ g o B V' L' →
      ∀ {p q : P.E}, P.proj p ∈ V' → P.proj p ≠ P.proj q → L p q = L' p q :=
    fun hV' hL' _ _ hp hpq => eq_of_isKernelOn_of_exists
      (fun p _ hO hp => exists_isParallelSection Θ p hO hp) hsolve hV' (hV _) hL' (hK _) hp
        (hxV _) hpq
  have hsec : ∀ {V' : Set M} {L' : P.E → P.E →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ)},
      IsOpen V' → IsKernelOn Θ g o B V' L' → ∀ {U W : Set M} {s t : M → P.E},
      IsParallelSection Θ U s → IsParallelSection Θ W t →
      ∀ z : M × M, z.1 ∈ U → z.2 ∈ W → z.1 ∈ V' → z.1 ≠ z.2 →
        L (s z.1) (t z.2) = L' (s z.1) (t z.2) :=
    fun hV' hL' _ _ _ _ hs ht z h1 h2 hV1 hne => huniq hV' hL'
      (by rwa [(hs.2.2 _ h1).1]) (by rwa [(hs.2.2 _ h1).1, (ht.2.2 _ h2).1])
  refine ⟨L, ⟨⟨LinearMap.BilinForm.isSymm_iff.1 hB.1, hB.2⟩, fun a b p q v ξ ζ => ?_, fun U W s t hs ht p₀ => ?_,
    fun k φ ψ η hφ hψ hl hη p ξ v q hq =>
      (hK _).integral k φ ψ η hφ hψ hl hη p (hxV _) ξ v q hq⟩, ?_⟩
  · show K (P.proj (op a • p)) _ _ v ξ ζ = _
    rw [P.proj_smul]
    exact (hK _).equivariant a b p q (hxV _) v ξ ζ
  · refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
    set J := (𝓡 3).prod (𝓡 3)
    set x := ((extChartAt J p₀).symm z).1
    refine ⟨(extChartAt J p₀).target ∩ (extChartAt J p₀).symm ⁻¹' {y | y.1 ∈ V x},
      (continuousOn_extChartAt_symm p₀).isOpen_inter_preimage (isOpen_extChartAt_target p₀)
        ((hV x).preimage continuous_fst), ⟨hz.1, hxV x⟩, ?_⟩
    refine (((hK x).smooth (U ∩ V x) W s t (hs.mono (hs.1.inter (hV x)) inter_subset_left) ht
      inter_subset_right p₀).mono ?_).congr fun y hy => ?_
    · rintro y ⟨⟨hy, h1, h2, h3⟩, -, h4⟩
      exact ⟨hy, ⟨h1, h4⟩, h2, h3⟩
    · obtain ⟨⟨-, h1, h2, h3⟩, -, h4⟩ := hy
      simp only [Manifold.formInChartB, kernelSectionForm]
      rw [hsec (hV x) (hK x) hs ht _ h1 h2 h4 h3]
  intro x₀ U s hs ξ ζ
  let ℓ : PolarSpace →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3)))
  have hS := isOpen_chartPairDomain x₀ hs.1
  have hloc' : ∀ q ∈ chartPairDomain x₀ U, ∃ O : Set PolarSpace, IsOpen O ∧ q ∈ O ∧
      O ⊆ chartPairDomain x₀ U ∧ ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ F O ∧
        (∀ x ∈ O, 0 < x.2.1 →
          F x = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
            (kernelComponent L s ξ ζ) x) ∧
        ∀ x ∈ O, x.2.1 = 0 → ∀ a b : PolarSpace, a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
          F x ![a, b] = -(B ξ ζ * angularForm
            (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
            (polarConnection hτ x₀) x ![a, b]) := by
    intro q hq
    obtain ⟨V', L', hV', hqV, -, hL', hpol⟩ :=
      hloc x₀ U s hs (chartPair x₀ q).1 hq.2.2.1 ((extChartAt (𝓡 3) x₀).map_target hq.1)
    obtain ⟨F, hF, hFpos, hFface⟩ := hpol ξ ζ
    have hc : ContinuousOn (fun x => (chartPair x₀ x).1) (chartPairDomain x₀ U) :=
      (continuousOn_extChartAt_symm x₀).comp continuous_fst.continuousOn fun x hx => hx.1
    refine ⟨{x ∈ chartPairDomain x₀ U | (chartPair x₀ x).1 ∈ V'},
      hc.isOpen_inter_preimage hS hV', ⟨hq, hqV⟩, fun x hx => hx.1, F, hF,
      fun x hx hpos => ?_, fun x hx h0 => hFface x hx.1 hx.2 h0⟩
    have hval : kernelComponent L' s ξ ζ (chartPair x₀ x) =
        kernelComponent L s ξ ζ (chartPair x₀ x) := by
      simp only [kernelComponent]
      rw [hsec hV' hL' hs hs _ hx.1.2.2.1 hx.1.2.2.2.1 hx.2 (chartPair_ne hx.1 hpos.ne')]
    rw [hFpos x hx.1 hx.2 hpos]
    exact congrArg
      (fun θ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ =>
      θ.compContinuousLinearMap (mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) x :
        PolarSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) hval
  let f : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
    Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
      (kernelComponent L s ξ ζ) x
  obtain ⟨F, hF, hFeq⟩ := exists_smooth_extension hS ℓ f fun q hq _ => by
    obtain ⟨O, hO, hqO, -, F, hF, hFpos, -⟩ := hloc' q hq
    exact ⟨O, hO, hqO, F, hF, fun x hx hpos => hFpos x hx hpos⟩
  refine ⟨F, hF, hFeq, fun q hq h0 a b ha hb hb1 => ?_⟩
  obtain ⟨O, hO, hqO, hOS, F₁, hF₁, hF₁pos, hF₁face⟩ := hloc' q hq
  have he : F q = F₁ q := eq_of_eventually_pos hO (ℓ := ℓ) (e := (0, 1, 0)) one_pos hqO h0
    (hF.continuousOn.continuousAt (hS.mem_nhds hq))
    (hF₁.continuousOn.continuousAt (hO.mem_nhds hqO))
    fun x hx hpos => (hFeq x (hOS hx) hpos).trans (hF₁pos x hx hpos).symm
  rw [he]
  exact hF₁face q hqO h0 a b ha hb hb1

end Gauge.AxelrodSinger

end
