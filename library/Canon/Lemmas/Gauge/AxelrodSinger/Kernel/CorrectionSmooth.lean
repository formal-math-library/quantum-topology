/-
Smoothness of the kernel of a smooth correction along parallel sections.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CorrectionKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SmoothCover

/-!
# The kernel of a correction is smooth along parallel sections

Over first points near which the sections of the correction depend smoothly on the chart, the
kernel of the correction is smooth along every pair of parallel sections, and along one section
at both points also across the diagonal.

## Main results

* `Gauge.AxelrodSinger.contDiffOn_correctionKernel`: smoothness along parallel sections.
* `Gauge.AxelrodSinger.contDiffOn_correctionKernel_diagonal`: the reading along one section.
-/

open Module Set Filter MulOpposite Manifold DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {F : AdjointFrames Θ B}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : M}
  {u : E₃ → Fin (finrank ℝ E) → Finset (Fin 3) → (flatCharts g o F.flatFrames).sections}
  {σ σ' : M → P.E} {V₀ : Set E₃} {U V : Set M} {s : M → P.E}

/-- The reading along `s` and a section of the frames is smooth at each pair, distinct or not. -/
theorem contDiffWithinAt_correctionKernel_frame
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hσ : ∀ x, P.proj (σ x) = x) (hσ' : ∀ y, σ' y = F.sec y y) (hV₀ : IsOpen V₀)
    (hu : ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
      (V₀ ×ˢ (extChartAt (𝓡 3) e.1).target))
    (hs : IsParallelSection Θ U s) (hsσ : ∀ x ∈ U, s x = σ x) {x : M} (hxU : x ∈ U)
    (hxc : x ∈ (extChartAt (𝓡 3) c).source) (hxV : extChartAt (𝓡 3) c x ∈ V₀) (y : M) :
    ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) (x, y)
        (kernelSectionForm (correctionKernel F τ c u σ σ') s (F.sec y)))
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y) (x, y)) := by
  set U₁ : Set M := U ∩ ((extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹' V₀)
  have hU₁ : IsOpen (U₁ ×ˢ F.dom y) :=
    (hs.1.inter ((continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
      hV₀)).prod (F.isParallel y).1
  have h := contDiffOn_kernelSectionForm_correctionKernel hτ hσ hσ' hV₀ hu (U := U₁) (s := s)
    (fun z hz => hsσ z hz.1) inter_subset_right y (x, y)
  have hmem : extChartAt ((𝓡 3).prod (𝓡 3)) (x, y) (x, y) ∈
      (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).symm ⁻¹' (U₁ ×ˢ F.dom y) :=
    ⟨mem_extChartAt_target _, by
      rw [mem_preimage, extChartAt_to_inv]
      exact ⟨⟨hxU, hxc, hxV⟩, F.mem y⟩⟩
  exact ((h _ hmem).contDiffAt (((continuousOn_extChartAt_symm _).isOpen_inter_preimage
    (isOpen_extChartAt_target _) hU₁).mem_nhds hmem)).contDiffWithinAt

/-- **The kernel of the correction is smooth along parallel sections** over the first points. -/
theorem contDiffOn_correctionKernel
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hσ : ∀ x, P.proj (σ x) = x) (hσ' : ∀ y, σ' y = F.sec y y) (hV₀ : IsOpen V₀)
    (hu : ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
      (V₀ ×ˢ (extChartAt (𝓡 3) e.1).target))
    (hs : IsParallelSection Θ U s) (hsσ : ∀ x ∈ U, s x = σ x)
    (hVU : V ⊆ U ∩ ((extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹' V₀))
    (U' W' : Set M) (s' t' : M → P.E) (hs' : IsParallelSection Θ U' s')
    (ht' : IsParallelSection Θ W' t') (hU' : U' ⊆ V) (p₀ : M × M) :
    ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm (correctionKernel F τ c u σ σ') s' t'))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U' ∧ z.2 ∈ W' ∧ z.1 ≠ z.2}) := by
  have hp' : ∀ z, P.proj (σ' z) = z := fun z => by
    rw [hσ']
    exact ((F.isParallel z).2.2 z (F.mem z)).1
  refine contDiffOn_kernelSectionForm_of_cover
    (fun a b p q _ v ξ ζ => equivariantKernel_equivariant hσ hp' _ a b p q v ξ ζ)
    (fun x hx y _ => ?_) hs' ht' hU' p₀
  obtain ⟨hxU, hxc, hxV⟩ := hVU hx
  exact ⟨U, s, F.dom y, F.sec y, hs, F.isParallel y, hxU, F.mem y,
    contDiffWithinAt_correctionKernel_frame hτ hσ hσ' hV₀ hu hs hsσ hxU hxc hxV y⟩

/-- **Along one section the reading is smooth, the diagonal included.** -/
theorem contDiffOn_correctionKernel_diagonal
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hσ : ∀ x, P.proj (σ x) = x) (hσ' : ∀ y, σ' y = F.sec y y) (hV₀ : IsOpen V₀)
    (hu : ∀ a S (e : chartIndex (𝓡 3) (Refined E₃ M F.flatFrames.nhds)), ContDiffOn ℝ ∞
      (fun z : E₃ × E₃ => (flatCharts g o F.flatFrames).reading e.1 (u z.1 a S).1 z.2)
      (V₀ ×ˢ (extChartAt (𝓡 3) e.1).target))
    (hs : IsParallelSection Θ U s) (hsσ : ∀ x ∈ U, s x = σ x)
    (hVU : V ⊆ U ∩ ((extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹' V₀)) :
    ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) (c, c)
        (kernelSectionForm (correctionKernel F τ c u σ σ') s s))
      {w | w.1 ∈ (extChartAt (𝓡 3) c).target ∧ w.2 ∈ (extChartAt (𝓡 3) c).target ∧
        (extChartAt (𝓡 3) c).symm w.1 ∈ V ∧ (extChartAt (𝓡 3) c).symm w.2 ∈ U} := by
  have hp' : ∀ z, P.proj (σ' z) = z := fun z => by
    rw [hσ']
    exact ((F.isParallel z).2.2 z (F.mem z)).1
  rintro w ⟨h1, h2, hx, hy⟩
  have hw : w ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)).target := by
    rw [extChartAt_prod]
    exact ⟨h1, h2⟩
  have hz : (extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)).symm w =
      ((extChartAt (𝓡 3) c).symm w.1, (extChartAt (𝓡 3) c).symm w.2) := by
    rw [extChartAt_prod]
    rfl
  obtain ⟨hxU, hxc, hxV⟩ := hVU hx
  have h : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3))
        ((extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)).symm w)
        (kernelSectionForm (correctionKernel F τ c u σ σ') s s))
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3))
        ((extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)).symm w)
        ((extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)).symm w)) := by
    rw [hz]
    exact contDiffWithinAt_kernelSectionForm_of_section
      (fun a b p q _ v ξ ζ => equivariantKernel_equivariant hσ hp' _ a b p q v ξ ζ)
      hs (F.isParallel _) hs hs (subset_univ U)
      (w := ((extChartAt (𝓡 3) c).symm w.1, (extChartAt (𝓡 3) c).symm w.2))
      hxU (F.mem _) hxU hy
      (contDiffWithinAt_correctionKernel_frame hτ hσ hσ' hV₀ hu hs hsσ hxU hxc hxV _)
  refine (Manifold.contDiffWithinAt_formInChart (c, c) hw h).mono fun z hz' => ?_
  exact mem_range.2 ⟨z, rfl⟩

end Gauge.AxelrodSinger

end
