/-
Families of paths of almost complex structures changed inside one chart.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ChartChange
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients

/-!
# Families of changes of a path inside a chart

Let `Z` be a diffeomorphism of an open set of a manifold `M` onto one of `X` and `A l` a family of
fields of endomorphisms of the tangent spaces of `M` that acts smoothly on the tangent bundle.  The
paths on `X` that are the image of `A l` on the image of `Z` and `J` elsewhere depend continuously
on `l`.

## Main results

* `FurtherTheory.FloerNaturality.contMDiffOn_chartChange_family`: the changed paths act smoothly on
  the tangent bundle.
* `FurtherTheory.FloerNaturality.tendsto_chartChange`: they tend to `J` where `A l` tends to a field
  whose image is `J`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- Only the structures with parameter in the unit interval matter for limits of paths. -/
theorem tendsto_congr_path {ι : Type*} {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, E) X}
    {J J' : EndomorphismPath 𝓘(ℝ, E) X} (h : Tendsto F l (𝓝 J))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s) : Tendsto F l (𝓝 J') := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff] at h ⊢
  intro x₀ k
  have hk := h x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hk ⊢
  intro K hK
  refine (hk K hK).congr_right fun p hp => ?_
  refine iteratedFDerivWithin_congr (fun q hq => ?_) (hK.2 hp) k
  unfold pathInChart
  rw [he q.1 hq.1]

variable [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X] {Z : OpenPartialHomeomorph M X}
  {A : ℝ → M → EM →L[ℝ] EM}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {D : Set ℝ} {K : Set M}
  (hZ : ContMDiffOn IM 𝓘(ℝ, E) ∞ Z Z.source) (hZ' : ContMDiffOn 𝓘(ℝ, E) IM ∞ Z.symm Z.target)
  (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod IM.tangent) IM.tangent ∞
    (fun w : ℝ × TangentBundle IM M => (⟨w.2.1, A w.1 w.2.1 w.2.2⟩ : TangentBundle IM M))
    (D ×ˢ (Bundle.TotalSpace.proj ⁻¹' Z.source)))
  (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) (hK : IsCompact K) (hKZ : K ⊆ Z.source)
  (hoff : ∀ l ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Z.source, q ∉ K → ∀ u : EM,
    chartDeriv IM E Z q (A l q u) = J s (Z q) (chartDeriv IM E Z q u))

include hZ hZ' hA hJ hK hKZ hoff in
/-- The changed paths of a smooth family of fields act smoothly on the tangent bundle. -/
theorem contMDiffOn_chartChange_family [T2Space X] :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z (A a.1.1) J a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((D ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  have hproj : Continuous (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X => a.2.1) :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hcl : IsClosed (Z '' K) := (hK.image_of_continuousOn (Z.continuousOn.mono hKZ)).isClosed
  have hfst : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X => a.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have hsnd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X => a.1.2) :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  -- over the image of the chart
  have hT : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z (A a.1.1) J a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (((D ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Z.target) := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) IM.tangent ∞
        (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
          tangentMapWithin 𝓘(ℝ, E) IM Z.symm Z.target a.2)
        (((D ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Z.target) :=
      (hZ'.contMDiffOn_tangentMapWithin le_rfl Z.open_target.uniqueMDiffOn).comp
        contMDiff_snd.contMDiffOn fun a ha => ha.2
    have h2 := hA.comp (hfst.contMDiffOn.prodMk h1) fun a ha =>
      ⟨ha.1.1.1, Z.map_target ha.2⟩
    have h3 := (hZ.contMDiffOn_tangentMapWithin le_rfl Z.open_source.uniqueMDiffOn).comp h2
      fun a ha => Z.map_target ha.2
    refine h3.congr fun a ha => ?_
    have ht : a.2.1 ∈ Z.target := ha.2
    refine Bundle.TotalSpace.ext (Z.right_inv ht).symm (heq_of_eq ?_)
    show chartChangeMap IM Z (A a.1.1) J a.1.2 a.2.1 a.2.2 =
      mfderivWithin IM 𝓘(ℝ, E) Z Z.source (Z.symm a.2.1)
        (A a.1.1 (Z.symm a.2.1) (mfderivWithin 𝓘(ℝ, E) IM Z.symm Z.target a.2.1 a.2.2))
    rw [chartChangeMap, if_pos ht,
      mfderivWithin_of_mem_nhds (Z.open_source.mem_nhds (Z.map_target ht)),
      mfderivWithin_of_mem_nhds (Z.open_target.mem_nhds ht)]
    rfl
  -- off the image of the compact set
  have hN : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z (A a.1.1) J a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (((D ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' (Z '' K)ᶜ) := by
    refine (hJ.2.comp (hsnd.prodMk contMDiff_snd).contMDiffOn
      fun a ha => ⟨ha.1.1.2, mem_univ _⟩).congr fun a ha => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact chartChange_eq hZ hZ'
      (fun q hq he u => hoff _ ha.1.1.1 _ ha.1.1.2 q hq (fun hk => ha.2 ⟨q, hk, he⟩) u) _
  intro a ha
  by_cases hy : a.2.1 ∈ Z.target
  · exact (contMDiffWithinAt_inter ((Z.open_target.preimage hproj).mem_nhds hy)).1
      (hT a ⟨ha, hy⟩)
  · have hn : a.2.1 ∉ Z '' K := by
      rintro ⟨q, hq, he⟩
      exact hy (he ▸ Z.map_source (hKZ hq))
    exact (contMDiffWithinAt_inter ((hcl.isOpen_compl.preimage hproj).mem_nhds hn)).1
      (hN a ⟨ha, hn⟩)

include hZ hZ' hA hJ hK hKZ hoff in
/-- **The changed paths depend continuously on the field**, and tend to `J` at a parameter where
the image of the field is `J`. -/
theorem tendsto_chartChange [T2Space X] [FiniteDimensional ℝ E] (hD : IsOpen D) {l₀ : ℝ}
    (hl₀ : l₀ ∈ D) (h₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Z.source, ∀ u : EM,
      chartDeriv IM E Z q (A l₀ q u) = J s (Z q) (chartDeriv IM E Z q u)) :
    Tendsto (fun l => chartChange IM Z (A l) J) (𝓝 l₀)
      (@nhds (EndomorphismPath 𝓘(ℝ, E) X) _ J) := by
  have hc : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) =>
      coefficients (chartChange IM Z (A a.1) J) x₀ a.2)
      (D ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := fun x₀ => by
    have h := contDiffOn_coefficients_family (P := ℝ × ℝ)
      (J := fun p => chartChange IM Z (A p.1) J p.2)
      (contMDiffOn_chartChange_family hZ hZ' hA hJ hK hKZ hoff) x₀
    have ha : ContDiff ℝ ∞ (fun a : ℝ × (ℝ × E) => ((a.1, a.2.1), a.2.2)) :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact (h.comp ha.contDiffOn fun a ha => ⟨⟨ha.1, ha.2.1⟩, ha.2.2⟩).congr fun a _ => rfl
  refine tendsto_congr_path ((continuousOn_smoothFamily hD
    (J := fun l => chartChange IM Z (A l) J) hc).continuousAt
      (hD.mem_nhds hl₀)) fun s hs => ?_
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  exact chartChange_eq hZ hZ' (fun q hq _ u => h₀ s hs q hq u) v

end FurtherTheory.FloerNaturality

end
