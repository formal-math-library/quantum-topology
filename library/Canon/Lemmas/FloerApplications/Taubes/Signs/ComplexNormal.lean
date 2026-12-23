/-
The complex linear part of the normal operator has one complex orientation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Signs.TranslationSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign

/-!
# Complex framings of normal operators

The complex structure of the symplectisation acts on the normal sections and on the forms along
immersed holomorphic curves, and the complex linear part of the normal operator commutes with it.
So its complex framings give one orientation.

## Main results

* `FarFloer.Taubes.normalOperator_rotateSection`: the operator commutes with the structures.
* `FarFloer.Taubes.IsComplexNormalFraming.relSign_eq_one`
-/

universe u

open Complex EmbeddedContact Manifold3 Set
open GaugeAnalysis (complexStructure_sq)
open SingularInstanton (Border relSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

theorem I_mul_mem_surfaceFields {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
    {f : v.Domain → ℂ} (hf : f ∈ surfaceFields v σ) : (fun z => I * f z) ∈ surfaceFields v σ := by
  refine ⟨fun p hp => (congrArg (I * ·) (hf.1 p hp)).trans (mul_zero I),
    (ContinuousLinearMap.mul ℝ ℂ I).contMDiff.comp_contMDiffOn hf.2.1, fun p hp => ⟨fun h => ?_,
      fun h ε hε => ((hf.2.2 p hp).2 h ε hε).const_mul_left I⟩⟩
  obtain ⟨δ, hδ, h1⟩ := (hf.2.2 p hp).1 h
  exact ⟨δ, hδ, h1.const_mul_left I⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u : ι → Parametrisation M}

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
  (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
include hα hn hJ hu hi

theorem rotateSection_mem_normalSections {η : SectionAlong u} (hη : η ∈ normalSections α J u) :
    rotateSection α J u η ∈ normalSections α J u := by
  refine mem_normalSections.2 fun k => ?_
  obtain ⟨σ, l, e, X, T, A, h⟩ := exists_isFramedCurve hα hn hJ (hu k) (hi k)
  obtain ⟨f, hf, hfη⟩ := (h.bijOn hα hn hJ).1.surjOn (mem_normalSections.1 hη k)
  convert (h.bijOn hα hn hJ).1.mapsTo (I_mul_mem_surfaceFields hf) using 1
  refine funext fun _ => funext fun z => ?_
  exact (congrArg _ (congrFun (congrFun hfη ()) z).symm).trans
    (complexStructure_complexLine hα hJ _ _ _)

theorem rotateForm_mem_normalTargets {g : FormAlong u} (hg : g ∈ normalTargets α J u) :
    rotateForm α J u g ∈ normalTargets α J u := by
  refine mem_normalTargets.2 fun k => ?_
  obtain ⟨σ, l, e, X, T, A, h⟩ := exists_isFramedCurve hα hn hJ (hu k) (hi k)
  obtain ⟨f, hf, hfg⟩ := (h.bijOn hα hn hJ).2.1.surjOn (mem_normalTargets.1 hg k)
  convert (h.bijOn hα hn hJ).2.1.mapsTo (I_mul_mem_surfaceFields hf) using 1
  refine funext fun _ => funext fun z => ContinuousLinearMap.ext fun w => ?_
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => complexStructure α J ((u k).map z).2 (L w))
    (congrFun (congrFun hfg ()) z).symm).trans ((complexStructure_complexLine hα hJ _ _ _).trans
      (congrArg _ (mul_assoc I (f z) _).symm))

/-- The complex linear part of the normal operator **commutes with the complex structures**. -/
theorem normalOperator_rotateSection {η : SectionAlong u} (hη : η ∈ normalSections α J u) :
    normalOperator α J u 1 (rotateSection α J u η) =
      rotateForm α J u (normalOperator α J u 1 η) := by
  have h0 (η : SectionAlong u) : normalOperator α J u 0 η = normalEquation α J u η := by
    refine funext fun k => funext fun z => ContinuousLinearMap.ext fun w => ?_
    simp [normalOperator]
  obtain ⟨⟨E, hE, hl⟩, -⟩ := isLinearOn_normalOperator hα hn hJ hu hi 0
  have h1 : rotateSection α J u (rotateSection α J u η) = -η :=
    funext fun k => funext fun z => complexStructure_sq hα hJ _ _
  have h2 : normalEquation α J u (-η) = -normalEquation α J u η := by
    rw [← h0, ← h0]
    exact (hl.mk' _).map_neg ⟨η, hE.symm.subset hη⟩
  refine funext fun k => funext fun z => ContinuousLinearMap.ext fun w => ?_
  have h3 (a c : ℝ × Space) (L : ℝ × Space →L[ℝ] ℝ × Space) (hL : ∀ w, L (L w) = -w) :
      a - (1 / 2 : ℝ) • (a + L (-c)) = L (c - (1 / 2 : ℝ) • (c + L a)) := by
    rw [map_sub, map_smul, map_add, hL, map_neg]
    module
  have h4 := h3 (normalEquation α J u (rotateSection α J u η) k z w) (normalEquation α J u η k z w)
    (complexStructure α J ((u k).map z).2) (complexStructure_sq hα hJ _)
  rw [normalOperator, h1, h2]
  exact h4

/-- **Complex framings** of the complex linear part of the normal operator give one orientation. -/
theorem IsComplexNormalFraming.relSign_eq_one {c c' : Border (SectionAlong u) (FormAlong u)}
    (hc : IsComplexNormalFraming α J u c) (hc' : IsComplexNormalFraming α J u c') :
    relSign (normalOperator α J u 1) (normalSections α J u) (normalTargets α J u) (normalForms u)
      c c' = 1 := by
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu hi 1
  have h1 (η : SectionAlong u) (hη : η ∈ E) : η ∈ normalSections α J u := hE ▸ hη
  have h2 (g : FormAlong u) (hg : g ∈ F) : g ∈ normalTargets α J u := hF ▸ hg
  rw [IsComplexNormalFraming, ← hE, ← hF] at hc hc'
  rw [← hE, ← hF]
  refine FarTopology.InstantonClosed.relSign_eq_one_of_isComplexFraming hl (fun η hη => ?_)
    (fun η hη => normalOperator_rotateSection hα hn hJ hu hi (h1 η hη)) ⟨fun g g' => ?_,
      fun c g => ?_⟩ (fun g hg => ?_) (fun g hg => ?_) hc hc'
  · exact hE.symm.subset (rotateSection_mem_normalSections hα hn hJ hu hi (h1 η hη))
  · exact funext fun k => funext fun z => ContinuousLinearMap.comp_add _ _ _
  · exact funext fun k => funext fun z => ContinuousLinearMap.comp_smul _ _ _
  · exact hF.symm.subset (rotateForm_mem_normalTargets hα hn hJ hu hi (h2 g hg))
  · exact funext fun k => funext fun z => ContinuousLinearMap.ext fun w =>
      complexStructure_sq hα hJ _ _

end FarFloer.Taubes
