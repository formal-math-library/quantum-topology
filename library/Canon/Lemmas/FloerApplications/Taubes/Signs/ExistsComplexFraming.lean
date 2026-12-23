/-
The complex linear part of the normal operator has a complex framing.
-/
import Canon.Lemmas.FloerApplications.Taubes.Signs.ComplexNormal
import Canon.Lemmas.FloerApplications.Taubes.Signs.NormalFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings

/-!
# Existence of complex framings of normal operators

* `FarFloer.Taubes.exists_isComplexNormalFraming`: the complex linear part of the normal operator of
  immersed holomorphic curves has a complex framing.
-/

universe u

open EmbeddedContact Manifold3 Set
open GaugeAnalysis (complexStructure_sq)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u : ι → Parametrisation M}

/-- The complex linear part of the normal operator **has a complex framing**. -/
theorem exists_isComplexNormalFraming [CompactSpace M] [T2Space M] [Finite ι]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) :
    ∃ c, IsComplexNormalFraming α J u c := by
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu hi 1
  have hEη (η : SectionAlong u) (hη : η ∈ E) : η ∈ normalSections α J u := hE ▸ hη
  have hJF (g : FormAlong u) (hg : g ∈ F) : rotateForm α J u g ∈ F :=
    hF.symm.subset (rotateForm_mem_normalTargets hα hn hJ hu hi (hF.subset hg))
  have hQ : ∀ q ∈ normalForms u, IsLinearMap ℝ fun η : E => q η := by
    rintro _ ⟨k, z, -, w, rfl⟩
    exact ⟨fun _ _ => map_add w _ _, fun _ _ => map_smul w _ _⟩
  have hsep (η : SectionAlong u) (hη : η ∈ E) (h : ∀ q ∈ normalForms u, q η = 0) : η = 0 := by
    refine funext fun k => funext fun z => ?_
    by_cases hz : z ∈ (u k).punctures
    · exact (hEη η hη k).1 z hz
    · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero fun w => h _ ⟨k, z, hz, w, rfl⟩
  have hQJ : ∀ q ∈ normalForms u, (fun η => -q (rotateSection α J u η)) ∈ normalForms u := by
    rintro _ ⟨k, z, hz, w, rfl⟩
    exact ⟨k, z, hz, -w.comp (complexStructure α J ((u k).map z).2), rfl⟩
  obtain ⟨f, hf⟩ := exists_isFraming_normalOperator hα hn hJ hu hi (b := 1)
    (fun _ => contMDiffOn_const) fun _ _ _ => ⟨1, .of_forall fun _ => rfl⟩
  rw [← hE, ← hF] at hf
  obtain ⟨c, hc, -⟩ := FurtherProofs.InstantonKnot.exists_isComplexFraming_of_isFraming
    (J := rotateSection α J u) (J' := rotateForm α J u) hf hf.1 hl
    ⟨fun _ _ => funext fun _ => funext fun _ => map_add _ _ _,
      fun c _ => funext fun _ => funext fun _ => (complexStructure α J _).map_smul c _⟩
    (fun η hη => hE.symm.subset (rotateSection_mem_normalSections hα hn hJ hu hi (hEη η hη)))
    (fun _ _ => funext fun _ => funext fun _ => complexStructure_sq hα hJ _ _)
    ⟨fun _ _ => funext fun _ => funext fun _ => ContinuousLinearMap.comp_add _ _ _,
      fun _ _ => funext fun _ => funext fun _ => ContinuousLinearMap.comp_smul _ _ _⟩
    hJF (fun _ _ => funext fun _ => funext fun _ => ContinuousLinearMap.ext fun _ =>
      complexStructure_sq hα hJ _ _) hJF
    (fun η hη => normalOperator_rotateSection hα hn hJ hu hi (hEη η hη)) hQ hsep hQJ
  exact ⟨c, by rwa [IsComplexNormalFraming, ← hE, ← hF]⟩

end FarFloer.Taubes
