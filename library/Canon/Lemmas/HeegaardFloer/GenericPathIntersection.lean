/-
Two properties that hold for a generic path of nearly symmetric structures hold together.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Intersections of generic properties

On a compact Riemann surface the nearly symmetric paths of a triple form a non-empty Baire space,
so two properties that hold for a generic path hold together for a generic path, and for some
path.

## Main results

* `HeegaardFloer.HoldsForGenericPath.and_of_compactSpace`: the intersection.
* `HeegaardFloer.HoldsForGenericPath.exists_path`: a property that holds for a generic path holds
  for some path.
-/

open Set FloerAnalysis

open scoped Manifold ContDiff

namespace HeegaardFloer.HoldsForGenericPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {h : ∃ J, IsNearlySymmetric a b B V g J}
  {P Q : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}

/-- The paths of a triple are the nearly symmetric paths. -/
theorem nearlySymmetricPaths_eq_setOf (h : ∃ J, IsNearlySymmetric a b B V g J) :
    nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} =
      {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} := by
  obtain ⟨K, hK⟩ := h
  refine Set.ext fun J => ⟨fun h => h.1, fun h => ⟨h, fun s hs => ⟨hK.1, ⟨?_, ?_⟩,
    fun _ _ => h.2.1 s hs, fun _ _ => h.2.2 s hs⟩⟩⟩
  · exact fun _ _ => h.1.1 s hs
  · exact h.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun a _ => ⟨hs, mem_univ _⟩

/-- Two properties that hold for a generic path hold together for a generic path. -/
theorem and_of_compactSpace [CompactSpace S] (hP : HoldsForGenericPath h P)
    (hQ : HoldsForGenericPath h Q) : HoldsForGenericPath h fun J => P J ∧ Q J := by
  obtain ⟨K, hK⟩ := id h
  have : BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) := by
    rw [nearlySymmetricPaths_eq_setOf h]
    exact baireSpace_isNearlySymmetricPathFor hK.1.2.2.1 hK.1.2.2.2.1
  obtain ⟨s, hs, hsd, hP⟩ := hP
  obtain ⟨t, ht, htd, hQ⟩ := hQ
  exact ⟨s ∩ t, hs.inter ht, hsd.inter_of_Gδ hs ht htd,
    fun J hJ => ⟨hP J hJ.1, hQ J hJ.2⟩⟩

/-- A property that holds for a generic path holds for some path. -/
theorem exists_path (hP : HoldsForGenericPath h P) : ∃ J, P J := by
  obtain ⟨K, hK⟩ := id h
  obtain ⟨s, -, hsd, hP⟩ := hP
  have : Nonempty (nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) := ⟨⟨fun _ => K, hK.2, fun _ _ => hK⟩⟩
  obtain ⟨J, hJ⟩ := hsd.nonempty
  exact ⟨_, hP J hJ⟩

end HeegaardFloer.HoldsForGenericPath
