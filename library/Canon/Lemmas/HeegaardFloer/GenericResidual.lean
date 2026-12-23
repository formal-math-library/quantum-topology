import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Generic paths and countable intersections of open dense sets

On a compact Riemann surface the paths of nearly symmetric structures form a Baire space.  So a
property holds for a generic path as soon as the paths with the property contain a countable
intersection of open dense sets, which need not be asked to be dense.

## Main result

* `HeegaardFloer.holdsForGenericPath_iff_exists_forall_isOpen_dense`.
-/

open Set
open scoped Manifold ContDiff Topology

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The paths of nearly symmetric structures on a compact surface form a Baire space. -/
theorem baireSpace_nearlySymmetricPaths [CompactSpace S]
    (h : ∃ J, IsNearlySymmetric a b B V g J) :
    BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) := by
  obtain ⟨K, hK⟩ := h
  have hpaths : nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F} =
        {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} :=
    Set.ext fun J => ⟨fun h => h.1, fun h => ⟨h, fun s hs => ⟨hK.1,
      ⟨fun _ _ => h.1.1 s hs, h.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
        fun a _ => ⟨hs, mem_univ _⟩⟩, fun _ _ => h.2.1 s hs, fun _ _ => h.2.2 s hs⟩⟩⟩
  rw [hpaths]
  exact FloerAnalysis.baireSpace_isNearlySymmetricPathFor hK.1.2.2.1 hK.1.2.2.2.1

/-- **Generic paths in the sense of Baire.**  On a compact surface a property holds for a generic
path of nearly symmetric structures if and only if the set of the paths with the property contains
the intersection of countably many open dense subsets of the space of all these paths. -/
theorem holdsForGenericPath_iff_exists_forall_isOpen_dense [CompactSpace S]
    (h : ∃ J, IsNearlySymmetric a b B V g J)
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop} :
    HoldsForGenericPath h P ↔ ∃ U : ℕ → Set (nearlySymmetricPaths SymmetricProductSpace.mk V g
        {F | IsNearlySymmetric a b B V g F}),
      (∀ k, IsOpen (U k) ∧ Dense (U k)) ∧ ∀ J ∈ ⋂ k, U k, P J.1 := by
  have := baireSpace_nearlySymmetricPaths h
  constructor
  · rintro ⟨G, hG, hd, hP⟩
    obtain ⟨U, hU, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hG
    exact ⟨U, fun k => ⟨hU k, hd.mono (iInter_subset _ k)⟩, hP⟩
  · rintro ⟨U, hU, hP⟩
    exact ⟨_, .iInter_of_isOpen fun k => (hU k).1,
      dense_iInter_of_isOpen (fun k => (hU k).1) fun k => (hU k).2, hP⟩

end HeegaardFloer
