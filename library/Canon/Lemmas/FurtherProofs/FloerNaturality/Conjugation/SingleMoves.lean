/-
The maps of continuations, stabilisations and identifications of generators under conjugation.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli
import Canon.Lemmas.HeegaardFloer.Conjugation.LongNeck
import Canon.Lemmas.HeegaardFloer.Conjugation.Tautological
import Canon.Lemmas.Supplements.Conjugation.PathComplexes
import Canon.Lemmas.Supplements.StripFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.ConjugateMaps

/-!
# Conjugation and the maps of moves without triangles

The conjugate of a regular family over the strip is regular and counts the same strips.  So the
conjugate of a continuation map is a continuation map for the conjugate paths.  As the conjugate of
a stabilisation appends the same crossing, the conjugate of its map is that of the conjugate
stabilisation.  The map `[x, i] ↦ [x, i]` between the generators of two diagrams that are identified
gives the map of the same kind between their conjugates.

## Main results

* `FurtherProofs.FloerNaturality.isContinuationChainMap_conjugate`: continuation maps.
* `FurtherProofs.FloerNaturality.isStabilisationChainMap_conjugate`: maps of stabilisations.
* `FurtherProofs.FloerNaturality.conjugateMap_sameGenerators`: the maps `[x, i] ↦ [x, i]`.
-/

open Set
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hs : SmoothEulerStructure.conj s = s')
  {n m : FloerVertex X f s}

/-- **The map `[x, i] ↦ [x, i]`** corresponds to the one of the identification of the conjugate
surfaces. -/
theorem conjugateMap_sameGenerators (h : n.diagram.Surface ≃ₜ m.diagram.Surface) :
    conjugateMap hs (sameGenerators f s h : n.Chains →ₗ[ZMod 2] m.Chains) =
      sameGenerators f s' (D := conjugateDiagram n.diagram) (D' := conjugateDiagram m.diagram)
        (conjugateSurfaceMap h (conjugateHomeomorph n.diagram) (conjugateHomeomorph m.diagram)) :=
  conjugateMap_levelMap hs fun x y x' y' hx hy i => by
    classical
    exact if_congr (and_congr_right' (carries_conjugateSurfaceMap_iff hx hy)) rfl rfl

/-- A continuation map corresponds to that of the conjugate family. -/
theorem conjugateMap_continuationChainMap {J : n.diagram.StructurePath}
    (hJ : J ∈ FloerAnalysis.GenericPaths n.diagram)
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1))}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) K) :
    conjugateMap hs (m := { n with path := J, mem_generic := hJ })
        (continuationChainMap n.diagram f s K) =
      continuationChainMap (conjugateDiagram n.diagram) f s'
        (conjFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K) := by
  rw [continuationChainMap_eq_levelMap, continuationChainMap_eq_levelMap]
  refine conjugateMap_levelMap hs fun x y x' y' hx hy i => ?_
  have H := isConjugateCurves_conjugateDiagram n.diagram
  have ex := (carries_iff_eq (conjugateHomeomorph n.diagram) x.1.1 x'.1.1).1 hx
  have ey := (carries_iff_eq (conjugateHomeomorph n.diagram) y.1.1 y'.1.1).1 hy
  have e := continuationCount_symHomeomorph H n.diagram.basepoint hK
    (isAlmostComplexFamily_conjFamily H.anti hK) (intertwinesConjugateFamily_conjFamily H.anti K)
    x.1.1 y.1.1 i
  exact ((congrArg₂ (fun a b => continuationCount _ _ _ (conjFamily H.anti K) a b i)
    ex ey).symm).trans e

/-- The conjugate of a family for a continuation map is one between the conjugate paths. -/
theorem isStripFamily_conjFamily {D : AnalyticDiagram X.orientation} {J J' : D.StructurePath}
    {T : ℝ} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
      J J' T K) :
    IsStripFamily (range ∘ (conjugateDiagram D).lower) (range ∘ (conjugateDiagram D).upper)
      (conjugateDiagram D).marked (conjugateDiagram D).nearDiagonal (conjugateDiagram D).metric univ
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J') T
      (conjFamily (isAntiBiholomorphic_conjugateHomeomorph D) K) := by
  obtain ⟨U', -, -, hK'⟩ := (isConjugateTriple_conjugateDiagram D).exists_isStripFamily_conjFamily
    (J₀' := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
    (J₁' := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J')
    (fun _ _ => rfl) (fun _ _ => rfl) isOpen_univ (mem_univ _) hK
  exact ⟨hK'.1, fun r hr t => ⟨⟨(hK'.2 r hr t).1.1, mem_univ _⟩, (hK'.2 r hr t).2⟩⟩

/-- **Conjugation carries continuation maps to continuation maps.** -/
theorem isContinuationChainMap_conjugate {J : n.diagram.StructurePath}
    {hJ : J ∈ FloerAnalysis.GenericPaths n.diagram}
    {φ : n.Chains →ₗ[ZMod 2] FloerVertex.Chains { n with path := J, mem_generic := hJ }}
    (hφ : IsContinuationChainMap n J hJ φ) :
    IsContinuationChainMap (conjugateVertex hs n)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J)
      (FloerAnalysis.GenericPaths.conjPath_mem hJ) (conjugateMap hs φ) := by
  obtain ⟨U, hU, T, K, hK, hreg, hhom⟩ := hφ
  obtain ⟨U', hU', hUU'⟩ := hU.conjugate
  have hK' := isStripFamily_conjFamily (Supplements.isStripFamily_univ hK)
  refine ⟨U', hU', T, conjFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K,
    ⟨hK'.1, fun r hr t => ⟨⟨(hK'.2 r hr t).1.1,
      hUU' _ (hK.2 (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ t).1.2⟩, (hK'.2 r hr t).2⟩⟩,
    (isConjugateCurves_conjugateDiagram n.diagram).isRegularStripFamily_conjFamily hK.1 hreg, ?_⟩
  have h := areHomotopic_conjugateMap hs hhom
  rw [conjugateMap_continuationChainMap hs hJ hK.1] at h
  exact h

variable {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : m.diagram.StructurePath}

/-- The conjugate of a stretched stabilisation is one. -/
theorem isStretchedStabilisation_conjugate (h : IsStretchedStabilisation K ε m.diagram J') :
    IsStretchedStabilisation K.conjugate ε (conjugateDiagram m.diagram)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) J') := by
  obtain ⟨hg, hε, h, hh⟩ := h
  exact ⟨hg, hε, _, hh.conjugate hg (isConjugateDiagram_conjugateDiagram m.diagram)
    (intertwinesPaths_conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) J')⟩

/-- **Conjugation carries the maps of stabilisations to those of the conjugate ones.** -/
theorem isStabilisationChainMap_conjugate (hg : m.diagram.genus = n.diagram.genus + 1)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsStabilisationChainMap n m K ε J' φ) :
    IsStabilisationChainMap (conjugateVertex hs n) (conjugateVertex hs m) K.conjugate ε
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) J') (conjugateMap hs φ) := by
  obtain ⟨hε, h, _, σ, hh, rfl, hσ, T, L, hL, hreg, hhom⟩ := hφ
  have hL' := isStripFamily_conjFamily hL
  obtain ⟨σ', hσ'⟩ := Supplements.exists_inducesOnHomology_conjugate hs (conj_symm hs)
    (isConjugate_conjugateVertex hs n) (isConjugate_conjugateVertex hs m)
    (Supplements.isAlmostComplexPath_of_isStripFamily hL)
    (Supplements.isAlmostComplexPath_of_isStripFamily hL') (intertwinesPaths_conjPath _ J')
    (conjugateMap_comp_conjugationIso hs _) hσ
  have e := conjugateMap_levelMap hs (c' := pointCoefficient fun x' y' =>
    K.conjugate.AppendsCrossing ⟨ε, hε⟩ (conjugateSurfaceMap h (toConj (K.ConnectedSum ⟨ε, hε⟩))
      (conjugateHomeomorph m.diagram)) x'.1.1 y'.1.1) fun x y x' y' hx hy i => by
    classical
    exact if_congr (and_congr_right' (StabilisationDatum.appendsCrossing_conjugate_iff hx hy))
      rfl rfl
  refine ⟨hε, _, _, σ', hh.conjugate hg (isConjugateDiagram_conjugateDiagram m.diagram)
      (intertwinesPaths_conjPath _ J'), e, hσ', T,
    conjFamily (isAntiBiholomorphic_conjugateHomeomorph m.diagram) L, hL',
    (isConjugateCurves_conjugateDiagram m.diagram).isRegularStripFamily_conjFamily hL.1 hreg, ?_⟩
  exact (congrArg ((conjugateVertex hs n).AreHomotopic (conjugateVertex hs m) _)
    ((conjugateMap_comp hs (m := m) _ _).trans
      (congrArg (· ∘ₗ _) (conjugateMap_continuationChainMap hs m.mem_generic hL.1)))).mp
    (areHomotopic_conjugateMap hs hhom)

end FurtherProofs.FloerNaturality

end
