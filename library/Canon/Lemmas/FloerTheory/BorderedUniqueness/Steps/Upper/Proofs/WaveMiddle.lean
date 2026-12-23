/-
Lemmas only: the middle paths of two waves on each side.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckCircles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Paths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop

/-!
# The middle paths of two waves

For waves on both sides the complex structure itself serves as the middle path of the right pair.
Its free discs have positive index, and every scaled product over it is the complex structure, at
regular paths near which the top is a cycle.

## Main results

* `FloerTheory.BorderedUniqueness.blockPath_complexStructurePath`: the scaled products over `i`.
* `FloerTheory.BorderedUniqueness.exists_middle_waves`: the middle paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **A scaled product over the complex structure** is the complex structure. -/
theorem blockPath_complexStructurePath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {dL dR : ℕ} {U W : Set S} (hU : IsOpen U) (hW : IsOpen W)
    (hd : Disjoint U W) (χ : SymmetricProductSpace S dL → ℝ) :
    blockPath hU hW hd χ (complexStructurePath (SymmetricProductSpace S dR)) =
      complexStructurePath (SymmetricProductSpace S (dL + dR)) := by
  funext s z
  refine (blockMap_eq_mulI hU hW hd fun _ => ?_).trans (ContinuousLinearMap.ext fun _ => rfl)
  rw [show Scaling.modelMap (complexStructurePath (SymmetricProductSpace S dR) s _) =
    Scaling.mulI (Fin dR → ℂ) from ContinuousLinearMap.ext fun _ => rfl, Scaling.scaleToI_mulI]

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The middle paths of two waves on each side**, of any slopes that differ. -/
theorem exists_middle_waves {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B) {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hG : IsBandFamily (fixedSide L H) G) {v v' s s' : ℝ} (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2)
    (hs : |s| < 1 / 2) (hs' : |s'| < 1 / 2) (hne : v ≠ v') (hne' : s ≠ s')
    {Qw : Set (GluedSurface L H)} (h : IsRightNode L H Qw (bandCurve G (s, 0)))
    (h' : IsRightNode L H Qw (bandCurve G (s', 0)))
    {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H B v (bandCurve G (s, 0)))}
    {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H B v' (bandCurve G (s', 0)))}
    {hxx : CurveFamily.Crosses (pushedWith L H B v (bandCurve G (s, 0)))
      (pushedWith L H B v' (bandCurve G (s', 0)))}
    {hcxx : CurveFamily.Crosses (S := GluedSurface L H) (bandCurve G (s, 0))
      (bandCurve G (s', 0))}
    (θt : Fin H.genus → GluedSurface L H) (hθ : θt = topPoint G (s, 0) (s', 0)) :
    ∀ A₁₂ : AnalyticData (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1
        (capped_of_node h' 0).1 hcxx),
      ∀ Nm ∈ 𝓝 (complexStructurePath
          (SymmetricProductSpace (GluedSurface L H) H.genus) :
          EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (GluedSurface L H) H.genus)),
      ∃ Jm : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (GluedSurface L H) H.genus),
        Jm ∈ Nm ∧ A₁₂.IsPath Jm ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
          ∀ w : Fin H.genus → ℂ, Jm t x w = Complex.I • w) ∧
        (∀ (g g' : (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1
            (capped_of_node h' 0).1 hcxx).Generator)
          (φ : WhitneyClass (torus (range ∘ bandCurve G (s, 0)))
            (torus (range ∘ bandCurve G (s', 0))) g.1 g'.1),
          IsWFree (range ∘ bandCurve G (s, 0)) (range ∘ bandCurve G (s', 0))
            (cappedBased L H 0).w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) Jm (torus (range ∘ bandCurve G (s, 0)))
            (torus (range ∘ bandCurve G (s', 0))) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
          ∃ μ, 1 ≤ μ ∧ IsMaslovIndex (range ∘ bandCurve G (s, 0))
            (range ∘ bandCurve G (s', 0)) φ μ) ∧
        ∀ χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ,
          ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
          (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) →
          let Pm : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
              (SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d) :=
            blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
              (disjoint_leftPart_rightPart L H) χ Jm
          ∀ (E : AnalyticData (withCircles hd hd' hxx))
            (θg : (withCircles hd hd' hxx).Generator),
            θg.1 = SymmetricProductSpace.mk (fun k =>
              Sum.elim (topPoint B (v, 0) (v', 0)) θt (upperIndex L H k)) → E.IsPath Pm →
          ∀ ON ∈ 𝓝 Pm, ∃ K ∈ ON, E.IsPath K ∧
            IsRegularBothWays (withCircles hd hd' hxx) K ∧
            (withCircles hd hd' hxx).hatDifferential K (Finsupp.single θg 1) = 0 := by
  intro A Nm hNm
  subst hθ
  refine ⟨_, mem_of_mem_nhds hNm, A.toNearlySymmetricData.isPath_complexStructurePath,
    fun _ _ _ _ _ => rfl,
    exists_one_le_index_wavePair hG (by linarith) (by linarith) hne' _ _ hcxx, ?_⟩
  intro χ _ _ _ Pm E θg hθg hE ON hON
  have hPm : Pm = complexStructurePath _ := blockPath_complexStructurePath _ _ _ χ
  rw [hPm] at hON
  obtain ⟨O, hO, htop⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventually_hatDifferential_pushedTop_eq_zero hB hG hv hv' hs hs' hne hne' E θg hθg)
  obtain ⟨K, hK, hp, hr⟩ := E.toNearlySymmetricData.exists_generic_near_complexStructure
    (holdsForGenericPath_isRegularBothWays E) (inter_mem hO hON)
  exact ⟨K, hK.2, hp, hr, htop ⟨hK.1, hp⟩⟩

end FloerTheory.BorderedUniqueness

end
