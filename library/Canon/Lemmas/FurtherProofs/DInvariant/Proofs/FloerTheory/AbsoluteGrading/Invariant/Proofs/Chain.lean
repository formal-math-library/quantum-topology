import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Stabilisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Invariant.Proofs.Stages

/-!
# The degree along stages

Between two diagrams that the flavour `+` admits for a torsion structure runs a chain of stages
that it admits, hence admissible ones, one move apart.  Carrying, stabilising, isotopies and
slides give graded equivalence on the generators of the structure, so the two diagrams are graded
equivalent there: the invariance of `HF⁺` with a degree that the moves keep.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.areDegreeKeptEquivalentOn_of_isStrongStep`:
  one step.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.areDegreeKeptEquivalentOn_spinGenerators`:
  two admitted diagrams. -/

open scoped Manifold ContDiff ENNReal

open Set Function HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.FlavourLevels FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV

open FloerAnalysis.Isotopy

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {δ : PointedDegree} (hδ : IsMoveDegree δ)
  {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  (hs : HasTorsionChernClass (_root_.Manifold.Orientation.ofOther M.orientation) s)
  {A B : Stage M}

include hδ hs

/-- Carrying keeps the degree on the generators of a torsion structure. -/
theorem areDegreeKeptEquivalentOn_of_isCarried (h : Stage.IsCarried A B) (hA : IsSide A.side)
    (hAd : A.diagram.IsAdmissible) (hBd : B.diagram.IsAdmissible) :
    AreDegreeKeptEquivalentOn δ A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  obtain ⟨φ, hφ, himg⟩ := h.exists_isImageSet_spinSet
  exact areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism hδ A.k_eq_one φ hφ
    (Stage.isClassClosed_spinSet hA s) (Stage.isClassClosed_spinSet (h.isSide hA) s)
    (hasDomainAntichain_of_isAdmissible hAd _) (hasDomainAntichain_of_isAdmissible hBd _) (himg s)
    (isGradedSet_spinSet hs hA)

/-- Stabilising keeps the degree on the generators of a torsion structure. -/
theorem areDegreeKeptEquivalentOn_of_isBendStep (h : Stage.IsBendStep A B) (hA : IsSide A.side)
    (hAd : A.diagram.IsAdmissible) (hBd : B.diagram.IsAdmissible) :
    AreDegreeKeptEquivalentOn δ A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  obtain ⟨q, g, hg, hw, hq, hsets⟩ := h.exists_isStabilisedSet_spinSet hA
  exact areDegreeKeptEquivalentOn_of_isStabilisationMap hδ A.k_eq_one hAd hBd hg hw.symm hq
    (Stage.isClassClosed_spinSet hA s) (Stage.isClassClosed_spinSet (h.isSide hA) s) (hsets s)
    (isGradedSet_spinSet hs hA)

/-- Isotopies and slides keep the degree on the generators of a torsion structure. -/
theorem areDegreeKeptEquivalentOn_of_isCircleStep (h : Stage.IsCircleStep A B)
    (hA : IsSide A.side) (hAadm : A.diagram.IsAdmissible) (hBadm : B.diagram.IsAdmissible) :
    AreDegreeKeptEquivalentOn δ A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  obtain ⟨hside, e, hmap, hw, hmove⟩ := h
  have hd := MOV.d_eq_of_equiv e.toHomeomorph hw
  have hB : IsSide B.side := hside ▸ hA
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hfred : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 (3 : ℝ≥0∞) ∧
        HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 (3 : ℝ≥0∞) := fun _ Δ _ _ _ h₁ h₂ h₃ =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h₁ h₂ h₃ 1
  have htri := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface) =>
    Δ.holdsForGenericPaths_triangleFacts (z := u)
  have hk' := B.k_eq_one
  have hL := Stage.isStepLabel_spinTuples hB s
  have hG : IsGradedLabel B.diagram (B.spinTuples s) := isGradedLabel_spinTuples hs hB
  have hset := Stage.carriedSet_spinTuples (s := s) hside e hmap hw hd
  have hS : IsClassClosed A.diagram (carriedSet e hd (B.spinTuples s
      (carried e hd A.diagram.lower) (carried e hd A.diagram.upper))) :=
    hset ▸ Stage.isClassClosed_spinSet hA s
  have hgS : IsGradedSet A.diagram (carriedSet e hd (B.spinTuples s
      (carried e hd A.diagram.lower) (carried e hd A.diagram.upper))) :=
    hset ▸ isGradedSet_spinSet hs hA
  have hlast : (Subtype.val ⁻¹' B.spinTuples s B.diagram.lower B.diagram.upper :
      Set B.diagram.Generator) = B.spinSet s :=
    Set.ext fun _ => Stage.mem_spinTuples_lower_upper
  rw [← hset, ← hlast]
  have h₀ := areDegreeKeptEquivalentOn_carried hδ e hw hd A.k_eq_one hAadm hS
    (hL.closed _ _ (crosses_carried e hd)) hgS
  rcases hmove with ⟨Hl, Hu⟩ | ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact hG.areDegreeKeptEquivalentOn_of_isIsotopic hδ htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      hasLevelEnds e hw hd A.k_eq_one hAadm hBadm hL hS hgS Hl Hu
  · refine h₀.trans (hk'.symm ▸ Nat.one_pos) (hG.areDegreeKeptEquivalentOn_of_upperSlide hδ htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      hasLevelEnds
      (fun E E' z z' e hz _ _ hw hez hl hu =>
        HS.exists_slideQuadrupleModel hp hp' hfred (fun F F' y y' hy hF hF' g C C' =>
          Isotopy.areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
            MinusMoves.holdsForGenericPath_hatSquare htri
            (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g C C')
          e hz hw hez hl hu)
      hk' hL (Stage.respectsSlides_spinTuples hB s) _ (isDiagramFamily_lower B.diagram) _
      (isDiagramFamily_upper B.diagram) _ B.diagram.transverse
      (isAdmissible_carried e hw hd hAadm) hBadm
      ((range_carried e hd A.diagram.lower).symm.trans hl) (isSmoothHandleslide_cast hu hd))
  · refine h₀.trans (hk'.symm ▸ Nat.one_pos) (hG.areDegreeKeptEquivalentOn_of_lowerSlide hδ htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      hasLevelEnds
      (fun E E' z z' e hz _ _ hw hez hl hu =>
        HS.exists_slideQuadrupleModel hp hp' hfred (fun F F' y y' hy hF hF' g C C' =>
          Isotopy.areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
            MinusMoves.holdsForGenericPath_hatSquare htri
            (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g C C')
          e hz hw hez hl hu)
      hk' hL (Stage.respectsSlides_spinTuples_swap hB s) _ (isDiagramFamily_lower B.diagram) _
      (isDiagramFamily_upper B.diagram) _ B.diagram.transverse
      (isAdmissible_carried e hw hd hAadm) hBadm (isSmoothHandleslide_cast hl hd)
      ((range_carried e hd A.diagram.upper).symm.trans hu))

/-- **A move in either direction keeps the degree** on the generators of a torsion structure. -/
theorem areDegreeKeptEquivalentOn_of_isStrongStep
    (h : Stage.IsStrongStep (_root_.Manifold.Orientation.ofOther M.orientation) s A B)
    (hA : IsSide A.side) (hB : IsSide B.side) (hAd : A.diagram.IsAdmissible)
    (hBd : B.diagram.IsAdmissible) :
    AreDegreeKeptEquivalentOn δ A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  rcases h with (hc | hc | hc) | (hc | hc | hc)
  · exact areDegreeKeptEquivalentOn_of_isCarried hδ hs hc hA hAd hBd
  · exact areDegreeKeptEquivalentOn_of_isCircleStep hδ hs hc hA hAd hBd
  · exact areDegreeKeptEquivalentOn_of_isBendStep hδ hs hc.1 hA hAd hBd
  · exact (areDegreeKeptEquivalentOn_of_isCarried hδ hs hc hB hBd hAd).symm
  · exact (areDegreeKeptEquivalentOn_of_isCircleStep hδ hs hc hB hBd hAd).symm
  · exact (areDegreeKeptEquivalentOn_of_isBendStep hδ hs hc.1 hB hBd hAd).symm

/-- A diagram and the stage under it are graded equivalent. -/
theorem areDegreeKeptEquivalentOn_of_isDiagramOverStage
    {X : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}
    (h : IsDiagramOverStage X A) (hd : 0 < X.genus + 1 - 1) (hX : X.IsAdmissibleFor .plus s) :
    AreDegreeKeptEquivalentOn δ (pointed X hd) (X.spinGenerators s) A.diagram (A.spinSet s) := by
  obtain ⟨φ, hφ, himg⟩ := exists_diffeomorph_isImageSet_spinSet (s := s) h hd
  exact areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism hδ rfl φ hφ
    (isClassClosed_spinGenerators hd s) (Stage.isClassClosed_spinSet h.isSide s)
    (hasDomainAntichain_of_isAdmissible (isAdmissible_pointed hs X hd hX) _)
    (hasDomainAntichain_of_isAdmissible
      (isAdmissible_stage hs ((h.isAdmissibleFor_iff h.isSide).1 hX)) _)
    himg (isGradedSet_spinGenerators hs X hd)

omit hs in
/-- **Two diagrams that `+` admits for a torsion structure are graded equivalent** on its
generators. -/
theorem areDegreeKeptEquivalentOn_spinGenerators {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    {t : Manifold.VectorFieldClass (𝓡 3) Y} (ht : HasTorsionChernClass o t)
    (D D' : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (hD : D.IsAdmissibleFor .plus t) (hD' : D'.IsAdmissibleFor .plus t) :
    AreDegreeKeptEquivalentOn δ (pointed D hd) (D.spinGenerators t) (pointed D' hd')
      (D'.spinGenerators t) := by
  let N : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace N.carrier := inferInstanceAs (ConnectedSpace Y)
  suffices key : ∀ E : AnalyticDiagram o, Relation.ReflTransGen (IsStageStep N .plus t) D E →
      ∀ he : 0 < E.genus + 1 - 1, AreDegreeKeptEquivalentOn δ (pointed D hd) (D.spinGenerators t)
        (pointed E he) (E.spinGenerators t) from
    key D' (reflTransGen_isStageStep (M := N) (by omega) (by omega) hD hD') hd'
  have ht' : HasTorsionChernClass (_root_.Manifold.Orientation.ofOther N.orientation) t := ht
  intro E hE
  induction hE with
  | refl =>
    exact fun he => areDegreeKeptEquivalentOn_refl hδ rfl (isClassClosed_spinGenerators hd t)
      (hasDomainAntichain_of_isAdmissible (isAdmissible_pointed ht D hd hD) _)
      (isGradedSet_spinGenerators ht D hd)
  | @tail E E' _ hstep ih =>
    intro he
    obtain ⟨hEa, hE'a, A, B, hA, hB, hAB⟩ := hstep
    have hdE : 0 < E.genus + 1 - 1 := by have := hA.genus_pos; omega
    exact (ih hdE).trans Nat.one_pos
      ((areDegreeKeptEquivalentOn_of_isDiagramOverStage hδ ht' hA hdE hEa).trans
        (A.k_eq_one.symm ▸ Nat.one_pos)
        ((areDegreeKeptEquivalentOn_of_isStrongStep hδ ht' hAB hA.isSide hB.isSide
          (isAdmissible_stage ht' ((hA.isAdmissibleFor_iff hA.isSide).1 hEa))
          (isAdmissible_stage ht' ((hB.isAdmissibleFor_iff hB.isSide).1 hE'a))).trans
            (B.k_eq_one.symm ▸ Nat.one_pos)
            (areDegreeKeptEquivalentOn_of_isDiagramOverStage hδ ht' hB he hE'a).symm))

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
