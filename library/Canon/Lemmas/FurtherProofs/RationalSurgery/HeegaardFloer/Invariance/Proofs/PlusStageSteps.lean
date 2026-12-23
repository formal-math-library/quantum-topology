/-
Counts of plus on the generators of one structure along the chain between two diagrams.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinModelInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.StageSlides
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.StageSteps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.StageSpinSets
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Proofs.RationalGrading

/-!
# Plus equivalence along stages of a rational homology sphere

The diagrams of a rational homology sphere have no periodic domains, so each stage at a side is
admissible.  A carried stage has the image of the set of generators of a structure, a stabilised
one the set over it, and the tuples of a structure are a label that isotopies and slides keep.
So the counts on the generators of one structure of any two diagrams are equivalent up to every
multiplicity by maps that pass the relative degrees: Theorem 1.1 of Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, for `HF⁺` with its
grading.

## Main results

* `FloerAnalysis.RationalGrading.isAdmissible_pointed`: the pointed diagram is admissible.
* `FloerAnalysis.MOV.Stage.arePlusEquivalentOn_of_isStrongStep`: one step.
* `HeegaardFloer.arePlusEquivalentOn_spinGenerators`: two diagrams of one manifold.
-/

open scoped Manifold ContDiff ENNReal
open Set Function FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.MOV
  FurtherProofs.RationalSurgery.FloerAnalysis.MOV FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels Canon
open HeegaardFloer FurtherProofs.RationalSurgery.HeegaardFloer
open HeegaardFloer.CurveFamily FloerAnalysis.Isotopy
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.RationalGrading

/-- **The pointed diagram of a diagram of a rational homology sphere is admissible.** -/
theorem isAdmissible_pointed {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) : (pointed D hd).IsAdmissible :=
  fun φ hφ _ p hp => periodic_null hY D hd φ hφ p hp.2

end FurtherProofs.RationalSurgery.FloerAnalysis.RationalGrading

namespace FurtherProofs.RationalSurgery.HeegaardFloer.IsDiagramOverStage

open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {X : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A : Stage M}

/-- A stage under a diagram is at a side. -/
theorem isSide (h : IsDiagramOverStage X A) : IsSide A.side := by
  obtain ⟨B, hB, hXB, -⟩ := exists_stage_isDiagramOverStage X h.genus_pos
  rwa [compl_injective (h.2.2.1.symm.trans hXB.2.2.1)]

/-- **A diagram of a rational homology sphere and the stage under it are plus equivalent** on the
generators of a structure. -/
theorem arePlusEquivalentOn (h : IsDiagramOverStage X A)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (hd : 0 < X.genus + 1 - 1)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    ArePlusEquivalentOn A.diagram (A.spinSet s) (pointed X hd) (X.spinGenerators s) := by
  obtain ⟨φ, hφ, he⟩ := h.exists_pointedDiffeomorphism h.isSide hd
  refine (arePlusEquivalentOn_of_isPointedDiffeomorphism hasPlusPersistence rfl
    (RationalGrading.isAdmissible_pointed hM X hd) φ hφ (isClassClosed_spinGenerators hd s)
    (Stage.isClassClosed_spinSet h.isSide s) fun hdd x y q hx hy => ?_).symm
  exact h.mem_spinGenerators_iff (x := x) (y := y) hx.symm hy.symm (finCongr hdd) fun k => he _

end FurtherProofs.RationalSurgery.HeegaardFloer.IsDiagramOverStage

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis.MOV.Stage
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

omit [ConnectedSpace M.carrier] in
/-- **A stage at a side of a rational homology sphere is admissible.** -/
theorem isAdmissible_diagram (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hA : IsSide A.side) : A.diagram.IsAdmissible := by
  obtain ⟨X, hX⟩ := exists_isDiagramOverStage A hA
  have hd : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  obtain ⟨φ, hφ, -⟩ := hX.exists_pointedDiffeomorphism hA hd
  obtain ⟨σ, -, hl, hu, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one φ hφ
    (show (Beltrami.Deformation.ofDiffeomorph φ hφ.1).weight 1 = 1 from Real.smoothTransition.one)
  exact Transport.isAdmissible_map hl hu hw
    ((Beltrami.Deformation.ofDiffeomorph φ hφ.1).isAdmissible_diagramAt
      (RationalGrading.isAdmissible_pointed hM X hd) 1)

variable (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)

include hM

/-- Carrying keeps the counts on the sets of a structure. -/
theorem IsCarried.arePlusEquivalentOn (h : IsCarried A B) (hA : IsSide A.side) :
    ArePlusEquivalentOn A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  obtain ⟨φ, hφ, himg⟩ := h.exists_isImageSet_spinSet
  exact arePlusEquivalentOn_of_isPointedDiffeomorphism hasPlusPersistence A.k_eq_one
    (isAdmissible_diagram hM hA) φ hφ (isClassClosed_spinSet hA s)
    (isClassClosed_spinSet (h.isSide hA) s) (himg s)

/-- Stabilising keeps the counts on the sets of a structure. -/
theorem IsBendStep.arePlusEquivalentOn (h : IsBendStep A B) (hA : IsSide A.side) :
    ArePlusEquivalentOn A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  obtain ⟨q, g, hg, hw, hq, hsets⟩ := h.exists_isStabilisedSet_spinSet hA
  exact arePlusEquivalentOn_of_isStabilisationMap hasPlusModelInvarianceOn A.k_eq_one
    (isAdmissible_diagram hM hA) hg hw.symm hq (isClassClosed_spinSet hA s)
    (isClassClosed_spinSet (h.isSide hA) s) (hsets s)

omit hM [ConnectedSpace M.carrier] in
/-- **The generators carried to the label of the second surface** are those of the structure. -/
theorem carriedSet_spinTuples (hside : B.side = A.side)
    (e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface) (hmap : B.map ∘ e = A.map)
    (hw : e '' range A.diagram.w = range B.diagram.w) (hd : A.diagram.d = B.diagram.d) :
    carriedSet e hd (B.spinTuples s (carried e hd A.diagram.lower) (carried e hd A.diagram.upper))
      = A.spinSet s := by
  have hla := isDiagramFamily_carried e hw hd (isDiagramFamily_lower A.diagram)
  have hua := isDiagramFamily_carried e hw hd (isDiagramFamily_upper A.diagram)
  have hl : B.BoundsDiscs (closure B.side) (carried e hd A.diagram.lower) := fun i => by
    obtain ⟨F, hF, hFc⟩ := A.placed.lower_null (Fin.cast hd.symm i)
    exact ⟨F, hside ▸ hF, fun ζ u h => (hFc ζ u h).trans (congrFun hmap _).symm⟩
  have hu : B.BoundsDiscs B.sideᶜ (carried e hd A.diagram.upper) := fun i => by
    obtain ⟨F, hF, hFc⟩ := A.placed.upper_null (Fin.cast hd.symm i)
    exact ⟨F, hside ▸ hF, fun ζ u h => (hFc ζ u h).trans (congrFun hmap _).symm⟩
  set W := B.withFamilies hla hua (crosses_carried e hd) hl hu with hW
  have key : ∀ (x : A.diagram.Generator) (q : Fin A.diagram.d → A.diagram.Surface),
      x.1 = SymmetricProductSpace.mk q → ∀ y : W.diagram.Generator,
      y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast hd.symm i))) →
        (y ∈ W.spinSet s ↔ x ∈ A.spinSet s) := by
    intro x q hx y hy
    obtain ⟨-, ⟨m, rfl⟩, hm⟩ := hw.ge (mem_range_self (Fin.cast B.k_eq_one.symm 0))
    have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
    rw [mem_spinSet_iff hx.symm, mem_spinSet_iff_of_range_eq (A := W) hy.symm
      (finCongr hd.symm) (finCongr hd.symm) (finCongr hd.symm)
      (α := fun i => A.map ∘ A.diagram.lower i) (β := fun i => A.map ∘ A.diagram.upper i)
      (y := A.map ∘ q)
      (fun i => congrArg range (funext fun u => congrFun hmap _))
      (fun i => congrArg range (funext fun u => congrFun hmap _))
      (fun k => congrFun hmap _) (Fin.cast B.k_eq_one.symm 0)]
    rw [Subsingleton.elim (Fin.cast A.k_eq_one.symm 0) m]
    show IsGeneratorSpinClass (closure B.side) B.sideᶜ _ _
      (B.map (B.diagram.w (Fin.cast B.k_eq_one.symm 0))) _ s ↔ _
    rw [← hm, hside, show B.map (e (A.diagram.w m)) = A.map (A.diagram.w m) from congrFun hmap _]
  ext x
  obtain ⟨q₀, hq₀, hx₀⟩ := x.2.1
  obtain ⟨q₁, hq₁, hx₁⟩ := x.2.2
  have hmk : ∀ q q' : Fin A.diagram.d → A.diagram.Surface,
      SymmetricProductSpace.mk q = SymmetricProductSpace.mk q' →
      SymmetricProductSpace.mk (fun i => e (q (Fin.cast hd.symm i))) =
        SymmetricProductSpace.mk (S := B.diagram.Surface) (d := B.diagram.d)
          (fun i => e (q' (Fin.cast hd.symm i))) := fun q q' h => by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨((finCongr hd.symm).trans σ).trans (finCongr hd), funext fun i => by simp [hσ]⟩
  have hxm : SymmetricProductSpace.mk (fun i => e (q₀ (Fin.cast hd.symm i))) ∈
      torus (range ∘ carried e hd A.diagram.lower) ∩ torus (range ∘ carried e hd A.diagram.upper) :=
    ⟨⟨_, fun i => by
        obtain ⟨u, hu⟩ := hq₀ (Fin.cast hd.symm i)
        exact ⟨u, congrArg e hu⟩, rfl⟩,
      ⟨_, fun i => by
        obtain ⟨u, hu⟩ := hq₁ (Fin.cast hd.symm i)
        exact ⟨u, congrArg e hu⟩, (hmk q₀ q₁ (hx₀.trans hx₁.symm)).symm⟩⟩
  refine ⟨fun h => ?_, fun h q hq => ?_⟩
  · obtain ⟨_, _, _, h'⟩ := (mem_spinTuples_iff hla hua (crosses_carried e hd)).1 (h q₀ hx₀.symm)
    exact (key x q₀ hx₀.symm _ rfl).1 h'
  · have hy := hmk q q₀ (hq.symm.trans hx₀.symm)
    rw [hy]
    exact (mem_spinTuples_iff hla hua (crosses_carried e hd)).2
      ⟨hl, hu, hxm, (key x q₀ hx₀.symm _ rfl).2 h⟩

/-- Isotopies and slides keep the counts on the sets of a structure. -/
theorem IsCircleStep.arePlusEquivalentOn (h : IsCircleStep A B) (hA : IsSide A.side) :
    ArePlusEquivalentOn A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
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
  have hAadm := isAdmissible_diagram hM hA
  have hBadm := isAdmissible_diagram hM hB
  have hk' := B.k_eq_one
  have hL := isStepLabel_spinTuples hB s
  have hset := carriedSet_spinTuples (s := s) hside e hmap hw hd
  have hS : IsClassClosed A.diagram (carriedSet e hd (B.spinTuples s
      (carried e hd A.diagram.lower) (carried e hd A.diagram.upper))) :=
    hset ▸ isClassClosed_spinSet hA s
  have hlast : (Subtype.val ⁻¹' B.spinTuples s B.diagram.lower B.diagram.upper :
      Set B.diagram.Generator) = B.spinSet s := Set.ext fun _ => mem_spinTuples_lower_upper
  rw [← hset, ← hlast]
  have h₀ := arePlusEquivalentOn_carried e hw hd A.k_eq_one hAadm hS
    (hL.closed _ _ (crosses_carried e hd))
  rcases hmove with ⟨Hl, Hu⟩ | ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact hL.arePlusEquivalentOn_of_isIsotopic htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      hasLevelEnds e hw hd A.k_eq_one hAadm hBadm hS Hl Hu
  · refine h₀.trans (hk'.symm ▸ Nat.one_pos) (hL.arePlusEquivalentOn_of_upperSlide htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      (fun E E' z z' e hz _ _ hw hez hl hu =>
        HS.exists_slideQuadrupleModel hp hp' hfred (fun F F' y y' hy hF hF' g C C' =>
          Isotopy.areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
            MinusMoves.holdsForGenericPath_hatSquare htri
            (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g C C')
          e hz hw hez hl hu)
      hasLevelEnds hk' (respectsSlides_spinTuples hB s) _ (isDiagramFamily_lower B.diagram) _
      (isDiagramFamily_upper B.diagram) _ B.diagram.transverse
      (isAdmissible_carried e hw hd hAadm) hBadm
      ((range_carried e hd A.diagram.lower).symm.trans hl) (isSmoothHandleslide_cast hu hd))
  · refine h₀.trans (hk'.symm ▸ Nat.one_pos) (hL.arePlusEquivalentOn_of_lowerSlide htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      (fun E E' z z' e hz _ _ hw hez hl hu =>
        HS.exists_slideQuadrupleModel hp hp' hfred (fun F F' y y' hy hF hF' g C C' =>
          Isotopy.areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
            MinusMoves.holdsForGenericPath_hatSquare htri
            (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g C C')
          e hz hw hez hl hu)
      hasLevelEnds hk' (respectsSlides_spinTuples_swap hB s) _ (isDiagramFamily_lower B.diagram) _
      (isDiagramFamily_upper B.diagram) _ B.diagram.transverse
      (isAdmissible_carried e hw hd hAadm) hBadm (isSmoothHandleslide_cast hl hd)
      ((range_carried e hd A.diagram.upper).symm.trans hu))

/-- **A move in either direction keeps the counts on the sets of a structure.** -/
theorem arePlusEquivalentOn_of_isStrongStep
    (h : IsStrongStep (_root_.Manifold.Orientation.ofOther M.orientation) s A B)
    (hA : IsSide A.side) (hB : IsSide B.side) :
    ArePlusEquivalentOn A.diagram (A.spinSet s) B.diagram (B.spinSet s) := by
  rcases h with (hc | hc | hc) | (hc | hc | hc)
  · exact hc.arePlusEquivalentOn hM hA
  · exact hc.arePlusEquivalentOn hM hA
  · exact hc.1.arePlusEquivalentOn hM hA
  · exact (hc.arePlusEquivalentOn hM hB).symm
  · exact (hc.arePlusEquivalentOn hM hB).symm
  · exact (hc.1.arePlusEquivalentOn hM hB).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open FurtherProofs.RationalSurgery

/-- **Any two diagrams of a rational homology sphere are plus equivalent** on the generators of
each structure. -/
theorem arePlusEquivalentOn_spinGenerators {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D D' : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ArePlusEquivalentOn (pointed D hd) (D.spinGenerators s) (pointed D' hd')
      (D'.spinGenerators s) := by
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  suffices key : ∀ E : AnalyticDiagram o, Relation.ReflTransGen (IsStageStep M .plus s) D E →
      ∀ he : 0 < E.genus + 1 - 1, ArePlusEquivalentOn (pointed D hd) (D.spinGenerators s)
        (pointed E he) (E.spinGenerators s) from
    key D' (reflTransGen_isStageStep (M := M) (by omega) (by omega)
      (RationalGrading.isAdmissibleFor hY D .plus s)
      (RationalGrading.isAdmissibleFor hY D' .plus s)) hd'
  intro E hE
  induction hE with
  | refl =>
    exact fun he => arePlusEquivalentOn_refl rfl (isClassClosed_spinGenerators hd s)
      (hasDomainAntichain_of_isAdmissible (RationalGrading.isAdmissible_pointed hY D hd) _)
  | @tail E E' _ hstep ih =>
    intro he
    obtain ⟨-, -, A, B, hA, hB, hAB⟩ := hstep
    have hdE : 0 < E.genus + 1 - 1 := by have := hA.genus_pos; omega
    exact (ih hdE).trans Nat.one_pos ((hA.arePlusEquivalentOn hY hdE s).symm.trans
      (A.k_eq_one.symm ▸ Nat.one_pos) ((Stage.arePlusEquivalentOn_of_isStrongStep hY hAB
        hA.isSide hB.isSide).trans (B.k_eq_one.symm ▸ Nat.one_pos)
          (hB.arePlusEquivalentOn hY he s)))

end FurtherProofs.RationalSurgery.HeegaardFloer

end
