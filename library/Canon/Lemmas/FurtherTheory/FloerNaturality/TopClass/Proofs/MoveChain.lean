/-
The torsion generators of two pairs of joined systems have equivalent counts, with degrees kept.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TorsionLabel
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.SystemChain
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundSystem
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# Chains of moves on torsion generators

On a surface with one basepoint let two pairs of systems of circles be admissible, and let the
systems of the first be joined to those of the second by isotopies and handleslides off the
basepoint.  Then the counts on their torsion generators are equivalent up to every multiplicity by
maps that keep the degree.  In between, the other system is wound round the two systems of a step,
so that all the diagrams are admissible.

## Main results

* `FurtherTheory.FloerNaturality.isDiagramFamily_iff_isSystem`: the circles of diagrams.
* `FurtherTheory.FloerNaturality.areDegreeKeptEquivalentOn_of_systemsJoined`: the chain.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Isotopy
  FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {a a' c c' : Fin D.d → Circle → D.Surface}

/-- With one basepoint the families of circles of diagrams are the systems off it. -/
theorem isDiagramFamily_iff_isSystem (hk : D.k = 1) :
    IsDiagramFamily D c ↔ MOV.IsSystem (range D.w) c := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let m : Fin D.k := ⟨0, by omega⟩
  constructor
  · intro h
    refine ⟨h.isSmoothEmbedding, h.disjoint, fun i => disjoint_right.2 ?_,
      isPreconnected_of_forall (D.w m) fun p hp => ?_⟩
    · rintro _ ⟨j, rfl⟩ hj
      exact h.w_notMem j (mem_iUnion.2 ⟨i, hj⟩)
    · obtain ⟨j, hj, -⟩ := h.component p hp
      exact ⟨connectedComponentIn (Manifold3.circleSet c)ᶜ p, connectedComponentIn_subset _ _,
        Subsingleton.elim j m ▸ hj, mem_connectedComponentIn hp,
        isPreconnected_connectedComponentIn⟩
  · intro h
    have hw : ∀ j, D.w j ∉ Manifold3.circleSet c := fun j hj => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hj
      exact disjoint_left.1 (h.disjoint_avoid i) hi (mem_range_self j)
    exact ⟨h.isSmoothEmbedding, h.disjoint, hw, fun p hp => ⟨m,
      h.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl (hw m),
      fun _ _ => Subsingleton.elim _ _⟩⟩

variable {δ : PointedDegree} (hδ : IsMoveDegree δ) (hk : D.k = 1)

include hδ hk in
/-- **One move.**  An isotopy of both systems, or a slide of the second one, keeps degrees on
torsion generators. -/
theorem areDegreeKeptEquivalentOn_of_move (ha : IsDiagramFamily D a) (ha' : IsDiagramFamily D a')
    (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a' c') (hD : (withCircles ha hc hx).IsAdmissible)
    (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (h : (IsSmoothCircleIsotopy (range D.w) a a' ∧ IsSmoothCircleIsotopy (range D.w) c c') ∨
      (range (range ∘ a) = range (range ∘ a') ∧ IsSmoothHandleslide (range D.w) c c')) :
    AreDegreeKeptEquivalentOn δ (withCircles ha hc hx) (Subtype.val ⁻¹' torsionLabel D a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' torsionLabel D a' c') := by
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
  have hgr : IsGradedLabel D (torsionLabel D) := isGradedLabel_torsionLabel hk
  rcases h with ⟨Ha, Hc⟩ | ⟨hl, hu⟩
  · exact hgr.areDegreeKeptEquivalentOn_of_familyIsotopy hδ htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      hasLevelEnds hk (isStepLabel_torsionLabel hk) ha hc hx hD ha' hc' hx' hD' Ha Hc
  · exact hgr.areDegreeKeptEquivalentOn_of_upperSlide hδ htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      hasLevelEnds
      (fun E E' z z' e hz _ _ hw hez hl hu =>
        HS.exists_slideQuadrupleModel hp hp' hfred (fun F F' y y' hy hF hF' g C C' =>
          Isotopy.areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
            MinusMoves.holdsForGenericPath_hatSquare htri
            (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g C C')
          e hz hw hez hl hu)
      hk (isStepLabel_torsionLabel hk) (respectsSlides_torsionLabel hk) ha ha' hc hc' hx hx' hD hD'
      hl hu

/-- A system is isotopic to one that makes admissible pairs with two given systems. -/
theorem exists_wound_two (hk : D.k = 1) (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') :
    ∃ (v : Fin D.d → Circle → D.Surface) (hv : IsDiagramFamily D v)
      (hx : CurveFamily.Crosses v c) (hx' : CurveFamily.Crosses v c'),
      IsSmoothCircleIsotopy (range D.w) a v ∧ (withCircles hv hc hx).IsAdmissible ∧
        (withCircles hv hc' hx').IsAdmissible := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let m : Fin D.k := ⟨0, by omega⟩
  have hw : range D.w = {D.w m} := by
    ext x
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ congrArg D.w (Subsingleton.elim j m), fun h => ⟨m, h.symm⟩⟩
  have hs := fun {b : Fin D.d → Circle → D.Surface} (h : IsDiagramFamily D b) =>
    hw ▸ (isDiagramFamily_iff_isSystem hk).1 h
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha.isSmoothEmbedding ha.disjoint
  have hα : ∀ i, MOV.IsSystem {D.w m} (![c, c'] i) := fun i => by
    fin_cases i
    exacts [hs hc, hs hc']
  obtain ⟨v, F', Q, hv, hiso, hF', -, hx, -, -, hQ, hQv, hpaths⟩ :=
    exists_wound (finite_singleton (D.w m)) rfl (hs ha) hα finite_empty hF 1
  have hadm : ∀ i, Manifold3.IsAdmissibleDiagram univ v (![c, c'] i) (range D.w) := fun i => by
    rw [hw]
    exact (HasWindingPaths.isAdmissibleDiagram (hα i) (hv) (hx i) hF'
      (disjoint_compl_left.mono_right (subset_iUnion (fun i => Manifold3.circleSet (![c, c'] i)) i))
      hQ hQv hpaths one_pos).2
  exact ⟨v, (isDiagramFamily_iff_isSystem hk).2 (hw.symm ▸ hv), crosses_swap (hx 0),
    crosses_swap (hx 1), hw.symm ▸ hiso, hadm 0, hadm 1⟩

/-- **Moves of the second system.**  From an admissible pair a chain of moves of the second system
and an isotopy of the first one lead to an admissible pair with degrees kept on torsion
generators. -/
theorem areDegreeKeptEquivalentOn_of_upperChain (hδ : IsMoveDegree δ) (hk : D.k = 1)
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hD : (withCircles ha hc hx).IsAdmissible) (hj : MOV.SystemsJoined (range D.w) c c')
    (ha' : IsDiagramFamily D a') (hc' : IsDiagramFamily D c') (hx' : CurveFamily.Crosses a' c')
    (hD' : (withCircles ha' hc' hx').IsAdmissible) (Ha : IsSmoothCircleIsotopy (range D.w) a a') :
    AreDegreeKeptEquivalentOn δ (withCircles ha hc hx) (Subtype.val ⁻¹' torsionLabel D a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' torsionLabel D a' c') := by
  have hpos : 0 < D.k := hk ▸ Nat.one_pos
  induction hj generalizing a' with
  | refl =>
    exact areDegreeKeptEquivalentOn_of_move hδ hk ha ha' hc hc' hx hx' hD hD'
      (.inl ⟨Ha, ((isDiagramFamily_iff_isSystem hk).1 hc).isSmoothCircleIsotopy rfl⟩)
  | @tail e e' _ hs ih =>
    have he := (isDiagramFamily_iff_isSystem hk).2 hs.1
    obtain ⟨v, hv, xv, xv', hav, hDv, hDv'⟩ := exists_wound_two hk ha he hc'
    have hstill := ((isDiagramFamily_iff_isSystem hk).1 hv).isSmoothCircleIsotopy (γ' := v) rfl
    have h₁ := ih hv he xv hDv hav
    have h₂ := areDegreeKeptEquivalentOn_of_move hδ hk hv hv he hc' xv xv' hDv hDv'
      (hs.2.2.imp (fun h => ⟨hstill, h⟩) fun h => ⟨rfl, h⟩)
    have h₃ := areDegreeKeptEquivalentOn_of_move hδ hk hv ha' hc' hc' xv' hx' hDv' hD'
      (.inl ⟨MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hav) Ha,
        hs.2.1.isSmoothCircleIsotopy rfl⟩)
    exact AreDegreeKeptEquivalentOn.trans (D' := withCircles hv hc' xv') hpos
      (AreDegreeKeptEquivalentOn.trans (D' := withCircles hv he xv) hpos h₁ h₂) h₃

/-- **Moves of both systems.**  Two admissible pairs of joined systems have equivalent counts on
their torsion generators, with degrees kept. -/
theorem areDegreeKeptEquivalentOn_of_systemsJoined (hδ : IsMoveDegree δ) (hk : D.k = 1)
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hD : (withCircles ha hc hx).IsAdmissible) (ha' : IsDiagramFamily D a')
    (hc' : IsDiagramFamily D c') (hx' : CurveFamily.Crosses a' c')
    (hD' : (withCircles ha' hc' hx').IsAdmissible) (hja : MOV.SystemsJoined (range D.w) a a')
    (hjc : MOV.SystemsJoined (range D.w) c c') :
    AreDegreeKeptEquivalentOn δ (withCircles ha hc hx) (Subtype.val ⁻¹' torsionLabel D a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' torsionLabel D a' c') := by
  have hs := fun {b : Fin D.d → Circle → D.Surface} (h : IsDiagramFamily D b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  obtain ⟨v, hv, xv, -, hav, hDv, -⟩ := exists_wound_two hk ha hc' hc'
  have h₁ := areDegreeKeptEquivalentOn_of_upperChain hδ hk ha hc hx hD hjc hv hc' xv hDv hav
  have h₂ := areDegreeKeptEquivalentOn_of_upperChain hδ hk hc' hv (crosses_swap xv)
    (Duality.isAdmissible_dual _ hDv)
    (.head ⟨hs hv, hs ha, .inl (MOV.isSmoothCircleIsotopy_symm hav)⟩ hja) hc' ha' (crosses_swap hx')
    (Duality.isAdmissible_dual _ hD') ((hs hc').isSmoothCircleIsotopy rfl)
  rw [torsionLabel_comm v c', torsionLabel_comm a' c'] at h₂
  exact AreDegreeKeptEquivalentOn.trans (D' := withCircles hv hc' xv) (hk ▸ Nat.one_pos) h₁
    (AreDegreeKeptEquivalentOn.of_dual hδ (D := withCircles hv hc' xv)
      (D' := withCircles ha' hc' hx') hk hk (isGradedLabel_torsionLabel hk hv hc' xv)
      (isGradedLabel_torsionLabel hk ha' hc' hx') h₂)

end FurtherTheory.FloerNaturality

end
