/-
The tuples of one structure for related families of circles on the surface of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageTuples
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Reading
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.LiftPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# Tuples of one structure

Families of circles on the surface of a diagram that are related to its lower and to its upper
circles form a diagram of the same manifold.  So each of their generators has one `Spin^c`
structure, and the index of a loop there is the pairing of its domain with the first Chern class.

## Main results

* `FurtherProofs.FloerNaturality.isPairedSystem_spinTuples`: the tuples of one structure.
-/

open Set Function Filter Topology Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Manifold3 FloerAnalysis.Isotopy FloerAnalysis.MOV
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {s t : X.SpinClass} {B : AnalyticDiagram X.orientation}
  {hd : 0 < B.genus + 1 - 1} {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface}

variable (B hd) in
/-- The stage of a diagram of positive genus. -/
abbrev diagramStage : Stage X.toClosed :=
  Stage.ofDiagram (D := AnalyticBridge.pointed B hd) (ι := B.inclusion) rfl B.isDiagram

/-- It is at a side. -/
theorem isSide_diagramStage : MOV.IsSide (diagramStage B hd).side :=
  Stage.isSide_ofDiagram (M := X.toClosed) (D := AnalyticBridge.pointed B hd) (ι := B.inclusion) rfl
    B.isDiagram

/-- The circles of the diagram are systems of circles. -/
theorem isSystem_diagram (hd : 0 < B.genus + 1 - 1) :
    IsSystem {B.basepoint} B.lower ∧ IsSystem {B.basepoint} B.upper := by
  rw [← show range (AnalyticBridge.pointed B hd).w = {B.basepoint} from range_const]
  exact ⟨(isDiagramFamily_iff_isSystem rfl).1 (isDiagramFamily_lower (AnalyticBridge.pointed B hd)),
    (isDiagramFamily_iff_isSystem rfl).1 (isDiagramFamily_upper (AnalyticBridge.pointed B hd))⟩

/-- Families related to circles that bound discs bound discs. -/
theorem boundsDiscs_of_areEquivalentFamilies {H : Set X.carrier}
    (hH : ∀ q, (diagramStage B hd).map q ∈ H) (ha : IsSystem {B.basepoint} a)
    (hb : IsSystem {B.basepoint} b) (h : (diagramStage B hd).BoundsDiscs H a)
    (hab : AreEquivalentFamilies B.basepoint a b) : (diagramStage B hd).BoundsDiscs H b := by
  have hw : range (AnalyticBridge.pointed B hd).w = {B.basepoint} := range_const
  have : CompactSpace B.Surface := (AnalyticBridge.pointed B hd).isOfType.compactSpace
  have hfam : ∀ {c : Fin (B.genus + 1 - 1) → Circle → B.Surface}, IsSystem {B.basepoint} c →
      IsDiagramFamily (AnalyticBridge.pointed B hd) c := fun hc =>
    (isDiagramFamily_iff_isSystem rfl).2 (hw.symm ▸ hc)
  obtain ⟨δ, hδ, hδs, hj⟩ := exists_systemsJoined ha hab
  refine Stage.BoundsDiscs.of_range_eq (A := diagramStage B hd) ?_ (hfam hδs) (hfam hb) hδ
  clear hδ
  induction hj with
  | refl => exact h
  | tail _ hs ih =>
    obtain ⟨h1, h2, h3 | h3⟩ := hs
    · exact (ih h1).of_isotopy hH (hfam h1) (hfam h2) h3
    · exact (ih h1).of_handleslide hH (hfam h1) (hfam h2) h3

/-- The two closed sides are the handlebodies of the diagram. -/
theorem diagramStage_sides :
    closure (diagramStage B hd).side = B.lowerBody ∧ (diagramStage B hd).sideᶜ = B.upperBody := by
  have h := B.isDiagram.complexStructure.isHeegaardSplitting
  refine ⟨(MOV.closure_interior_fst (M := X.toClosed) h).1, ?_⟩
  show (interior B.lowerBody)ᶜ = B.upperBody
  rw [MOV.interior_fst_eq h, compl_compl]

/-- Two families of circles related to the lower and the upper circles of the diagram `B`. -/
structure IsRelatedPair (hd : 0 < B.genus + 1 - 1)
    (a b : Fin (B.genus + 1 - 1) → Circle → B.Surface) : Prop extends IsPair hd a b where
  /-- The lower circles are related. -/
  lower_rel : AreEquivalentFamilies B.basepoint B.lower a
  /-- The upper circles are related. -/
  upper_rel : AreEquivalentFamilies B.basepoint B.upper b

namespace IsRelatedPair

variable (h : IsRelatedPair hd a b)
include h

/-- They bound discs in the two handlebodies. -/
theorem boundsDiscs : (diagramStage B hd).BoundsDiscs (closure (diagramStage B hd).side) a ∧
    (diagramStage B hd).BoundsDiscs (diagramStage B hd).sideᶜ b := by
  have hw : range (AnalyticBridge.pointed B hd).w = {B.basepoint} := range_const
  have hfam : ∀ {c : Fin (B.genus + 1 - 1) → Circle → B.Surface},
      IsDiagramFamily (AnalyticBridge.pointed B hd) c → IsSystem {B.basepoint} c := fun hc =>
    hw ▸ (isDiagramFamily_iff_isSystem rfl).1 hc
  have hA := (diagramStage B hd).placed
  exact ⟨boundsDiscs_of_areEquivalentFamilies (diagramStage B hd).map_mem_sides.1
      (hfam (isDiagramFamily_lower (AnalyticBridge.pointed B hd))) (hfam h.lower) hA.lower_null
      h.lower_rel,
    boundsDiscs_of_areEquivalentFamilies (diagramStage B hd).map_mem_sides.2
      (hfam (isDiagramFamily_upper (AnalyticBridge.pointed B hd))) (hfam h.upper) hA.upper_null
      h.upper_rel⟩

/-- The stage of the two families. -/
abbrev stage : Stage X.toClosed :=
  (diagramStage B hd).withFamilies h.lower h.upper h.crosses h.boundsDiscs.1 h.boundsDiscs.2

/-- **They form a diagram of the manifold.** -/
theorem isPointed : IsPointedHeegaardDiagram B.genus 1 B.lowerBody B.upperBody
    (fun i => B.inclusion ∘ a i) (fun i => B.inclusion ∘ b i) fun _ => B.inclusion B.basepoint := by
  have h1 := (h.stage.isComplexHeegaardDiagram (isSide_diagramStage (hd := hd))).isPointed
  have h2 := diagramStage_sides (B := B) (hd := hd)
  rw [← h2.1, ← h2.2]
  exact h1

/-- **Each generator has one structure.** -/
theorem existsUnique_mem_spinTuples {x : B.SymProduct}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) : ∃! t, x ∈ spinTuples t B a b := by
  have h1 := Stage.existsUnique_mem_spinSet (A := h.stage) (isSide_diagramStage (hd := hd)) ⟨x, hx⟩
  have h2 := diagramStage_sides (B := B) (hd := hd)
  refine (existsUnique_congr fun t => ?_).1 h1
  show (∃ p : Fin (B.genus + 1 - 1) → B.Surface, SymmetricProductSpace.mk p = x ∧
    IsGeneratorSpinClass (closure (diagramStage B hd).side) (diagramStage B hd).sideᶜ
      (fun i => B.inclusion ∘ a i) (fun i => B.inclusion ∘ b i) (B.inclusion B.basepoint)
      (B.inclusion ∘ p) t) ↔ _
  rw [h2.1, h2.2]
  rfl

/-- **Classes of discs keep the structure.** -/
theorem isClassClosed (s : X.SpinClass) :
    FlavourLevels.IsClassClosed h.diagram {x | x.1 ∈ spinTuples s B a b} := by
  have h1 := Stage.isClassClosed_spinSet (A := h.stage) (isSide_diagramStage (hd := hd)) s
  have h2 := diagramStage_sides (B := B) (hd := hd)
  have e : h.stage.spinSet s = {x | x.1 ∈ spinTuples s B a b} := by
    ext x
    show (∃ p : Fin (B.genus + 1 - 1) → B.Surface, SymmetricProductSpace.mk p = x.1 ∧
      IsGeneratorSpinClass (closure (diagramStage B hd).side) (diagramStage B hd).sideᶜ
        (fun i => B.inclusion ∘ a i) (fun i => B.inclusion ∘ b i) (B.inclusion B.basepoint)
        (B.inclusion ∘ p) s) ↔ _
    rw [h2.1, h2.2]
    rfl
  exact e ▸ h1

end IsRelatedPair

variable {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}

/-- Generators have one structure when each structure of the first is one of the second. -/
private theorem mem_spinTuples_iff_of_forall {a' b' : Fin (B.genus + 1 - 1) → Circle → B.Surface}
    (h : IsRelatedPair hd a b) (h' : IsRelatedPair hd a' b') {x v : B.SymProduct}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hv : v ∈ torus (range ∘ a') ∩ torus (range ∘ b'))
    (hxv : ∀ t, x ∈ spinTuples t B a b → v ∈ spinTuples t B a' b') :
    x ∈ spinTuples s B a b ↔ v ∈ spinTuples s B a' b' := by
  refine ⟨hxv s, fun hs => ?_⟩
  obtain ⟨t, ht, -⟩ := h.existsUnique_mem_spinTuples hx
  exact (h'.existsUnique_mem_spinTuples hv).unique (hxv t ht) hs ▸ ht

/-- **The tuples of one structure** are a system paired with its Chern function. -/
theorem isPairedSystem_spinTuples (hχ : IsChernFunction B.inclusion X.orientation s χ) :
    IsPairedSystem (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper
      (spinTuples s B) where
  closed h _ _ hab h1 h2 := IsRelatedPair.isClassClosed (hd := hd)
    ⟨⟨h.isDiagramFamily _, h.isDiagramFamily _, h.crosses _ _ hab⟩, h1, h2⟩ s
  mem_upper := by
    intro N c h a b b' hab hbb hab' h1 h2 h3 y hy x v hψ
    have hr : IsRelatedPair hd (c a) (c b) :=
      ⟨⟨h.isDiagramFamily _, h.isDiagramFamily _, h.crosses _ _ hab⟩, h1, h2⟩
    have hr' : IsRelatedPair hd (c a) (c b') :=
      ⟨⟨h.isDiagramFamily _, h.isDiagramFamily _, h.crosses _ _ hab'⟩, h1, h3⟩
    refine mem_spinTuples_iff_of_forall hr hr' x.2 v.2 ?_
    rintro t ⟨p, hp, hpt⟩
    obtain ⟨t', ⟨q, hq, hqt⟩, -⟩ := hr'.existsUnique_mem_spinTuples v.2
    obtain ⟨e, he⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isLocalFrameOn X.orientation
    have hC := B.isDiagram.complexStructure
    exact ⟨q, hq, isGeneratorSpinClass_of_torsion (T := h.multi) (i := a) he
      B.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ hC.contMDiff hC.isEmbedding
      hC.injective_mfderiv hC.range_eq rfl 0 hab hbb hab'
      ((windingSpan_eq_of_areEquivalentFamilies h2).symm.trans
        (windingSpan_eq_of_areEquivalentFamilies h3)) hy (p := p) (q := q)
      (by rw [hp, hq]; exact hψ) hpt hqt⟩
  mem_lower := by
    intro N c h a' a b haa hab hab' h1 h2 h3 y hy x v ⟨ψ⟩
    have hr : IsRelatedPair hd (c a) (c b) :=
      ⟨⟨h.isDiagramFamily _, h.isDiagramFamily _, h.crosses _ _ hab⟩, h2, h3⟩
    have hr' : IsRelatedPair hd (c a') (c b) :=
      ⟨⟨h.isDiagramFamily _, h.isDiagramFamily _, h.crosses _ _ hab'⟩, h1, h3⟩
    refine mem_spinTuples_iff_of_forall hr hr' x.2 v.2 ?_
    rintro t ⟨p, hp, hpt⟩
    obtain ⟨t', ⟨q, hq, hqt⟩, -⟩ := hr'.existsUnique_mem_spinTuples v.2
    obtain ⟨e, he⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isLocalFrameOn X.orientation
    have hC := B.isDiagram.complexStructure
    have hy' := (swapGenerator_mem_torsionGenerators_iff (D := h.multi) 0 haa).2 hy
    obtain ⟨u, -⟩ := Quot.exists_rep ψ
    have h := isGeneratorSpinClass_swap <| isGeneratorSpinClass_of_torsion
      (T := h.multi) (i := b) he
      ((union_comm _ _).trans B.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ)
      hC.contMDiff hC.isEmbedding hC.injective_mfderiv (hC.range_eq.trans (inter_comm _ _)) rfl 0
      hab.symm haa.symm hab'.symm ((windingSpan_eq_of_areEquivalentFamilies h2).symm.trans
        (windingSpan_eq_of_areEquivalentFamilies h1)) hy' (p := p) (q := q) (by
        rw [hp, hq]
        exact ⟨rotateClass (rotateClass (Quot.mk _ ⟨_, HS.isWhitneyTriangle_comp_conjDisk u.2⟩))⟩)
      (isGeneratorSpinClass_swap hpt) (isGeneratorSpinClass_swap hqt)
    exact ⟨q, hq, SmoothEulerStructure.conj_conj_of_boundaryless t ▸ h⟩
  pairing := by
    intro N c h a b hab h1 h2 x hx φ μ g hμ hg F G v u L hF hG hL hv
    have hr : IsRelatedPair hd (c a) (c b) :=
      ⟨⟨h.isDiagramFamily _, h.isDiagramFamily _, h.crosses _ _ hab⟩, h1, h2⟩
    have hC := B.isDiagram.complexStructure
    have hsm : ∀ n k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c n k (Circle.exp θ) :=
      fun n k => (h.multi.curve_isSmoothEmbedding n k).contMDiff.comp contMDiff_circleExp
    have hmem : ∀ {n : Fin N} {U : CutFamily B.Surface (Fin (B.genus + 1 - 1))},
        U.union = circleSet (c n) → ∀ q,
          B.inclusion q ∈ circleSet (fun i => B.inclusion ∘ c n i) ↔ q ∈ U.union := fun e q => by
      rw [circleSet_comp, hC.isEmbedding.injective.mem_set_image, e]
    obtain ⟨-, hk⟩ := FloerTheory.TriangleEdges.hasChernPairing_loop hr.isPointed X.orientation
      hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq (h.multi.isCurveFamily_curve a)
      (h.multi.isCurveFamily_curve b) (h.crosses a b hab) (hsm a) (hsm b) x.2 hx hμ hg
    exact (hχ.eq_of_lift hC.isEmbedding.continuous hC.range_eq (hmem hF) (hmem hG)
      (exists_crossingCharts (h.multi.isCurveFamily_curve a) (h.multi.isCurveFamily_curve b)
        (h.crosses a b hab) hF hG) hk hL fun q hq => by
          rw [hC.isEmbedding.injective.extend_apply, hv q hq]
          push_cast
          rfl).1

end FurtherProofs.FloerNaturality
