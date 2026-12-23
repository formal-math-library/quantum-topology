/-
The discs of long necks are solutions on the strip with bounds.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscFacts
import Canon.Lemmas.FurtherProofs.NeckTriangles.NearTimes
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedStrips

/-!
# The discs of a long neck on the strip

The path of a model of a long neck consists of structures of the neck, and its discs with the bounds
of the neck are maps of the strip of the kind whose confinement is known from that of their outer
parts.

## Main results

* `FurtherTheory.FloerNaturality.isNeckStructure_of_isNeckModel`: the structures.
* `FurtherTheory.FloerNaturality.isNeckStrip_neckDisc`: the discs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FurtherProofs.NeckTriangles

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)}

section Model

variable {t : ℝ} {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

/-- The coordinate of a model is that of a long neck. -/
theorem isNeckCoordinate_of_isNeckModel : IsNeckCoordinate S.coord B t c β :=
  ⟨hM.pos, hM.lt_half, hM.shrunk, hM.point_eq, hM.cutoff⟩

/-- The path of a model consists of structures of a long neck. -/
theorem isNeckStructure_of_isNeckModel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsNeckStructure S.coord K χ t c β A'.metric (J s) (J' s) :=
  ⟨hM.eq_I_band s hs, hM.eq_split s hs, hM.collapse s hs, hM.sum_dbar s hs⟩

/-- The sum in the torus is holomorphic near the crossings, off the puncture. -/
theorem hasHolomorphicSum_of_isNeckModel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasHolomorphicSum S.coord O ((torusCoordinates.coord 0).symm '' closedBall 0 3) t c β (J' s) :=
  hM.sum_holomorphic s hs

/-- A disc of a model solves the equations of its path. -/
theorem solvesAt_stripForm_of_isNeckModel {x y : (modelDiagram D c hc hdis).Generator}
    {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ) {w : ℂ}
    (hw : Complex.equivRealProdCLM w ∈ Pinch.openStrip) :
    SolvesAt (J' w.re) (stripForm u ∘ Complex.equivRealProdCLM) w :=
  solvesAt_of_isStripSolution (hM.isStripSolution_stripForm hu) ⟨mem_univ _, hw⟩
    fun ξ => A'.sq_apply_of_isPath hM.isPath _ (Ioo_subset_Icc_self hw.1) _ ξ

end Model

variable {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ} {t δ ε : ℝ}

/-- **The discs of long necks** are solutions on the strip with the bounds of a neck. -/
theorem isNeckStrip_neckDisc (U : NeckDisc S B K χ O x y k M t δ ε)
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) (hε : ε < Real.pi / 4)
    (hmult : ∀ p ∈ (oldMap U.c).source,
      p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w S.index) →
      IsClassMultiplicity (range ∘ (modelDiagram D U.c U.target U.disjoint).lower)
        (range ∘ (modelDiagram D U.c U.target U.disjoint).upper) (oldMap U.c p) U.class'
        (k S.index)) :
    IsNeckStrip J S.coord B x.1 y.1 (k S.index) U.centre δ t U.c U.β (stripForm U.disc) := by
  have hM := U.isNeckModel
  have hsol := hM.isStripSolution_stripForm U.mem_moduliSpace
  have hedge : ∀ (z : ℝ × ℝ), stripForm U.disc z ∈
      torus (range ∘ (modelDiagram D U.c U.target U.disjoint).lower) ∪
        torus (range ∘ (modelDiagram D U.c U.target U.disjoint).upper) → ∀ r,
      IsOuterNeckTuple U.c S.coord U.β t r (stripForm U.disc z) := fun z hz r =>
    have h := hM.isOuterTuple_of_mem_torus (r := r) hz
    ⟨h.split, h.near, h.notMem⟩
  refine ⟨isNeckCoordinate_of_isNeckModel hM, StripDisc.continuousOn_stripForm _,
    ⟨K, χ, U.data.metric, fun w => J w.re, fun w => U.path w.re, fun w hw => ?_⟩,
    fun r s => ⟨hedge _ (Or.inr (hsol.edge_zero s (mem_univ _))) r,
      hedge _ (Or.inl (hsol.edge_one s (mem_univ _))) r⟩,
    U.split_and_near, U.isStripSolution_outer hχ, U.tendsto_outer.1, U.tendsto_outer.2,
    fun q hq hlo hhi => ?_,
    ⟨U.lift, U.continuousOn_lift, U.proj_lift, U.dirichlet_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hε)⟩⟩
  · have hs : w.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hw.1
    exact ⟨isNeckStructure_of_isNeckModel hM hs,
      solvesAt_stripForm_of_isNeckModel hM U.mem_moduliSpace hw⟩
  · have hqo : q ∈ (oldMap U.c).source := hM.shrunk.mem_oldMap_source fun h => by
      linarith [h.2, hM.radii.2.2.1, hM.four_mul_le, pow_pos hM.pos 5, pow_pos hM.pos 20]
    have hband : oldMap U.c q ∈ neckBand U.c S.coord (t ^ 4) 2 :=
      (oldMap_mem_neckBand_iff hqo).2 ⟨hq, hlo, hhi⟩
    have hoff := notMem_of_mem_offCurves
      (neckBand_offCurves (hc := U.target) (hdis := U.disjoint) hband)
    obtain ⟨-, hW, hcls, -⟩ := id U.mem_moduliSpace
    obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le
      (S := (modelDiagram D U.c U.target U.disjoint).Surface)
      (V := {y : SymmetricProductSpace (modelDiagram D U.c U.target U.disjoint).Surface
        (modelDiagram D U.c U.target U.disjoint).d |
          ∃ a ∈ points y, a ∈ neckBand U.c S.coord (t ^ 4) 2})
      (Bubble.isOpen_setOf_exists_mem (S := (modelDiagram D U.c U.target U.disjoint).Surface)
        (isOpen_neckBand _ _))
      hoff.1 hoff.2 (fun p ⟨j, hj⟩ => ⟨_, mem_points_mk.2 ⟨j, hj⟩, hband⟩)
      (hmult q hqo (S.source_subset hq)) hW hcls
      (Bubble.IsHolomorphicIn.of_mem_moduliSpace
        (S := (modelDiagram D U.c U.target U.disjoint).Surface)
        (fun s hs y' ⟨a, ha, hab⟩ v => hM.eq_I_band s hs y' ⟨a, ha, Or.inr hab⟩ v)
        U.mem_moduliSpace)
    exact ⟨hfin, by exact_mod_cast hle⟩

end FurtherTheory.FloerNaturality

end
