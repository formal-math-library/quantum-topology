/-
Lemmas only: the model stabilisation keeps the groups of the bidegrees.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ModelStabilisation
import Canon.Lemmas.FloerAnalysis.MINUS.SpannedMoves
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.DiffeomorphismBidegrees

/-!
# The model stabilisation and the groups of the bidegrees

The generators of a rigid diagram and of its model at a point in the region of a basepoint
correspond, with equal differences of degrees and equal levels.  For a split path the signed counts
of the rigid discs that meet neither kind of points are the same (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 10.1), so the two diagrams
have the same groups of the bidegrees.

## Main results

* `FurtherNotions.SignedKnotFloer.isBigrading_modelGenerator_iff`: the bigradings correspond.
* `FurtherNotions.SignedKnotFloer.hasSameBidegreeGroups_model`: the groups, in both directions.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Stab FarFloer FarFloer.Signs
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {D : PointedDiagram} {z : Finset D.Surface} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = Metric.ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- The bigradings of a rigid diagram are those of its model. -/
theorem isBigrading_modelGenerator_iff (hR : IsRigid D z)
    (hz : Disjoint (c.coord 0).source (z : Set D.Surface)) {z₁ : Finset (ModelSurface c)}
    (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z) (N : D.Generator → ℤ × ℤ) :
    IsBigrading (modelDiagram D c hc hdis) z₁ (N ∘ (modelGenerator hc hdis).symm) ↔
      IsBigrading D z N := by
  have hlev := isLevel_modelGenerator_iff (hc := hc) (hdis := hdis) z z₁ hz₁ hz hR.notMem_range
    fun x => (N x).2
  refine ⟨fun h => ⟨fun x y m hm => ?_, hlev.1 h.level⟩,
    fun h => ⟨fun x' y' m hm => ?_, hlev.2 h.level⟩⟩
  · simpa using h.degree _ _ m ((hasDegreeDifference_modelGenerator_iff x y m).2 hm)
  · obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
    obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
    simpa using h.degree x y m ((hasDegreeDifference_modelGenerator_iff x y m).1 hm)

/-- **The model stabilisation** of a rigid diagram at a point in the region of a basepoint has the
same groups of the bidegrees as the diagram, in both directions. -/
theorem hasSameBidegreeGroups_model (hR : IsRigid D z)
    (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {z₁ : Finset (ModelSurface c)} (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
    (hR₁ : IsRigid (modelDiagram D c hc hdis) z₁) :
    HasSameBidegreeGroups ⟨D, z⟩ ⟨modelDiagram D c hc hdis, z₁⟩ ∧
      HasSameBidegreeGroups ⟨modelDiagram D c hc hdis, z₁⟩ ⟨D, z⟩ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hspan : (modelDiagram D c hc hdis).IsSpanned ↔ D.IsSpanned :=
    PointedDiagram.IsStabilisation.isSpanned_iff ((PointedDiagram.isStabilisation_iff _ _ _ _).2
      ⟨_, isStabilisation_modelDiagram D c hc hdis hz⟩)
  obtain ⟨A, A', o, o', h⟩ :=
    exists_signedCount_modelGenerator hR c hc hdis hz hreg hz₁ hp hp'
  have hbi := isBigrading_modelGenerator_iff (hc := hc) (hdis := hdis) hR hz hz₁
  have key : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧ ∀ N, IsBigrading D z N → ∀ b,
        Nonempty (bidegreeGroup D z o J N b ≃+ bidegreeGroup (modelDiagram D c hc hdis) z₁ o' J'
          (N ∘ (modelGenerator hc hdis).symm) b) := fun Good Good' hG hG' => by
    obtain ⟨J, J₁, hGJ, hJ₁, hJ₁r, hcount⟩ := h Good hG
    obtain ⟨J', hGJ', hJ', hJ'r⟩ := Grid.exists_and_of_holdsForGenericPath
      A'.toNearlySymmetricData hG'
      (A'.holdsForGenericPath_isPath_and (A'.holdsForGenericPath_isHatRegular hp hp'))
    refine ⟨J, J', hGJ, hGJ', fun N hN b => ?_⟩
    have e := nonempty_bidegreeGroup_addEquiv_of_entries (P := ⟨D, z⟩)
      (Q := ⟨modelDiagram D c hc hdis, z₁⟩) (o := o) (o' := o') (J := J) (J' := J₁) hN
      ((hbi N).2 hN) (modelGenerator hc hdis) (fun _ => 1)
      (fun x => congrArg N ((modelGenerator hc hdis).symm_apply_apply x))
      (fun x y => (hcount x y).trans (by rw [mul_one, Units.val_one, one_mul])) b
    exact ⟨e.some.trans (nonempty_bidegreeGroup_addEquiv_of_isRigid
      (P := ⟨modelDiagram D c hc hdis, z₁⟩) hR₁ hp hp' o' hJ₁ hJ₁r hJ' hJ'r ((hbi N).2 hN) b).some⟩
  refine ⟨fun hs => ⟨hspan.2 hs, carriesBidegrees_of_generic_pair (P := ⟨D, z⟩)
      (Q := ⟨modelDiagram D c hc hdis, z₁⟩) (carriesBidegrees_self _ hR)
      (carriesBidegrees_self _ hR₁) A A' fun Good Good' hG hG' => ?_⟩,
    fun hs => ⟨hspan.1 hs, carriesBidegrees_of_generic_pair
      (P := ⟨modelDiagram D c hc hdis, z₁⟩) (Q := ⟨D, z⟩) (carriesBidegrees_self _ hR₁)
      (carriesBidegrees_self _ hR) A' A fun Good' Good hG' hG => ?_⟩⟩
  · obtain ⟨J, J', hJ, hJ', hiso⟩ := key Good Good' hG hG'
    refine ⟨J, J', hJ, hJ', fun o₁ N' hN' => ?_⟩
    have he : (N' ∘ modelGenerator hc hdis) ∘ (modelGenerator hc hdis).symm = N' :=
      funext fun x => congrArg N' ((modelGenerator hc hdis).apply_symm_apply x)
    have hN := (hbi _).1 (he.symm ▸ hN')
    refine ⟨o, _, hN, fun b => ?_⟩
    have e := hiso _ hN b
    rw [he] at e
    exact ⟨e.some.trans (nonempty_bidegreeGroup_addEquiv_system
      (P := ⟨modelDiagram D c hc hdis, z₁⟩) hR₁ o' o₁ J' hN' b).some⟩
  · obtain ⟨J, J', hJ, hJ', hiso⟩ := key Good Good' hG hG'
    exact ⟨J', J, hJ', hJ, fun o₁ N hN => ⟨o', _, (hbi N).2 hN, fun b =>
      ⟨(hiso N hN b).some.symm.trans
        (nonempty_bidegreeGroup_addEquiv_system (P := ⟨D, z⟩) hR o o₁ J hN b).some⟩⟩⟩

end FurtherNotions.SignedKnotFloer

end
