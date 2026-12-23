/-
Configurations of round discs as embeddings of planes in planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Configurations
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscComposition
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.FramedDiscs
import Canon.Published2.DiscEmbeddings.LittleDisks

/-!
# Configurations of round discs as embeddings of planes

The proofs see planes as open unit discs, so that a configuration of round discs in unit discs gives
an embedding of planes in planes.  On the unit discs this is the official embedding of discs of the
framed little discs operad.  For little disks in one disc, which are not turned, it is the official
embedding of planes.

## Main results

* `Published2.Links.FactorizationHomology.embedding_spreadConfig`
* `Published2.Links.FactorizationHomology.spreadConfig_ofLittle`
-/

noncomputable section

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology.Bridge _root_.FactorizationHomology.Disk2Op
open Canon OpenPartialHomeomorph Operad

variable {s r k : ℕ}

/-- **Round discs as planes.**  For every configuration of round discs the embedding of planes in
the proofs is the official embedding of open unit discs, the plane being identified with the open
unit disc by `x ↦ x / √(1 + ‖x‖²)`. -/
theorem embedding_spreadConfig (c : DiscConfiguration s r) (i : Fin s)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (FramedDiscs.homeomorph s r c).1.embedding rotation
        (⟨i, (FramedDiscs.homeomorph s r c).2 i⟩, Homeomorph.unitBall (planeCoords.symm p)) =
      ((spreadConfig c).index i,
        Homeomorph.unitBall (planeCoords.symm ((spreadConfig c).map i p))) := by
  rw [← FramedDiscs.toFun_eq]
  refine Prod.ext rfl (Subtype.ext ?_)
  have h := squeeze_spreadMap (c.scale_ne_zero i) (c.inside i) (planeCoords.symm p)
  rw [squeeze_one_eq] at h
  refine h.symm.trans ?_
  exact congrArg (fun z => ((Homeomorph.unitBall z : Metric.ball (0 : ℂ) 1) : ℂ))
    (planeCoords.symm_apply_apply _).symm

/-- **Little disks as planes.**  For every configuration of little disks in one disc, which are not
turned, the embedding of planes in the proofs is the official one. -/
theorem spreadConfig_ofLittle (c : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) k) :
    spreadConfig (ofLittle (c.map planeCoords.symm.toLinearIsometry)) =
      DiscEmbeddings.ofLittleDisks c := by
  have h₁ (z : ℂ) : planeCoords (univUnitBall.symm z) = univUnitBall.symm (planeCoords z) := by
    change planeCoords ((√(1 - ‖z‖ ^ 2))⁻¹ • z) = (√(1 - ‖planeCoords z‖ ^ 2))⁻¹ • planeCoords z
    rw [map_smul, planeCoords.norm_map]
  have h₂ (p : EuclideanSpace ℝ (Fin 2)) :
      squeeze 1 (planeCoords.symm p) = planeCoords.symm (univUnitBall p) := by
    rw [squeeze, one_smul, planeCoords.symm.norm_map, ← map_smul]
    rfl
  refine PlanesEmbedding.ext' rfl (funext₂ fun i p => (h₁ _).trans (congrArg _ ?_))
  rw [h₂]
  change planeCoords (planeCoords.symm (c.1 i).centre +
    ((c.1 i).radius : ℂ) * planeCoords.symm (univUnitBall p)) = _
  rw [← Complex.real_smul, ← map_smul, ← map_add, planeCoords.apply_symm_apply, add_comm]

end Published2.Links.FactorizationHomology
