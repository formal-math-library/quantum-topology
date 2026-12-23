import Canon.Khovanov.BirthDeath
import Canon.Lemmas.Links3.Proofs.Khovanov.DiagramComplex
import Canon.Other.Proofs.LinkHomology.Khovanov.MorseMoves

/-!
# The death of a circle on the Khovanov chains

Some proofs give the chain map of the death of the last free circle of a link diagram by its matrix
on the generators: the counit at the label of that circle, where the smoothings and the other
labels agree. For a planar diagram it is the official chain map `KhovanovB.deathMap` of the code
read from the diagram, under the identification `Published3.Links.Khovanov.chainsEquiv` of the
chains.
-/

universe u

noncomputable section

open Canon.LinkHomology KhovanovB Diagram.PD TensorProduct

namespace Published3.Links.Khovanov

variable (D : Canon.LinkDiagram) (hD : D.IsPlanar)

/-- The enhanced states of the code read from a planar diagram, with one more circle, as the
generators of the diagram with one more circle. -/
def addCircleGenerator : EnhancedState (ofUnoriented D.toUnorientedDiagram hD).addLoop ≃
    KhovanovGenerator D.addCircle.toUnorientedDiagram :=
  generatorEquiv D.addCircle.toUnorientedDiagram hD

/-- The generators of an enhanced state of a planar diagram and of one of the diagram with one more
circle agree off the new circle exactly when the second state becomes the first when that circle
is forgotten. -/
theorem agreeOffNewCircle_generatorEquiv_iff
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD))
    (y : EnhancedState (ofUnoriented D.toUnorientedDiagram hD).addLoop) :
    AgreeOffNewCircle D (generatorEquiv _ hD x) (addCircleGenerator D hD y) ↔
      y.removeLoop = x := by
  rw [EnhancedState.eq_iff_label]
  refine and_congr trueSet_injective.eq_iff ?_
  have hd : ∀ d : Fin D.numCrossings × Fin 4,
      (addCircleGenerator D hD y).label
        (markedCircle (keptPoint D (.inl d)) (addCircleGenerator D hD y).state) =
      labelEquiv (y.removeLoop.label
        ((ofUnoriented D.toUnorientedDiagram hD).dartCircle y.removeLoop.state d)) :=
    fun d => (label_generatorEquiv D.addCircle.toUnorientedDiagram hD y d).trans
      (congrArg labelEquiv (EnhancedState.removeLoop_label_dartCircle y d).symm)
  have hl : ∀ l : Fin D.numFreeCircles,
      (addCircleGenerator D hD y).label
        (markedCircle (keptPoint D (.inr l)) (addCircleGenerator D hD y).state) =
      labelEquiv (y.removeLoop.label
        ((ofUnoriented D.toUnorientedDiagram hD).loopCircle y.removeLoop.state l)) :=
    fun l => label_generatorEquiv_inr D.addCircle.toUnorientedDiagram hD y l.castSucc
  refine Sum.forall.trans (and_congr (forall_congr' fun d => ?_) (forall_congr' fun l => ?_))
  · exact (Eq.congr (hd d) (label_generatorEquiv _ hD x d)).trans labelEquiv.injective.eq_iff
  · exact (Eq.congr (hl l) (label_generatorEquiv_inr _ hD x l)).trans labelEquiv.injective.eq_iff

/-- The value of the official death of the last free circle at an enhanced state: the chain at the
state where that circle has the label `x`. -/
theorem deathMap_apply {R : Type*} [CommRing R] (D : Diagram.PD)
    (f : EnhancedState D.addLoop → R) (x : EnhancedState D) :
    deathMap R D f x = f (x.addLoop true) := by
  obtain ⟨t, rfl⟩ := (circleTensor_bijective R D).2 f
  obtain ⟨y, z, rfl⟩ := exists_eq_tmul_one_add_tmul_eps R t
  have h : (circleTensorEquiv R D).symm (circleTensor R D
      (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps)) = y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps :=
    (circleTensorEquiv R D).symm_apply_apply _
  rw [circleTensor_add_apply_addLoop, if_pos rfl]
  simp only [deathMap, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  simp [counit]

/-- **The death of a circle.** The identification of the chains carries the map of the death of the
last free circle of a planar diagram to the official one. -/
theorem deathChains_agreement (R : Type u) [CommRing R]
    (v : KhovanovGenerator D.addCircle.toUnorientedDiagram → R) :
    chainsEquiv R D hD (deathChains R D v) =
      deathMap R (ofUnoriented D.toUnorientedDiagram hD) (chainsEquiv R D.addCircle hD v) := by
  funext x
  refine Eq.trans ?_ (deathMap_apply _ _ x).symm
  rw [chainsEquiv_apply]
  refine congrArg ((stateTwist _ hD x : R) * ·) ?_
  simp only [deathChains, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  change _ = v (addCircleGenerator D hD (x.addLoop true))
  have hlast : ∀ y : EnhancedState (ofUnoriented D.toUnorientedDiagram hD).addLoop,
      (addCircleGenerator D hD y).label (.inr (Fin.last D.numFreeCircles)) =
        labelEquiv y.loopLabel :=
    fun y => label_generatorEquiv_inr D.addCircle.toUnorientedDiagram hD y (Fin.last _)
  rw [← (addCircleGenerator D hD).sum_comp, EnhancedState.sum_addLoop,
    Finset.sum_eq_single x]
  · simp only [agreeOffNewCircle_generatorEquiv_iff, EnhancedState.removeLoop_addLoop, hlast,
      EnhancedState.loopLabel_addLoop]
    simp [labelEquiv, frobeniusCounit]
  · intro y _ hy
    simp only [agreeOffNewCircle_generatorEquiv_iff, EnhancedState.removeLoop_addLoop, if_neg hy,
      zero_mul, add_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Published3.Links.Khovanov
