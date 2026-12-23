import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.QCohDescentPresentable
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.EquivalencePrecomp

/-!
# Sheaves on a prestack with a small local part form a presentable infinity-category

If all left fibrations are local along a small diagram of points of a prestack, the quasi-coherent
sheaves on it descend to a small diagram of dg points, so they form a presentable
infinity-category.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `LanglandsSpectral.exists_isPresentable_qcoh_of_localPart`: the sheaves.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack (dgPoints)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on a prestack with a small local part form a presentable infinity-category.** -/
theorem exists_isPresentable_qcoh_of_localPart (Z : Prestack k) {C : SSet.{u + 1}}
    [Quasicategory C] (hC : ∀ d, Small.{u} (C.obj d)) (i : C ⟶ Z.points)
    (hi : ∀ {B : SSet.{u + 1}} [Quasicategory B] (c : Z.points ⟶ B) (W : Over B),
      leftFibrations W.hom → IsLocalAlong (Over.homMk i : Over.mk (i ≫ c) ⟶ Over.mk c) W) :
    ∃ h : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh Z : SSet.{u + 1}) h := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  obtain ⟨hX, hY, G, h₁, h₂⟩ := Prestack.isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) Z
  have hG : InfinityCat.IsEquivalence G := ⟨hY, hX, _, h₂.symm, h₁.symm⟩
  refine Prestack.exists_isPresentable_qcoh_of_descends hC (i ≫ G) ?_
  refine MarkedPair.descends_of_isLocalAlong
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
    (Prestack.dgPoints.algebra Z) (i ≫ G) fun V hV => ?_
  let alg : (dgPoints Z : SSet.{u + 1}) ⟶ DGAlgebra k := Prestack.dgPoints.algebra Z
  let η : Over.mk (G ≫ alg) ⟶ Over.mk alg := Over.homMk G
  let θ : Over.mk ((i ≫ G) ≫ alg) ⟶ Over.mk (G ≫ alg) :=
    Over.homMk i (Category.assoc _ _ _).symm
  have he : (Over.homMk (i ≫ G) : Over.mk ((i ≫ G) ≫ alg) ⟶ Over.mk alg) = θ ≫ η :=
    Over.OverMorphism.ext rfl
  rw [he]
  refine IsLocalAlong.comp ?_ (isLocalAlong_of_isEquivalence η hG hV)
  have key : ∀ (g : C ⟶ DGAlgebra k) (hg : i ≫ G ≫ Prestack.dgPoints.algebra Z = g),
      IsLocalAlong (Over.homMk i hg :
        Over.mk g ⟶ Over.mk (G ≫ Prestack.dgPoints.algebra Z)) V := by
    rintro _ rfl
    exact hi _ V hV
  exact key _ _

end LanglandsSpectral

end
