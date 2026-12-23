import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup

/-!
# The group of the Klein bottle

The relators `x y x⁻¹ y` and `y x y x⁻¹` are conjugate, so the two presentations of the fundamental
group of the Klein bottle give the same group, with the same generators.

## Main results

* `KleinBottle.groupEquiv`: the isomorphism of the two groups.
* `KleinBottle.groupEquiv_kleinGen`: it takes the generators to the generators.
-/

open Canon.CharacterVariety Canon.SurfaceWord

namespace Published3.Links.KleinBottle

/-- The generators as elements of the official group. -/
def images : (Fin 0 × Fin 2) ⊕ Fin 2 → KleinBottleGroup :=
  Sum.elim (fun p => p.1.elim0) KleinBottleGroup.generator

/-- The official generators satisfy the relation of the proofs. -/
theorem lift_images : FreeGroup.lift images (nonorientableWord 0) = 1 := by
  have h : KleinBottleGroup.generator 1 * (KleinBottleGroup.generator 0 *
      KleinBottleGroup.generator 1 * (KleinBottleGroup.generator 0)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := {kleinBottleRelator}) rfl
  simpa [nonorientableWord, orientableWord, images] using mul_eq_one_comm.1 h

/-- The generators of the proofs satisfy the official relation. -/
theorem lift_kleinGen : FreeGroup.lift kleinGen kleinBottleRelator = 1 := by
  simpa [kleinBottleRelator, mul_assoc] using mul_eq_one_comm.1 kleinGen_relation

/-- The two presentations give the same group. -/
def groupEquiv : KleinGroup ≃* KleinBottleGroup :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := images) (by rintro _ rfl; exact lift_images))
    (PresentedGroup.toGroup (f := kleinGen) (by rintro _ rfl; exact lift_kleinGen))
    (PresentedGroup.ext fun x => by
      obtain ⟨i, -⟩ | i := x
      · exact i.elim0
      · simp [images, KleinBottleGroup.generator, kleinGen])
    (PresentedGroup.ext fun i => by simp [images, KleinBottleGroup.generator, kleinGen])

/-- The generators of the proofs are the official ones. -/
theorem groupEquiv_kleinGen (i : Fin 2) :
    groupEquiv (kleinGen i) = KleinBottleGroup.generator i := by
  rw [groupEquiv, MonoidHom.toMulEquiv_apply, kleinGen, PresentedGroup.toGroup.of]
  rfl

end Published3.Links.KleinBottle
