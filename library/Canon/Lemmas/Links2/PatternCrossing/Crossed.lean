import Canon.Lemmas.CoendAlgebra.CrossedCrossing
import Canon.Lemmas.CoendAlgebra.CrossedValues

/-!
# The crossings of the crossed sets of the symmetric group on three letters

In the braided category of crossed sets of `S₃` the linked crossing `L` of the coend algebra is
neither the nested crossing nor its own inverse.

## Main definitions

* `Published2.PatternCrossing.crossedAlgebra`: the coend algebra of the crossed sets of `S₃`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.CrossedRel

namespace Published2.PatternCrossing

/-- The coend algebra of the crossed sets of the symmetric group `S₃`. -/
def crossedAlgebra : BraidedCategory.CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3))) where
  X := coend (Equiv.Perm (Fin 3))
  ι V _ := coendι V
  universal _ g hg := ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
    fun h' hh => coendDesc_unique g hg h' hh⟩
  dinatural V W _ _ f := coendι_dinatural V W f
  mul := coendMul
  tensor_ext h := coend_tensor_hom_ext fun s₁ s₂ => h (orbit s₁) (orbit s₂)
  mul_ι V W _ _ := coendι_mul V W
  one := coendOne
  one_eq := coendOne_eq
  one_mul := coendOne_mul
  mul_one := coendMul_one
  mul_assoc := coendMul_assoc

/-- For the crossed sets of `S₃` the linked crossing is not the nested one. -/
theorem linkedCrossing_ne_nestedCrossing :
    crossedAlgebra.linkedCrossing.hom ≠ crossedAlgebra.nestedCrossing.hom := fun h => by
  have h₁ := (rel_of_isLinkedCrossing crossedAlgebra.ι_linkedCrossing_hom
    ⟨1, 1⟩ ⟨Equiv.swap 1 2, 1⟩ _).2 rfl
  rw [h] at h₁
  exact absurd ((rel_of_isNestedCrossing crossedAlgebra.ι_nestedCrossing_hom _ _ _).1 h₁)
    (by decide +kernel)

/-- For the crossed sets of `S₃` the linked crossing is not its own inverse. -/
theorem linkedCrossing_ne_inv :
    crossedAlgebra.linkedCrossing.hom ≠ crossedAlgebra.linkedCrossing.inv := fun h => by
  have hL := rel_of_isLinkedCrossing crossedAlgebra.ι_linkedCrossing_hom
  let p : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)) :=
    (⟨1, 1⟩, ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩)
  have h₁ : CrossedRel.Hom.rel
      (crossedAlgebra.linkedCrossing.hom ≫ crossedAlgebra.linkedCrossing.hom) p p := by
    rw [(congrArg (crossedAlgebra.linkedCrossing.hom ≫ ·) h).trans
      crossedAlgebra.linkedCrossing.hom_inv_id]
    exact (rel_id _ _ _).2 rfl
  obtain ⟨⟨r₁, r₂⟩, hr, hp⟩ := (rel_comp _ _ _ _).1 h₁
  obtain ⟨h₂, h₃⟩ := _root_.Prod.ext_iff.1 ((hL _ _ _).1 hr)
  change r₁ = _ at h₂
  change r₂ = _ at h₃
  subst h₂ h₃
  exact absurd ((hL _ _ _).1 hp) (by decide +kernel)

end Published2.PatternCrossing
