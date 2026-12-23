/-
The structure morphisms of a Habiro Hopf algebra.
-/
import Canon.StatementNotions.HabiroHopf

/-!
# The structure morphisms of a Habiro Hopf algebra

A Habiro Hopf algebra consists of ten morphisms that satisfy its axioms.

## Main definitions

* `StatementNotions.HabiroHopfObj.HasStructureMaps`: the ten morphisms are the given ones.
* `StatementNotions.HabiroHopfObj.ofMaps`: the Habiro Hopf algebra of ten given morphisms.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace StatementNotions.HabiroHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The structure morphisms of a Habiro Hopf algebra are the given ones. -/
def HasStructureMaps (A : HabiroHopfObj X) (mul : X ⊗ X ⟶ X) (one : 𝟙_ C ⟶ X)
    (comul : X ⟶ X ⊗ X) (counit : X ⟶ 𝟙_ C) (antipode antipodeInv : X ⟶ X)
    (copairing : 𝟙_ C ⟶ X ⊗ X) (pairing : X ⊗ X ⟶ 𝟙_ C) (ribbon ribbonInv : 𝟙_ C ⟶ X) : Prop :=
  A.hopf.mul = mul ∧ A.hopf.one = one ∧ A.hopf.comul = comul ∧ A.hopf.counit = counit ∧
    A.hopf.antipode = antipode ∧ A.antipodeInv = antipodeInv ∧ A.copairing = copairing ∧
    A.pairing = pairing ∧ A.ribbon = ribbon ∧ A.ribbonInv = ribbonInv

/-- The Habiro Hopf algebra of ten given morphisms, when they satisfy its axioms: that is, when they
are the structure morphisms of some Habiro Hopf algebra. -/
def ofMaps (mul : X ⊗ X ⟶ X) (one : 𝟙_ C ⟶ X) (comul : X ⟶ X ⊗ X) (counit : X ⟶ 𝟙_ C)
    (antipode antipodeInv : X ⟶ X) (copairing : 𝟙_ C ⟶ X ⊗ X) (pairing : X ⊗ X ⟶ 𝟙_ C)
    (ribbon ribbonInv : 𝟙_ C ⟶ X)
    (axioms : ∃ A : HabiroHopfObj X, A.HasStructureMaps mul one comul counit antipode antipodeInv
      copairing pairing ribbon ribbonInv) : HabiroHopfObj X where
  hopf :=
    { mul := mul
      one := one
      comul := comul
      counit := counit
      antipode := antipode
      one_mul := by obtain ⟨A, rfl, rfl, -⟩ := axioms; exact A.hopf.one_mul
      mul_one := by obtain ⟨A, rfl, rfl, -⟩ := axioms; exact A.hopf.mul_one
      mul_assoc := by obtain ⟨A, rfl, -⟩ := axioms; exact A.hopf.mul_assoc
      counit_comul := by obtain ⟨A, -, -, rfl, rfl, -⟩ := axioms; exact A.hopf.counit_comul
      comul_counit := by obtain ⟨A, -, -, rfl, rfl, -⟩ := axioms; exact A.hopf.comul_counit
      comul_assoc := by obtain ⟨A, -, -, rfl, -⟩ := axioms; exact A.hopf.comul_assoc
      mul_comul := by obtain ⟨A, rfl, -, rfl, -⟩ := axioms; exact A.hopf.mul_comul
      one_comul := by obtain ⟨A, -, rfl, rfl, -⟩ := axioms; exact A.hopf.one_comul
      mul_counit := by obtain ⟨A, rfl, -, -, rfl, -⟩ := axioms; exact A.hopf.mul_counit
      one_counit := by obtain ⟨A, -, rfl, -, rfl, -⟩ := axioms; exact A.hopf.one_counit
      antipode_left := by
        obtain ⟨A, rfl, rfl, rfl, rfl, rfl, -⟩ := axioms
        exact A.hopf.antipode_left
      antipode_right := by
        obtain ⟨A, rfl, rfl, rfl, rfl, rfl, -⟩ := axioms
        exact A.hopf.antipode_right }
  antipodeInv := antipodeInv
  antipode_antipodeInv := by
    obtain ⟨A, -, -, -, -, rfl, rfl, -⟩ := axioms
    exact A.antipode_antipodeInv
  antipodeInv_antipode := by
    obtain ⟨A, -, -, -, -, rfl, rfl, -⟩ := axioms
    exact A.antipodeInv_antipode
  copairing := copairing
  pairing := pairing
  ribbon := ribbon
  ribbonInv := ribbonInv
  isBraidedCocommutative := by
    obtain ⟨A, rfl, rfl, rfl, rfl, rfl, -⟩ := axioms
    exact A.isBraidedCocommutative
  ribbon_central := by
    obtain ⟨A, rfl, -, -, -, -, -, -, -, rfl, -⟩ := axioms
    exact A.ribbon_central
  ribbon_ribbonInv := by
    obtain ⟨A, rfl, rfl, -, -, -, -, -, -, rfl, rfl⟩ := axioms
    exact A.ribbon_ribbonInv
  ribbon_counit := by
    obtain ⟨A, -, -, -, rfl, -, -, -, -, rfl, -⟩ := axioms
    exact A.ribbon_counit
  ribbon_antipode := by
    obtain ⟨A, -, -, -, -, rfl, -, -, -, rfl, -⟩ := axioms
    exact A.ribbon_antipode
  copairing_eq := by
    obtain ⟨A, rfl, -, rfl, -, -, -, rfl, -, rfl, rfl⟩ := axioms
    exact A.copairing_eq
  copairing_comul := by
    obtain ⟨A, rfl, -, rfl, -, -, -, rfl, -⟩ := axioms
    exact A.copairing_comul
  copairing_pairing := by
    obtain ⟨A, -, -, -, -, -, -, rfl, rfl, -⟩ := axioms
    exact A.copairing_pairing
  pairing_copairing := by
    obtain ⟨A, -, -, -, -, -, -, rfl, rfl, -⟩ := axioms
    exact A.pairing_copairing
  ribbon_pairing := by
    obtain ⟨A, rfl, -, -, -, -, -, -, rfl, rfl, -⟩ := axioms
    exact A.ribbon_pairing
  antipode_antipode := by
    obtain ⟨A, -, -, -, -, rfl, -, rfl, rfl, -⟩ := axioms
    exact A.antipode_antipode

end StatementNotions.HabiroHopfObj
