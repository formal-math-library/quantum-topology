/-
The circle pseudomonoid of a bicategory of bordisms through reflections.
-/
import Canon.Bordism.CircleCells
import Canon.Lemmas.Bordism.StrictMaps.CircleCells
import Canon.Lemmas.Bordism.StrictMaps.Pseudomonoid
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid

/-!
# The circle pseudomonoid of a bicategory of bordisms

A bicategory whose cells are bordisms with further structure maps to the oriented bordism
bicategory by a strict homomorphism.  This carries a balanced pseudomonoid to one with the same
bordisms and classes of bordisms.  So the circle is known by these: they are a pair of pants, a
disc, the classes which commute with the reflections of the surfaces, the half twist and the Dehn
twist.

## Main results

* `BordismB.MonoidalCells.CarriesPseudomonoid.isCirclePseudomonoid_iff`: the cells of a balanced
  pseudomonoid tell whether its image is the circle pseudomonoid.
* `BordismB.MonoidalCells.isCirclePseudomonoid_iff_isCircleCells`: they tell whether it is the
  circle.
-/

open CategoryTheory Bicategory

namespace BordismB.MonoidalCells

open StrictMaps

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (cells : MonoidalCells 1 M obj @hom @hom₂) {P : BalancedPseudomonoid M}

/-- The image of a balanced pseudomonoid is the circle pseudomonoid exactly if its cells are cells
of the circle. -/
theorem CarriesPseudomonoid.isCirclePseudomonoid_iff {C : BalancedPseudomonoid (BordismBicat 1)}
    (h : cells.CarriesPseudomonoid P C) :
    FurtherNotions.IsCirclePseudomonoid C ↔ obj P.carrier = circle ∧
      ∃ (ι : (hom P.mul).carrier → ℂ) (κ : (hom P.one).carrier → ℂ),
        cells.IsCircleCells P.mul ι κ P.assoc.hom P.leftUnit.hom P.rightUnit.hom P.braid.hom
          P.twist.hom := by
  have key : ∀ {F : StrictPseudofunctor M (BordismBicat 1)}
      {G : PrelaxFunctorStruct M (BordismBicat 1)}, F.toPrelaxFunctorStruct = G →
      ∀ K : MonoidalCells 1 M G.obj G.map G.map₂, K.CarriesPseudomonoid P C →
        (FurtherNotions.IsCirclePseudomonoid C ↔ G.obj P.carrier = circle ∧
          ∃ (ι : (G.map P.mul).carrier → ℂ) (κ : (G.map P.one).carrier → ℂ),
            K.IsCircleCells P.mul ι κ P.assoc.hom P.leftUnit.hom P.rightUnit.hom P.braid.hom
              P.twist.hom) := by
    rintro F _ rfl K ⟨hA, hm, he, hα, hl, hr, hβ, hθ⟩
    have : IsObjValue K P.carrier C.carrier := ⟨hA⟩
    have : IsHomValue K P.mul C.mul := ⟨IsObjValue.eq K, hA, hm⟩
    have : IsHomValue K P.one C.one := ⟨IsObjValue.eq K, hA, he⟩
    have : IsCellValue K P.assoc.hom C.assoc.hom := .of_heq K hα
    have : IsCellValue K P.leftUnit.hom C.leftUnit.hom := .of_heq K hl
    have : IsCellValue K P.rightUnit.hom C.rightUnit.hom := .of_heq K hr
    have : IsCellValue K P.braid.hom C.braid.hom := .of_heq K hβ
    have : IsCellValue K P.twist.hom C.twist.hom := .of_heq K hθ
    exact FurtherNotions.isCirclePseudomonoid_iff_isCircleCells.trans
      (and_congr (hA ▸ Iff.rfl) (exists_isCircleCells_iff K).symm)
  obtain ⟨F, e⟩ := cells.exists_strictPseudofunctor
  exact key e cells h

/-- **The circle through reflections**, in every symmetric monoidal bicategory of bordisms: a
balanced pseudomonoid is the circle exactly if its object is the circle and its cells are the pair
of pants, the disc, the classes which commute with the reflections, the half twist and the Dehn
twist. -/
theorem isCirclePseudomonoid_iff_isCircleCells :
    cells.IsCirclePseudomonoid P ↔ obj P.carrier = circle ∧
      ∃ (ι : (hom P.mul).carrier → ℂ) (κ : (hom P.one).carrier → ℂ),
        cells.IsCircleCells P.mul ι κ P.assoc.hom P.leftUnit.hom P.rightUnit.hom P.braid.hom
          P.twist.hom := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact h.isCirclePseudomonoid_iff.1 hC
  · intro hP
    obtain ⟨C, h⟩ := cells.exists_carriesPseudomonoid P
    exact ⟨C, h.isCirclePseudomonoid_iff.2 hP, h⟩

end BordismB.MonoidalCells
