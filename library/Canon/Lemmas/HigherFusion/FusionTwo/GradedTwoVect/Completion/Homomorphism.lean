/-
The monoidal homomorphism from the twisted linearised group to the twisted graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Data
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Multiplication
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Twist
import Canon.Lemmas.HigherFusion.FusionTwo.TwistedGroup

/-!
# Lines in the twisted graded 2-vector spaces

For a normalised 4-cocycle `ω` of a group `G` the functor of lines is a monoidal homomorphism from
the linearisation of `G`, with the pentagonator of `ω`, to the graded 2-vector spaces `2Vect_G^ω`.

## Main definitions

* `HigherFusion.GradedTwoVect.lineHomomorphism`: that homomorphism.
-/

universe u v

open CategoryTheory Bicategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : (Fin 4 → G) → kˣ}
  (hω : IsNormalizedCocycle ω)

theorem scalar_muFig (A B : Linearisation k (Discrete G)) :
    scalar ((Linearisation.twoUnitors k (Discrete G)).μFig A B).hom = 1 := by
  repeat first
    | exact rfl
    | refine Linearisation.mul_eq_one_of_eq_one ?_ ?_

instance isPlain_rCounitIso (X : GradedTwoVect k G) :
    IsPlain ((tensorUnit k G).rCounitIso X).hom :=
  isPlain_reindex_counit _ _

instance isPlain_muFig (A B : GradedTwoVect k G) : IsPlain ((twoUnitors k G).μFig A B).hom := by
  have h : IsPlain ((twoUnitors k G).mu A B).hom := isPlain_monoIso _ _ _
  have : IsPlain ((twoUnitors k G).middleApp A B).hom := isPlain_inv _
  unfold TwoUnitors.μFig
  infer_instance

instance isPlain_line_rUnitIso (A : Linearisation k (Discrete G)) :
    IsPlain (line.map₂Iso ((Linearisation.tensorUnit k (Discrete G)).rUnitIso A)).hom := by
  have h : scalar ((Linearisation.tensorUnit k (Discrete G)).rUnitIso A).hom = 1 := by
    repeat first
      | exact rfl
      | refine Linearisation.mul_eq_one_of_eq_one ?_ ?_
  change IsPlain (lineCell _ (scalar ((Linearisation.tensorUnit k (Discrete G)).rUnitIso A).hom))
  rw [h]
  infer_instance

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem lineData_hta1 : (lineData k G).HTA1 (twistedGroup ω hω) (monoidal ω hω) := by
  intro A B C D
  unfold TensorComparison.hta1Left TensorComparison.hta1Right TensorComparison.ωFig
    TensorComparison.χNat TensorComparison.χApp Pseudofunctor.mapComp₃
    TensorAssociator.tensorIso33 TensorAssociator.tensorNat TensorComparison.hta1Source
    TensorComparison.hta1Target TensorComparison.χApp idNat
  dsimp only [lineData, monoidal, twistedGroup]
  unfold bicategoricalComp
  apply ScalesBy.eq
  case hg =>
    repeat' first
      | exact Function.injective_id
      | apply injective_src_comp
  case hη | hθ =>
    repeat' first
      | with_reducible apply ScalesBy.comp
      | with_reducible apply MultipliesBy.whiskerLeft
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible exact scalesBy_pentagonator ω _ _ _ _
      | with_reducible exact scalesBy_line_map₂ _
      | exact ScalesBy.of_isPlain _
  case hw =>
    intro x
    simp only [one_mul, mul_one]
    rfl

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem lineData_hta2 : (lineData k G).HTA2 (twistedGroup ω hω) (monoidal ω hω) := by
  intro A B
  unfold TensorComparison.hta2Left TensorComparison.hta2Right TensorComparison.ωFig
    TensorComparison.γFig TensorComparison.δFig
    TensorComparison.χNat TensorComparison.χApp Pseudofunctor.mapComp₃
    TensorAssociator.tensorIso13 TensorComparison.hta2Source
  dsimp only [lineData, monoidal, twistedGroup]
  unfold bicategoricalComp
  apply ScalesBy.eq
  case hg => exact Function.injective_id
  case hη | hθ =>
    repeat' first
      | with_reducible apply ScalesBy.comp
      | with_reducible apply MultipliesBy.whiskerLeft
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible exact scalesBy_line_map₂ _
      | exact ScalesBy.of_isPlain _
  case hw =>
    intro x
    simp only [one_mul, mul_one]
    exact (scalar_muFig A B).symm

/-- The functor of lines as a monoidal homomorphism from the linearised group with the
pentagonator of `ω` to the graded 2-vector spaces twisted by `ω`. -/
def lineHomomorphism : MonoidalHomomorphism (twistedGroup ω hω) (monoidal ω hω) :=
  MonoidalHomomorphism.ofData (lineData k G) (lineData_hta1 hω) (lineData_hta2 hω)

end HigherFusion.GradedTwoVect
