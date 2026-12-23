import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.SingleModuleStack
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative

/-!
# Pullback of classes of sheaves to a stack is seen on any prestack universal to it

Classes of sheaves are the maps to the derived stack of single modules, so two maps out of the
stack of a prestack that agree, up to equivalence over animated algebras, on the prestack pull
every class back to the same class, whatever their target is.

See more: Lurie, *Higher topos theory*, 3.3.2.

## Main results

* `LanglandsSpectral.RankOne.pullbackClass_eq_of_isUniversalMapTo`
* `LanglandsSpectral.RankOne.pullbackClass_eq_of_comp_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Maps out of a stack that agree on a prestack universal to it pull classes back alike.** -/
theorem pullbackClass_eq_of_isUniversalMapTo {T : Over (animatedAlgebras k : SSet.{u + 1})}
    {Y W : Prestack k} {η : T ⟶ Y.obj} (hη : IsUniversalMapTo IsDerivedStack η) {f g : Y ⟶ W}
    (h : AreNaturallyEquivalentOver W.obj.hom (η ≫ f.hom).left (η ≫ g.hom).left) :
    pullbackClass f = pullbackClass g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S₀, -, Φ, hS, hΦ, hΦp, -⟩ := LineBundleMaps.exists_singleModuleStack_loops k
  let S : Prestack k := ⟨S₀, hS.1⟩
  have := hS.1.innerFibration
  obtain ⟨T₀, hT, hTe, -⟩ := LineBundleMaps.exists_tautologicalSheaf (S := S) hΦ hΦp
  refine MonoidHom.ext fun c => ?_
  obtain ⟨v, rfl⟩ := hT c
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass]
  refine (hTe _ _).2 ((hη.2.2 S₀ hS.1 hS).areNaturallyEquivalentOver hS.1 (f := (f ≫ v).hom)
    (f' := (g ≫ v).hom) ?_)
  have e := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S₀.hom) v.hom.left
    (Over.w v.hom) h
  exact (congrArg₂ (AreNaturallyEquivalentOver S₀.hom) (Category.assoc _ _ _)
    (Category.assoc _ _ _)).mp e

/-- **Maps out of a stack equal on a prestack universal to it pull classes back alike.** -/
theorem pullbackClass_eq_of_comp_eq {T : Over (animatedAlgebras k : SSet.{u + 1})}
    {Y W : Prestack k} {η : T ⟶ Y.obj} (hη : IsUniversalMapTo IsDerivedStack η) {f g : Y ⟶ W}
    (h : η.left ≫ Hom.points f = η.left ≫ Hom.points g) : pullbackClass f = pullbackClass g := by
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have := quasicategory_of_leftFibrations W.property
  refine pullbackClass_eq_of_isUniversalMapTo hη ?_
  rw [show (η ≫ f.hom).left = (η ≫ g.hom).left from h]
  exact AreNaturallyEquivalentOver.refl_of_quasicategory _ _

end LanglandsSpectral.RankOne

end
