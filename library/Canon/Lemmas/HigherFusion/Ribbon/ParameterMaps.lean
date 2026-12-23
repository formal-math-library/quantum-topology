import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.HigherFusion.Ribbon.ParameterFamilies

/-!
# Families over parameters, read along natural maps of the parameters

Families over the parameters `Q` are read along a natural map `P ⟶ Q`.  Constant families stay
constant, and up to homotopy there are no others, so any two natural maps of the parameters read a
coherent transformation out of the families in the same way.

## Main definitions

* `AdditionalLemmas.readAlong a f`: families read along `a`, with their values mapped by `f`.

## Main results

* `AdditionalLemmas.mk_precomp_readAlong`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

universe u

namespace AdditionalLemmas

variable {D : Type} [SmallCategory D] {P Q : D ⥤ SimplexCategory} {X X' : Dᵒᵖ ⥤ SSet.{u}}

/-- Families over parameters, read along a natural map of the parameters, with their values
mapped. -/
def readAlong (a : P ⟶ Q) (f : X ⟶ X') : parameterDiagram Q X ⟶ parameterDiagram P X' where
  app J := { app _ := TypeCat.ofHom (ParameterFamily.map (f.app J) (a.app J.unop).toOrderHom) }
  naturality J K e := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine ParameterFamily.ext' fun p θ η => ?_
    refine (congrArg (fun g => (f.app K).app _ ((X.map e).app _
      (σ.1 p (g.toOrderHom.comp θ) η))) (a.naturality e.unop).symm).trans ?_
    exact congrArg (fun g : X.obj J ⟶ X'.obj K => g.app (op ⦋p⦌)
      (σ.1 p ((P.map e.unop ≫ a.app J.unop).toOrderHom.comp θ) η)) (f.naturality e)

/-- **Any two natural maps of the parameters read coherent transformations in the same way.** -/
theorem mk_precomp_readAlong (a b : P ⟶ Q) (f : X ⟶ X') {Y : Dᵒᵖ ⥤ SSet.{u}}
    (hY : ∀ J, SSet.KanComplex (Y.obj J)) (w : coherentNat (parameterDiagram P X') Y _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.precomp (readAlong a f) Y).app (op ⦋0⦌) w) =
      SSet.π₀.mk ((coherentNat.precomp (readAlong b f) Y).app (op ⦋0⦌) w) := by
  refine (coherentNat.isWeakEquivalence_precomp (constFamiliesMap Q X)
    (fun _ => isWeakEquivalence_constFamilies _ _) hY).bijective_mapπ₀.1 ?_
  exact congrArg (fun m => SSet.π₀.mk (m.app (op ⦋0⦌) w))
    ((coherentNat.precomp_comp (constFamiliesMap Q X) (readAlong a f) Y).symm.trans
      (coherentNat.precomp_comp (constFamiliesMap Q X) (readAlong b f) Y))

end AdditionalLemmas
