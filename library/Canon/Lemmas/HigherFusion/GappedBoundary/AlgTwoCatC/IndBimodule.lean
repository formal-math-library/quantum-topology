/-
Ind-completion of bimodule categories in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Bimodule
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndObjects

/-!
# Ind-completion of bimodule categories

* `HigherFusion.BimodCatC.ind`: the ind-completion of a bimodule category in finitely cocomplete
  categories is one in the presentable setting.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

namespace HigherFusion

variable {k : Type u} [Field k] {A B : TensorCatC k}

/-- The ind-completion of a bimodule category. -/
noncomputable def BimodCatC.ind (M : BimodCatC k A B) : BimodCatB B.ind A.ind where
  carrier := IndDiagram M.carrier
  leftAction := IndDiagram.leftAction (C := B.carrier)
  rightAction := IndDiagram.rightAction (C := A.carrier)
  bimodule := bimoduleCategory (A := B.carrier) (B := A.carrier)
  isLocallyPresentable := inferInstance
  leftAction_bilinear := isCocontinuousBilinear_map₂ M.leftAction_bilinear
  rightAction_bilinear :=
    have h := isCocontinuousBilinear_map₂ (T := (MonoidalRightAction.curriedAction A.carrier
      M.carrier).flip) ⟨M.rightAction_bilinear.2, M.rightAction_bilinear.1⟩
    ⟨h.2, h.1⟩

theorem BimodCatC.ind_regular (A : TensorCatC k) :
    (BimodCatC.regular A).ind = BimodCatB.regular A.ind :=
  rfl

end HigherFusion
