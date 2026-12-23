/-
Ind-completions of finitely cocomplete cells are compactly generated.
-/
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.Lemmas.CategoryTheory.IndDiagram.Compact
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCentered

/-!
# Compact objects of ind-completed cells

The ind-completions of the objects, 1-morphisms and 2-morphisms of `Alg₂(Cat_k)` are locally
finitely presentable and their structure functors preserve compact objects.

* `HigherFusion.BrTensorCatC.isObj_ind`, `HigherFusion.CentralAlgC.isOne_ind`,
  `HigherFusion.CenteredBimodC.isTwo_ind`.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor IndDiagram

namespace HigherFusion

open IsInvertibleBraidedCategory

variable {k : Type u} [Field k]

/-- The ind-completion of a tensor category is compactly generated as such. -/
theorem TensorCatC.isTensor_ind (C : TensorCatC k) : IsTensor C.ind :=
  ⟨isLocallyFinitelyPresentable (M := C.carrier),
    isIndCompletion_embed.isFinitelyPresentable_obj (𝟙_ C.carrier),
    fun _ _ => isFinitelyPresentable_map₂_obj (curriedTensor C.carrier)⟩

/-- The ind-completion of an object of `Alg₂(Cat_k)` comes from finitely cocomplete categories. -/
theorem BrTensorCatC.isObj_ind (A : BrTensorCatC k) : IsObj A.ind :=
  A.toTensorCatC.isTensor_ind

variable {A B : BrTensorCatC k} {C D : CentralAlgC A B}

/-- The ind-completion of a central algebra comes from finitely cocomplete categories. -/
theorem CentralAlgC.isOne_ind (C : CentralAlgC A B) : IsOne C.ind :=
  ⟨C.toTensorCatC.isTensor_ind,
    fun _ _ => isFinitelyPresentable_map₂_obj (centralCurry C.functor)⟩

/-- The ind-completion of a centered bimodule category comes from finitely cocomplete categories. -/
theorem CenteredBimodC.isTwo_ind (M : CenteredBimodC C D) : IsTwo M.ind :=
  ⟨isLocallyFinitelyPresentable (M := M.carrier),
    fun _ _ => isFinitelyPresentable_map₂_obj
      (MonoidalLeftAction.curriedAction C.carrier M.carrier),
    fun _ _ => isFinitelyPresentable_map₂_obj
      (MonoidalRightAction.curriedAction D.carrier M.carrier).flip⟩

end HigherFusion
