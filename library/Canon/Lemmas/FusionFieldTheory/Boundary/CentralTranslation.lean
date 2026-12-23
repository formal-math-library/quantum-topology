/-
Translations of the evaluation by objects of the centre.
-/
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.TCSep.CenterLift

/-!
# Translations of the evaluation by objects of the centre

An object `z` of the centre of `C` acts on the evaluation of the duality between `C` and its
opposite by the bimodule endofunctor of `z ⊠ 𝟙`, which on objects is `m ↦ z ⊗ m`.

* `FusionFieldTheory.Boundary.nonempty_actCenter_centerLift_iso`: the values of the endofunctor.
-/

namespace FusionFieldTheory.Boundary

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.FinTensorCat

open scoped MonoidalLeftAction

universe w

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k} (P : Product C C.mop E)

/-- On objects the endofunctor of `z ⊠ 𝟙` of the evaluation is tensoring with the object under
`z`, naturally. -/
theorem nonempty_actCenter_centerLift_iso (z : DrinfeldCenter C.carrier) :
    Nonempty (tensorLeft ((DrinfeldCenter.forget C.carrier).obj z) ≅
      (P.evaluation.actCenter.obj (P.centerLift.obj z)).toFunctor) := by
  let U := (DrinfeldCenter.forget C.carrier).obj z
  refine ⟨Iso.symm <| NatIso.ofComponents
    (fun m =>
      let r : ((U ⊗ (m : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) ≅ U ⊗ (m : C.carrier) := ρ_ _
      P.evaluationIso (U, 𝟙_ C.mop.carrier) m ≪≫ r)
    (fun {m m'} g => ?_)⟩
  let g' : (m : C.carrier) ⟶ (m' : C.carrier) := g
  have h := P.evaluationIso_naturality_right (U, 𝟙_ C.mop.carrier)
    (m := m) (m' := m') g
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ_ (U ⊗ (m' : C.carrier))).hom) h)).trans
    ?_
  exact (Category.assoc _ _ _).trans ((congrArg
    ((P.evaluationIso (U, 𝟙_ C.mop.carrier) m).hom ≫ ·)
    (rightUnitor_naturality (U ◁ g'))).trans (Category.assoc _ _ _).symm)

end FusionFieldTheory.Boundary
