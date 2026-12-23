import Canon.Lemmas.InfinityCat.FibreSiftedColimits
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp

/-!
# Totalisations in the fibres of an isofibration

Limits of a diagram whose opposite shape is sifted, such as totalisations, are colimits in the
opposite infinity-category, where fibres of isofibrations are fibres again.  So they exist in the
fibres if they exist in the source and the map keeps them, and are computed there.

## Main results

* `InfinityCat.hasColimitsOfShape_op_fibre`
* `InfinityCat.preservesColimitsOfShape_op_fibre_ι`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {X S L : SSet.{u}} {r : X ⟶ S}

/-- The fibre of the opposite map is the opposite of the fibre. -/
theorem fibre_opFunctor_map (r : X ⟶ S) (s : S _⦋0⦌) :
    fibre (opFunctor.map r) (opObjEquiv.symm s) = (fibre r s).op := by
  ext d x
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans (Iff.trans ?_
    (Subcomplex.mem_ofSimplex_obj_iff s (r.app d (opObjEquiv x))).symm)
  refine ⟨fun ⟨f, hf⟩ => ⟨_, hf⟩, fun ⟨f, hf⟩ => ⟨f, congrArg opObjEquiv.symm (Eq.trans ?_ hf)⟩⟩
  exact congrArg (fun g : d.unop ⟶ ⦋0⦌ => S.map g.op s) (Subsingleton.elim _ _)

/-- **Totalisations in a fibre** of an isofibration exist if the source has them and the map keeps
them. -/
theorem hasColimitsOfShape_op_fibre (hr : IsIsofibration r) (hL : IsSifted L)
    (hX : HasColimitsOfShape L (opFunctor.obj X))
    (hrL : PreservesColimitsOfShape L (opFunctor.map r)) (s : S _⦋0⦌) :
    HasColimitsOfShape L (opFunctor.obj (fibre r s : SSet.{u})) :=
  (congrArg (fun A : X.op.Subcomplex => HasColimitsOfShape L (A : SSet.{u}))
    (fibre_opFunctor_map r s)).mp
      (hasColimitsOfShape_fibre hr.op hL hX hrL (opObjEquiv.symm s))

/-- **Totalisations in a fibre are computed in the source.** -/
theorem preservesColimitsOfShape_op_fibre_ι (hr : IsIsofibration r) (hL : IsSifted L)
    (hX : HasColimitsOfShape L (opFunctor.obj X))
    (hrL : PreservesColimitsOfShape L (opFunctor.map r)) (s : S _⦋0⦌) :
    PreservesColimitsOfShape L (opFunctor.map (fibre r s).ι) :=
  (congrArg (fun A : X.op.Subcomplex => PreservesColimitsOfShape L A.ι)
    (fibre_opFunctor_map r s)).mp fun h x hh =>
      (isColimitCocone_fibre_iff hr.op hL hX hrL h x).1 hh

end InfinityCat

end
