/-
The components of associators, unitors and braidings, restricted to the finite semisimple
categories.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Inclusion
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Tensor

/-!
# The restricted structure equivalences

The components of an associator, of unitors and of a braiding for a tensor product `T` on
`TwoVect k` under which the finite semisimple categories are closed are linear functors and natural
transformations.  Those at finite semisimple categories are components for the restricted tensor
product.

## Main definitions

* `inclusion k`: the inclusion of `FinSemisimpleLinCat k` in `TwoVect k`.
* `resAssoc`, `resLeft`, `resRight`, `resBraid`: the restricted components.
-/

universe u

open CategoryTheory Bicategory Limits HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

noncomputable section

namespace FurtherTheorems.CauchyTarget

/-- The inclusion of the finite semisimple categories in the Cauchy complete linear categories. -/
def inclusion (k : Type u) [Field k] :
    StrictInclusion (SemisimpleLinCat k) (TwoVect.{u, u, u + 1} k) where
  obj := incl
  hom := inclHom
  cell := inclCell
  iso := inclIso
  cell_injective := inclCell_injective
  rules := incl_rules k

variable {k : Type u} [Field k]
  {T : TwoVect.{u, u, u + 1} k × TwoVect.{u, u, u + 1} k ⥤ᵖ TwoVect.{u, u, u + 1} k}
  (hT : IsClosedUnder T)

/-- The components of an associator, restricted. -/
def resAssoc (d : AssocData T) : AssocData (resTensor hT) where
  app A B C := resHom (d.app (incl A) (incl B) (incl C))
  invApp A B C := resHom (d.invApp (incl A) (incl B) (incl C))
  nat f g h := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor]
    exact d.nat (inclHom f) (inclHom g) (inclHom h))
  invNat f g h := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor]
    exact d.invNat (inclHom f) (inclHom g) (inclHom h))
  unit A B C := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.unit (incl A) (incl B) (incl C))
  counit A B C := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.counit (incl A) (incl B) (incl C))

/-- The inclusion commutes with the components of an associator and the restricted ones. -/
theorem resAssoc_rules (d : AssocData T) :
    (inclusion k).Associators (resAssoc hT d) d := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_,
    fun _ _ _ => ?_⟩ <;>
  dsimp only [inclusion, resAssoc, mk_resIso, inclHom_id, inclHom_comp, inclHom_resHom,
    inclHom_resTensor, incl_resTensor] <;>
  rfl

/-- The components of a left unitor, restricted. -/
def resLeft {I : SemisimpleLinCat k} (d : LeftData T (incl I)) : LeftData (resTensor hT) I where
  app A := resHom (d.app (incl A))
  invApp A := resHom (d.invApp (incl A))
  nat f := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor, inclHom_id]
    exact d.nat (inclHom f))
  invNat f := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor, inclHom_id]
    exact d.invNat (inclHom f))
  unit A := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.unit (incl A))
  counit A := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.counit (incl A))

/-- The inclusion commutes with the components of a left unitor and the restricted ones. -/
theorem resLeft_rules {I : SemisimpleLinCat k} (d : LeftData T (incl I)) :
    (inclusion k).LeftUnitors (resLeft hT d) d := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩ <;>
  dsimp only [inclusion, resLeft, mk_resIso, inclHom_id, inclHom_comp, inclHom_resHom,
    inclHom_resTensor, incl_resTensor] <;>
  rfl

/-- The components of a right unitor, restricted. -/
def resRight {I : SemisimpleLinCat k} (d : RightData T (incl I)) : RightData (resTensor hT) I where
  app A := resHom (d.app (incl A))
  invApp A := resHom (d.invApp (incl A))
  nat f := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor, inclHom_id]
    exact d.nat (inclHom f))
  invNat f := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor, inclHom_id]
    exact d.invNat (inclHom f))
  unit A := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.unit (incl A))
  counit A := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.counit (incl A))

/-- The inclusion commutes with the components of a right unitor and the restricted ones. -/
theorem resRight_rules {I : SemisimpleLinCat k} (d : RightData T (incl I)) :
    (inclusion k).RightUnitors (resRight hT d) d := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩ <;>
  dsimp only [inclusion, resRight, mk_resIso, inclHom_id, inclHom_comp, inclHom_resHom,
    inclHom_resTensor, incl_resTensor] <;>
  rfl

/-- The components of a braiding, restricted. -/
def resBraid (d : BraidData T) : BraidData (resTensor hT) where
  app A B := resHom (d.app (incl A) (incl B))
  invApp A B := resHom (d.invApp (incl A) (incl B))
  nat f g := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor]
    exact d.nat (inclHom f) (inclHom g))
  invNat f g := resIso (by
    dsimp only [inclHom_comp, inclHom_resHom, inclHom_resTensor, incl_resTensor]
    exact d.invNat (inclHom f) (inclHom g))
  unit A B := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.unit (incl A) (incl B))
  counit A B := resIso (by
    dsimp only [inclHom_id, inclHom_comp, inclHom_resHom, incl_resTensor]
    exact d.counit (incl A) (incl B))

/-- The inclusion commutes with the components of a braiding and the restricted ones. -/
theorem resBraid_rules (d : BraidData T) :
    (inclusion k).Braidings (resBraid hT d) d := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
    fun _ _ => ?_⟩ <;>
  dsimp only [inclusion, resBraid, mk_resIso, inclHom_id, inclHom_comp, inclHom_resHom,
    inclHom_resTensor, incl_resTensor] <;>
  rfl

end FurtherTheorems.CauchyTarget
