import Canon.Lemmas.Links2.DrinfeldCenter.AnnulusFusion
import Canon.Lemmas.TensorCat.TubeCenter
import Canon.Published2.DrinfeldCenter.AnnulusFunctor

/-!
# Induction to the Drinfeld centre and the functor of the nets on the annulus

The proofs take the induction of an object `V` to the Drinfeld centre to be the object
`⨁ᵢ (X i)ᘁ ⊗ V ⊗ X i` for a finite split semisimple family `X`; the official induction is the left
adjoint of the functor that forgets the half-braiding, which then exists. The two are isomorphic by
exactly one isomorphism that carries one unit to the other, and this isomorphism identifies the two
adjunctions and the two functors from the category of cut nets on the annulus to the centre.

## Main definitions

* `Published2.Links.DrinfeldCenter.inductionIso`: the isomorphism of the two inductions.
* `Published2.Links.DrinfeldCenter.toCenterIso`: the isomorphism of the two functors from the nets
  on the annulus.

## Main results

* `Published2.Links.DrinfeldCenter.centerUnit_comp_map_inductionIso`,
  `Published2.Links.DrinfeldCenter.eq_inductionIso`: the isomorphism carries one unit to the other
  and is the only morphism that does.
* `Published2.Links.DrinfeldCenter.centerHomEquiv_eq`: the two linear isomorphisms of the adjunction
  agree.
-/

universe w v u

noncomputable section

namespace Published2.Links.DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open CenterInduction (IsSplitSemisimple)
open TensorCat.DrinfeldCenter (forget)
open Published2.DrinfeldCenter

attribute [local instance] PivotalCategoryB.leftDualPairing TensorCat.centerPreadditive
  TensorCat.centerLinear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [HasFiniteBiproducts C]
  {ι : Type*} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X)

include h in
/-- Where the proofs have an induction, the official induction exists. -/
theorem isRightAdjoint_forget : (forget C).IsRightAdjoint :=
  (indFunctorAdjunction (fun i => ((X i)ᘁ : C)) h).isRightAdjoint

variable [(forget C).IsRightAdjoint]

/-- The isomorphism from the induction of the proofs to the official induction. -/
def inductionIso (V : C) : TensorCat.DrinfeldCenter.induction h V ≅ (induction C).obj V :=
  ((indFunctorAdjunction (fun i => ((X i)ᘁ : C)) h).leftAdjointUniq
    (Adjunction.ofIsRightAdjoint (forget C))).app V

/-- The isomorphism carries the unit of the proofs to the official unit. -/
theorem centerUnit_comp_map_inductionIso (V : C) :
    Tube.centerUnit k h V ≫ (forget C).map (inductionIso k h V).hom = (inductionUnit C).app V := by
  have h1 := (indFunctorAdjunction (fun i => ((X i)ᘁ : C)) h).unit_leftAdjointUniq_hom_app
    (Adjunction.ofIsRightAdjoint (forget C)) V
  refine Eq.trans ?_ h1
  exact congrArg (· ≫ (forget C).map (inductionIso k h V).hom)
    (comp_forget_map_id _ (Tube.centerUnit k h V)).symm

/-- The isomorphism is the only morphism that carries the unit of the proofs to the official
unit. -/
theorem eq_inductionIso {V : C}
    {f : TensorCat.DrinfeldCenter.induction h V ⟶ (induction C).obj V}
    (hf : Tube.centerUnit k h V ≫ (forget C).map f = (inductionUnit C).app V) :
    f = (inductionIso k h V).hom :=
  (Tube.centerHomEquiv k h V _).injective
    (hf.trans (centerUnit_comp_map_inductionIso k h V).symm)

/-- The linear isomorphism of the adjunction in the proofs is the official one, read through the
isomorphism of the inductions. -/
theorem centerHomEquiv_eq (V : C) (Y : TensorCat.DrinfeldCenter C)
    (f : TensorCat.DrinfeldCenter.induction h V ⟶ Y) :
    Tube.centerHomEquiv k h V Y f = inductionHomEquiv k V Y ((inductionIso k h V).inv ≫ f) := by
  change Tube.centerUnit k h V ≫ (forget C).map f =
    (inductionUnit C).app V ≫ (forget C).map ((inductionIso k h V).inv ≫ f)
  rw [← centerUnit_comp_map_inductionIso k h V, Functor.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_assoc]

variable [PivotalCategoryB C]

omit [(forget C).IsRightAdjoint] in
/-- The morphism to the induced object that a net on the annulus gives in the proofs is the result
of the action of the net on the unit. -/
theorem toUnit_eq {V W : C} (t : Tube.Hom k V W) :
    Tube.toUnit k h V W t =
      netAction k (TensorCat.DrinfeldCenter.induction h W) V W t (Tube.centerUnit k h W) := by
  induction t using Tube.Hom.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | mk Z f =>
    rw [Tube.toUnit_mk, netAction_mk]
    exact (closeNet_indUnit (fun i => ((X i)ᘁ : C)) h f).symm
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    rfl

/-- The two morphisms of the centre that a net on the annulus gives agree under the isomorphism of
the inductions. -/
theorem toCenter_comp_inductionIso {V W : C} (t : Tube.Hom k V W) :
    Tube.toCenter k h V W t ≫ (inductionIso k h W).hom =
      (inductionIso k h V).hom ≫ inducedByNet k t := by
  have h1 : Tube.centerUnit k h V ≫ (forget C).map (Tube.toCenter k h V W t) =
      Tube.toUnit k h V W t := Tube.centerHomEquiv_toCenter k h V W t
  refine (Tube.centerHomEquiv k h V _).injective ?_
  change Tube.centerUnit k h V ≫ (forget C).map (Tube.toCenter k h V W t ≫ _) =
    Tube.centerUnit k h V ≫ (forget C).map ((inductionIso k h V).hom ≫ inducedByNet k t)
  rw [Functor.map_comp, Functor.map_comp, reassoc_of% h1, toUnit_eq, netAction_comp_map,
    centerUnit_comp_map_inductionIso, ← unit_comp_inducedByNet, ← Category.assoc,
    centerUnit_comp_map_inductionIso]

/-- The functor from the category of cut nets on the annulus to the Drinfeld centre in the proofs is
isomorphic to the official functor, by the isomorphism of the inductions. -/
def toCenterIso : CutNetCat.toCenter k h ≅ annulusFunctor k C :=
  NatIso.ofComponents (fun L => inductionIso k h (Autonomous.listObj (fun X : C => X) L))
    fun t => toCenter_comp_inductionIso k h t

end Published2.Links.DrinfeldCenter
