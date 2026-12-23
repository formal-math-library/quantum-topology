import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The unit objects and tensor products of rational vector spaces

In the symmetric monoidal infinity-category of vector spaces over `ℚ`, with the tensor product over
`ℚ`, the unit objects are exactly the vector spaces isomorphic to `ℚ`, and every tensor product
takes a pair of spaces to their tensor product over `ℚ`. So the zero space, which is both initial
and final, and the plane are not unit objects, and neither the product nor the sum is a tensor
product.

## Main results

* `FoundationalLemmas.TensorPresentable.RatVect.isUnitObject_iff`: the unit objects are the lines.
* `FoundationalLemmas.TensorPresentable.RatVect.not_isUnitObject_of_finrank_ne_one`: a vector
  space of dimension other than one is no unit object.
* `FoundationalLemmas.TensorPresentable.RatVect.nonempty_iso_of_isTensorProduct`: the values of a
  tensor product.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite
open scoped TensorProduct

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

/-- The nerve of a functor on objects. -/
theorem nerveMap_app_symm {C D : Type 1} [Category.{0} C] [Category.{0} D] (F : C ⥤ D) (x : C) :
    (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (F.obj x) :=
  nerveEquiv.injective rfl

/-- A functor moved along an isomorphism from the nerve, on objects. -/
theorem conj_app_symm {C : Type 1} [Category.{0} C] {Y : SSet.{1}} (i : nerve C ≅ Y) (F : C ⥤ C)
    (x : C) : (i.inv ≫ nerveMap F ≫ i.hom).app (op ⦋0⦌)
        (i.hom.app (op ⦋0⦌) (nerveEquiv.symm x)) =
      i.hom.app (op ⦋0⦌) (nerveEquiv.symm (F.obj x)) := by
  change i.hom.app (op ⦋0⦌) ((nerveMap F).app (op ⦋0⦌)
    (i.inv.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) (nerveEquiv.symm x)))) = _
  exact (congrArg (fun v => i.hom.app (op ⦋0⦌) ((nerveMap F).app _ v))
    (Iso.hom_inv_id_app_apply i (op ⦋0⦌) _)).trans
      (congrArg (i.hom.app _) (nerveMap_app_symm F x))

/-- A vector space as an object of the underlying infinity-category. -/
abbrev obj (W : Vect) : (underlying proj : SSet.{1}) _⦋0⦌ :=
  underlyingIso.hom.app _ (nerveEquiv.symm W)

/-- The functor from the homotopy category of the nerve to vector spaces. -/
def toVect : ((truncation 2).obj (nerve Vect)).HomotopyCategory ⥤ Vect :=
  Truncated.HomotopyCategory.lift (fun x => nerveEquiv x) (fun e => nerve.homEquiv e)
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp h)

/-- The empty tensor product, as a functor of transport out of the fibre over `{*}`. -/
theorem isUnitObject_emptyProduct :
    vectTensor.IsUnitObject (obj ((tensorFunctor 0).obj Fin.elim0)) := by
  refine ⟨_, (fibreIso 0).hom.app _ (nerveEquiv.symm Fin.elim0), isAssociatedFunctor_fold 0, ?_⟩
  change underlyingIso.hom.app (op ⦋0⦌) ((nerveMap (tensorFunctor 0)).app _
    ((fibreIso 0).inv.app _ ((fibreIso 0).hom.app _ _))) = _
  refine congrArg (underlyingIso.hom.app _) ?_
  refine Eq.trans (congrArg ((nerveMap (tensorFunctor 0)).app _)
    (Iso.hom_inv_id_app_apply (fibreIso 0) (op ⦋0⦌) _)) ?_
  exact nerveMap_app_symm (tensorFunctor 0) Fin.elim0

/-- The empty tensor product of vector spaces over `ℚ` is `ℚ`. -/
def emptyProductIso : (tensorFunctor 0).obj Fin.elim0 ≅ ModuleCat.of ℚ ℚ :=
  haveI : IsEmpty (Over (FinPtd.fold.{1} 0) 0) := ⟨fun i => i.1.elim0⟩
  (PiTensorProduct.isEmptyEquiv _).toModuleIso

/-- **The unit objects of vector spaces over `ℚ` are the lines**: the spaces isomorphic to `ℚ`. -/
theorem isUnitObject_iff (W : Vect) :
    vectTensor.IsUnitObject (obj W) ↔ Nonempty (W ≅ ModuleCat.of ℚ ℚ) := by
  constructor
  · intro h
    obtain ⟨i⟩ := FoundationalLemmas.nonempty_iso_of_isUnitObject h isUnitObject_emptyProduct
    let Φ := Truncated.mapHomotopyCategory ((truncation 2).map underlyingIso.inv) ⋙ toVect
    have hobj : ∀ V : Vect, Φ.obj (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (underlying proj : SSet.{1})) (obj V)) = V := fun V =>
      (congrArg nerveEquiv (Iso.hom_inv_id_app_apply underlyingIso (op ⦋0⦌) _)).trans
        (Equiv.apply_symm_apply _ _)
    exact ⟨eqToIso (hobj W).symm ≪≫ Φ.mapIso i ≪≫ eqToIso (hobj _) ≪≫ emptyProductIso⟩
  · rintro ⟨i⟩
    have hf : IsInvertibleEdge ((nerve.edgeMk (i ≪≫ emptyProductIso.symm).hom).map
        underlyingIso.hom) := by
      obtain ⟨s⟩ := SSet.isInvertibleEdge_nerve_mk₁ (i ≪≫ emptyProductIso.symm).hom
      let t := (Edge.InvStruct.ofEq (hom' := nerve.edgeMk (i ≪≫ emptyProductIso.symm).hom) s
        rfl).map underlyingIso.hom
      exact ⟨_, _, ⟨t.homInvId⟩, ⟨t.invHomId⟩⟩
    exact FoundationalLemmas.isUnitObject_of_isInvertibleEdge isUnitObject_emptyProduct hf

/-- A vector space of dimension other than one, as the zero space or the plane, is no unit
object. -/
theorem not_isUnitObject_of_finrank_ne_one (W : Vect) (hW : Module.finrank ℚ W ≠ 1) :
    ¬ vectTensor.IsUnitObject (obj W) := fun h =>
  hW ((((isUnitObject_iff W).1 h).some.toLinearEquiv.finrank_eq).trans (Module.finrank_self ℚ))

/-- The two points over the one point under the fold map. -/
def overFoldTwo : Fin 1 ⊕ Fin 1 ≃ Over (FinPtd.fold.{1} 2) 0 where
  toFun := Sum.elim (fun _ => ⟨0, rfl⟩) fun _ => ⟨1, rfl⟩
  invFun i := if i.1 = 0 then .inl 0 else .inr 0
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro ⟨i, hi⟩; fin_cases i <;> rfl

/-- The tensor product of a tuple with two members is the tensor product of the two. -/
def pairProductEquiv (X : Fin 2 → Vect) :
    (⨂[ℚ] i : Over (FinPtd.fold.{1} 2) 0, X i.1) ≃ₗ[ℚ] X 0 ⊗[ℚ] X 1 :=
  PiTensorProduct.reindex ℚ (fun i : Over (FinPtd.fold.{1} 2) 0 => (X i.1 : Type))
      overFoldTwo.symm ≪≫ₗ
    (PiTensorProduct.tmulEquivDep ℚ fun j => (X (overFoldTwo j).1 : Type)).symm ≪≫ₗ
    TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => (X 0 : Type)) 0)
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => (X 1 : Type)) 0)

open MonoidalCategory CartesianMonoidalCategory in
/-- **Every tensor product of vector spaces over `ℚ` has the tensor products over `ℚ` as its
values.** -/
theorem nonempty_iso_of_isTensorProduct
    {T : (underlying proj : SSet.{1}) ⊗ underlying proj ⟶ (underlying proj : SSet.{1})}
    (hT : vectTensor.IsTensorProduct T) (W W' : Vect) :
    Nonempty (nerveEquiv (underlyingIso.inv.app _ (T.app (op ⦋0⦌) (obj W, obj W'))) ≅
      ModuleCat.of ℚ (W ⊗[ℚ] W')) := by
  obtain ⟨T₀, hT₀, hval⟩ := exists_isTensorProduct
  have hpt : (CartesianMonoidalCategory.lift (const (obj W))
      (𝟙 (underlying proj : SSet.{1}))).app (op ⦋0⦌) (obj W') = (obj W, obj W') := by
    refine Prod.ext ?_ rfl
    change (underlying proj : SSet.{1}).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op (obj W) = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hW : (CartesianMonoidalCategory.lift (const (obj W))
      (𝟙 (underlying proj : SSet.{1})) ≫ T₀).app (op ⦋0⦌) (obj W') =
        obj ((tensorWith W).obj W') := by
    rw [hval W]
    exact conj_app_symm underlyingIso (tensorWith W) W'
  have h₀ : T₀.app (op ⦋0⦌) (obj W, obj W') = obj ((tensorWith W).obj W') :=
    (congrArg (T₀.app _) hpt.symm).trans hW
  obtain ⟨e, g, l, ⟨hg⟩, ⟨hl⟩⟩ :=
    (FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT hT₀).exists_edge
      (obj W, obj W')
  have hfg := nerve.homEquiv_comp (hg.map underlyingIso.inv)
  have hlf := nerve.homEquiv_comp (hl.map underlyingIso.inv)
  rw [Edge.map_id] at hfg hlf
  have := IsSplitMono.mk' ⟨_, hfg.trans (nerve.homEquiv_id _)⟩
  have := IsSplitEpi.mk' ⟨_, hlf.trans (nerve.homEquiv_id _)⟩
  have := isIso_of_mono_of_isSplitEpi (nerve.homEquiv (e.map underlyingIso.inv))
  have h₁ : nerveEquiv (underlyingIso.inv.app _ (T₀.app (op ⦋0⦌) (obj W, obj W'))) =
      (tensorWith W).obj W' := by
    rw [h₀]
    exact (congrArg nerveEquiv (Iso.hom_inv_id_app_apply underlyingIso (op ⦋0⦌) _)).trans
      (Equiv.apply_symm_apply _ _)
  exact ⟨asIso (nerve.homEquiv (e.map underlyingIso.inv)) ≪≫ eqToIso h₁ ≪≫
    (pairProductEquiv ((pairWith W).obj W')).toModuleIso⟩

end FoundationalLemmas.TensorPresentable.RatVect
