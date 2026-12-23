import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Operators.DualisableUniverse
import Canon.Lemmas.InfinityCat.PrLTensor.PresheafFunctor
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Pairing
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.TriangleIdentities
import Canon.Lemmas.Supplements.PresentableMorita.Presentable

/-!
# Presheaf categories are dualisable

The free cocompletion of a small infinity-category has a dual among presentable infinity-categories,
the free cocompletion of the opposite.  So the values of the symmetric monoidal functor of
presheaves are dualisable.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `InfinityCat.PrLTensor.isDualisable_of_isFreeCocompletion`
* `InfinityCat.PresheafFunctor.isDualisable`
-/

universe w

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- **Free cocompletions are dualisable** among presentable infinity-categories. -/
theorem PrLTensor.isDualisable_of_isFreeCocompletion {C : SSet.{w}} [Quasicategory C]
    {X : PresentableObj.{w, w + 1}} {j : SSet.uliftFunctor.{w + 1}.obj C ⟶ X.carrier}
    (hj : Supplements.IsFreeCocompletion.{w} j) :
    IsDualisable PrLTensor.proj.{w, w + 1} (PrLTensor.underlyingObject X.isPresentable) := by
  obtain ⟨_, hS, hs⟩ := exists_isCoCartesianEdge_objectEdge_point.{w}
  obtain ⟨Y, T, P, a, b, e, u, hP, he, ha, ha', hb, hb', h⟩ :=
    exists_hasTriangleIdentities_of_isFreeCocompletion hj
  exact PrLTensor.isDualisable_of_hasTriangleIdentities.{w, w + 1}
    (U := PrLTensor.member hS) hs hP ha ha' hb hb' he h

namespace PresheafFunctor

open Supplements

/-- The presheaves on a small infinity-category, as an object of a model. -/
def value {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
    {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}} (F : PresheafFunctor q φ) :
    (underlying CatInftyTimes.proj.{w} : SSet.{w + 1}) ⟶ underlying q :=
  underlyingMap F.functor F.functor_proj

/-- **Presheaf categories are dualisable.** -/
theorem isDualisable (S : PrLModel) (F : PresheafFunctor S.proj S.toPrL)
    (x : (underlying CatInftyTimes.proj.{0} : SSet.{1}) _⦋0⦌) :
    IsDualisable S.proj (F.value.app _ x) := by
  obtain ⟨hU, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor
    S.isSymmetricMonoidal.isCoCartesianFibration S.isEquivalence S.comp_proj
  have hr := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{0}
  obtain ⟨he, hec, -⟩ := CatTransfer.exists_inverse_preserving hU.isCoCartesianFibration
    hr.isCoCartesianFibration hE
  let C : SymmetricMonoidalInfinityCategory.{2} :=
    { total := SSet.uliftFunctor.{2}.obj S.V
      proj := SSet.uliftFunctor.{2}.map S.proj ≫ NFin.ofULift
      isSymmetricMonoidal := hU }
  let D : SymmetricMonoidalInfinityCategory.{2} :=
    { total := PrLTensor.{0, 1}
      proj := PrLTensor.proj
      isSymmetricMonoidal := hr }
  have hF : IsSymMonFunctor C.proj D.proj S.toPrL := ⟨he, hec⟩
  have hx : (SSet.uliftFunctor.{2}.map S.proj ≫ NFin.ofULift).app _
      (ULift.up (F.value.app _ x).1) = NFin.pt 1 :=
    congrArg (fun s : ComposableArrows FinPtd.{1} 0 =>
      (s ⋙ FinPtd.changeUniverse : ComposableArrows FinPtd.{2} 0))
        ((vertex_mem_fibre_iff _ _ _).1 (F.value.app _ x).2)
  let x' : (underlying C.proj : SSet.{2}) _⦋0⦌ :=
    ⟨ULift.up (F.value.app _ x).1, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  refine isDualisable_of_ulift (x' := x') rfl (IsEquivalence.isDualisable_of_app (C := C) (D := D)
    hF S.isEquivalence ?_)
  obtain ⟨x, hx₀⟩ := x
  obtain ⟨⟨m, A⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain ⟨Y, j, hj, hfree⟩ := F.isFreeCocompletion ⟨m, A⟩
  let v := S.toPrL.app (op ⦋0⦌) (ULift.up (F.functor.app _ (CoherentNerve.vertexOf ⟨m, A⟩)))
  have hY : (⟨m, Y⟩ : CatFamily.{1}) = PresentableFamily.toCatFamily (EnrichedFunctor.obj v
      ⟨⟨0⟩⟩ : PresentableFamily.subcategory.{0, 1}.Obj) :=
    congrArg (fun v : CatInftyTimes.{1} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatFamily.{1}))
      ((congrArg (CatInftyTimes.{1}.δ 0) hj.symm).trans (MapEdge.component F.yoneda rfl F.ι₁_yoneda
        (ULift.up (CoherentNerve.vertexOf ⟨m, A⟩))).tgt_eq)
  have hv := ((InfinityCat.underlyingMap S.toPrL hF.1).app _ x').2
  suffices ∀ (v : PrLTensor.{0, 1} _⦋0⦌) (hv : v ∈ (underlying PrLTensor.proj.{0, 1}).obj (op ⦋0⦌)),
      (⟨m, Y⟩ : CatFamily.{1}) = PresentableFamily.toCatFamily (EnrichedFunctor.obj v
        ⟨⟨0⟩⟩ : PresentableFamily.subcategory.{0, 1}.Obj) →
          IsDualisable PrLTensor.proj.{0, 1} ⟨v, hv⟩ from this v hv hY
  intro v hv hY
  obtain ⟨⟨n, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf v
  obtain rfl : n = 1 :=
    congrArg (fun v => (nerveEquiv v).card) ((vertex_mem_fibre_iff _ _ _).1 hv)
  obtain rfl : m = 1 := congrArg Sigma.fst hY
  obtain rfl : Y = _ := eq_of_heq (Sigma.mk.inj hY).2
  have key := PrLTensor.isDualisable_of_isFreeCocompletion (X := C 0) (hfree 0)
  have hC : (fun _ : Fin 1 => C 0) = C := funext fun i => congrArg C (Subsingleton.elim 0 i)
  refine (congrArg (IsDualisable PrLTensor.proj.{0, 1}) (Subtype.ext ?_)).mp key
  exact (CoherentNerve.eq_vertexOf_obj _).trans (congrArg (fun C : Fin 1 → PresentableObj.{0, 1} =>
    (CoherentNerve.vertexOf (⟨1, C⟩ : PresentableFamily.subcategory.{0, 1}.Obj) :
      PrLTensor.{0, 1} _⦋0⦌)) hC)

end PresheafFunctor

end InfinityCat

end
