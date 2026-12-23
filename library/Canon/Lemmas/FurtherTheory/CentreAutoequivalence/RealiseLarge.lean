/-
Braided autoequivalences of the centre are realised by bimodule categories in the next universe.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Realise
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Restrict
import Canon.Lemmas.TensorCat.KongZheng.InvertibleCentre
import Canon.Lemmas.TensorCat.SmallModel

/-!
# Realisations over fusion categories of any size

A fusion category `C` is tensor equivalent to a small one. A bimodule category over the latter that
realises the transported autoequivalence of the centre, with both actions restricted to `C`,
realises the given one.

* `FurtherTheory.CentreAutoequivalence.exists_realisation`: every braided autoequivalence of the
  centre of `C` is realised by a bimodule category on which the centre acts fully faithfully.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

universe w

namespace FurtherTheory.CentreAutoequivalence

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [IsFusion k C.carrier]

/-- A small model of `C` realises the braided autoequivalences of the centre of `C`. -/
theorem exists_realisation_of_equivalence {C₀ : FinTensorCat.{w, w, w} k} [IsFusion k C₀.carrier]
    (e : C.carrier ≌ C₀.carrier) [e.functor.Monoidal] [e.functor.Additive] [e.functor.Linear k]
    (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) [α.Braided]
    [α.Additive] [α.Linear k] [α.IsEquivalence] :
    ∃ M : FinBimodCat k C C, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
      (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence ∧
        ∃ φ : α ⋙ M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
          M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat,
          NatTrans.IsMonoidal φ.hom := by
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  have he : IsRightExactLinear k (e.functor ⋙ C₀.uliftUp) :=
    ⟨inferInstance, inferInstance, ⟨fun _ _ _ => inferInstance⟩⟩
  have hZ : (centreFunctor e).IsEquivalence := CenterTransport.centerFunctor_isEquivalence e
  let E := (centreFunctor e).asEquivalence
  let _ : E.functor.Braided := centreFunctorBraided e
  let _ : E.inverse.Braided := inverseBraided E
  have hE : E.IsMonoidal := isMonoidal_inverseMonoidal E
  have : E.functor.Additive :=
    ⟨fun {X Y f g} => Center.ext _ _ (e.functor.map_add (f := f.f) (g := g.f))⟩
  have : E.functor.Linear k :=
    ⟨fun {X Y} f r => Center.ext _ _ (e.functor.map_smul r f.f)⟩
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := E.inverseLinear (R := k)
  obtain ⟨M₀, hss, ⟨m, hm⟩, hL, φ, hφ⟩ :=
    exists_realisation_small (C := C₀) (E.inverse ⋙ α ⋙ E.functor)
  let L := M₀.leftCentreFunctor ⋙ DrinfeldCenter.forget M₀.oppositeEndCat
  let F := α ⋙ E.functor
  let χ : E.inverse ⋙ F ⋙ L ≅ M₀.rightCentreFunctor ⋙ DrinfeldCenter.forget M₀.oppositeEndCat :=
    (Functor.associator E.inverse F L).symm ≪≫ φ
  have hχ : NatTrans.IsMonoidal χ.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator E.inverse F L).inv ≫ φ.hom))
  let ψ : F ⋙ L ≅ E.functor ⋙ M₀.rightCentreFunctor ⋙ DrinfeldCenter.forget M₀.oppositeEndCat :=
    (F ⋙ L).leftUnitor.symm ≪≫ Functor.isoWhiskerRight E.unitIso (F ⋙ L) ≪≫
      Functor.associator E.functor E.inverse (F ⋙ L) ≪≫ Functor.isoWhiskerLeft E.functor χ
  have hψ : NatTrans.IsMonoidal ψ.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((F ⋙ L).leftUnitor.inv ≫ Functor.whiskerRight E.unit (F ⋙ L) ≫
      (Functor.associator E.functor E.inverse (F ⋙ L)).hom ≫ Functor.whiskerLeft E.functor χ.hom))
  let M := restrictSmall e M₀ he
  have : IsSemisimple M.carrier := M₀.isSemisimple_ulift
  have hne : ∃ m : M.carrier, ¬ IsZero m := ⟨⟨m⟩, fun h =>
    hm ⟨fun X => h.unique_to ⟨X⟩, fun X => h.unique_from ⟨X⟩⟩⟩
  refine ⟨M, inferInstance, hne, ?_, @exists_iso_restrictSmall _ _ _ _ e _ M₀ he α _ ψ hψ⟩
  have : IsFusion k (DrinfeldCenter C.carrier) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).Full :=
    ⟨fun η => exists_actCenterMap_restrictSmall e M₀ he
      (fun η₀ => L.map_surjective η₀) η⟩
  exact M.isEquivalence_of_full hne _ rfl

/-- **Every braided autoequivalence `α` of the centre of a fusion category is realised by a bimodule
category**: its endofunctors are the central left actions, and acting by `α z` from the left is
acting by `z` from the right. -/
theorem exists_realisation (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) [α.Braided]
    [α.Additive] [α.Linear k] [α.IsEquivalence] :
    ∃ M : FinBimodCat k C C, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
      (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence ∧
        ∃ φ : α ⋙ M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
          M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat,
          NatTrans.IsMonoidal φ.hom := by
  obtain ⟨D, _, _, _, _, hD, hDC⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, w, w} k C.carrier
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear (k := k)
  let C₀ : FinTensorCat.{w, w, w} k :=
    { carrier := D
      isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
      tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k D hD.rigid
      rigid := hD.rigid }
  have : IsFusion k C₀.carrier := hD
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C.carrier C₀.carrier).1 hDC.symm
  exact exists_realisation_of_equivalence e α

end FurtherTheory.CentreAutoequivalence
