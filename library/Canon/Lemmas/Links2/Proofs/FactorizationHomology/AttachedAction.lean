/-
Attaching a disc acts as the official module category of a marked interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachedAction
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingElements

/-!
# The action given by attaching a disc

The proofs of the theorems on factorization homology attach a disc to an object of a disc functor.
When the values are those of an official factorization homology with the module category of an
interval marked in the boundary of a surface, this is the official action.

## Main definitions

* `Published2.Links.FactorizationHomology.attachedActionIso`: the action of any data of an object
  beside a disc.

## Main results

* `Published2.Links.FactorizationHomology.exists_attachedAction_iso`: the official action.
-/

universe vA uA v u w vM uM

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology
  FactorizationHomology.Bridge FactorizationHomology.Mfld2Op PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace Published2.Links.FactorizationHomology

section Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] {K : PlaneCoordinates F A}
  {X₀ Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M} (D : DiscElements K e Φ Xd)
  [(pairingFunctor K D.fstBase D.sndBase).IsEquivalence]

/-- The object of a pair is the given one. -/
def pairObjectIsoValue : pairObject K e D.fstBase D.sndBase ≅ D.value :=
  let Q := pairingFunctor K D.fstBase D.sndBase
  let i : e.functor.prod K.one ≅ D.value ⋙ Q :=
    NatIso.ofComponents (fun p => Iso.prod (D.fstIso.symm.app p) (D.sndIso.symm.app p))
      fun f => Prod.ext (D.fstIso.inv.naturality f) (D.sndIso.inv.naturality f)
  Functor.isoWhiskerRight i Q.inv ≪≫ D.value.associator Q Q.inv ≪≫
    Functor.isoWhiskerLeft D.value Q.asEquivalence.unitIso.symm ≪≫ D.value.rightUnitor

/-- Attaching the disc acts as the data of the object beside a disc say. -/
def attachedActionIso : attachedAction K e D.fstBase D.sndBase D.attachBase ≅ Φ :=
  let i : pairObject K e D.fstBase D.sndBase ⋙ F.app D.attachBase ⋙ e.inverse ≅
      Functor.uncurry.obj Φ.flip :=
    Functor.isoWhiskerRight (pairObjectIsoValue D) _ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight D.attachIso e.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Functor.uncurry.obj Φ.flip) e.unitIso.symm ≪≫
      (Functor.uncurry.obj Φ.flip).rightUnitor
  (flipFunctor _ _ _).mapIso (Functor.curry.mapIso i ≪≫ Functor.currying.unitIso.symm.app Φ.flip)

end Elements

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalCategory.MonoidalRightAction A.carrier M.carrier]

/-- When `M` is the module category of an interval in the boundary of `S`, for the factorization
homology `𝔽`, attaching a disc to `S` along the interval is the official action on `M`, in any
coordinates that are the objects of `A` at one plane: keeping `S` and keeping the disc identify the
value of `𝔽` beside a disc with the pairs of objects, and the attaching embedding takes a pair to
the object acted on. -/
theorem exists_attachedAction_iso (hM : IsIntervalModuleOf 𝔽 c A θ M)
    {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η : K.one ≅ planeIn hM.2.1) :
    ∃ _ : (pairingFunctor K (X₀ := ⟨single S, trivial⟩) (Xd := ⟨withDisk S, trivial⟩)
        (Fam.memberHom (withDisk S) 0) (Fam.memberHom (withDisk S) 1)).IsEquivalence,
      Nonempty (attachedAction K (surfaceEquiv hM.2.1) (Xd := ⟨withDisk S, trivial⟩)
          (Fam.memberHom (withDisk S) 0) (Fam.memberHom (withDisk S) 1)
          (attachHom c hM.2.1.choose) ≅
        MonoidalCategory.MonoidalRightAction.curriedAction A.carrier M.carrier) := by
  let D := readingElements hM.2.1 hM.1.2.1.1 η hM.2.1.choose
  have hD : (pairingFunctor K D.fstBase D.sndBase).IsEquivalence :=
    isEquivalence_pairFst_prod'_snd hM.2.1 hM.1.2.1.1 η
  exact ⟨hD, ⟨attachedActionIso D⟩⟩

end Published2.Links.FactorizationHomology

end
