import Canon.Lemmas.DerivedGeometry.UniversalPointColimit
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets

/-!
# Prestacks over the Ran space as colimits

The Ran space of a curve `X` is the colimit of the powers `(X^I)_dR` over non-empty finite sets and
surjections, and a prestack over it is the colimit of its restrictions to the powers.  So a prestack
over the Ran space is given by its restrictions and their maps along the diagonals.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.1.2.

## Main results

* `LanglandsSpectral.nonempty_isColimit_of_restrictions`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- **A prestack over the Ran space is the colimit of its restrictions to the powers.** -/
theorem nonempty_isColimit_of_restrictions {F : FiniteSurjections.{u}ᵒᵖ ⥤ Prestack k}
    (c : Cocone F) (p : c.pt ⟶ Prestack.ranSpace X)
    (a : ∀ I : FiniteSurjections.{u}, F.obj (op I) ⟶ tuplesDeRham X I.carrier)
    (ha : ∀ {I J : FiniteSurjections.{u}} (f : I ⟶ J),
      F.map f.op ≫ a I = a J ≫ tuplesDiagonal X f.toFun)
    (sq : ∀ I : FiniteSurjections.{u}, IsPullback (Prestack.Hom.points (c.ι.app (op I)))
      (Prestack.Hom.points (a I)) (Prestack.Hom.points p)
      (Prestack.Hom.points (tupleRange X I.carrier))) :
    Nonempty (IsColimit c) := by
  let D : FiniteSurjections.{u}ᵒᵖ ⥤ Prestack k :=
    { obj I := tuplesDeRham X I.unop.carrier
      map f := tuplesDiagonal X f.unop.toFun
      map_id _ := tuplesDiagonal_id X
      map_comp f g := tuplesDiagonal_comp X g.unop.toFun f.unop.toFun }
  let r : Cocone D :=
    { pt := Prestack.ranSpace X
      ι :=
        { app I := tupleRange X I.unop.carrier
          naturality _ _ f := (tuplesDiagonal_tupleRange X f.unop.surjective).trans
            (Category.comp_id _).symm } }
  refine Prestack.nonempty_isColimit_of_isPullback r
    (fun I => isDiscreteLeftFibration_tupleRange X I.unop.carrier) (fun S => ?_) c
    { app I := a I.unop, naturality _ _ f := ha f.unop } p fun I => sq I.unop
  obtain ⟨T, s, hs, hu⟩ := exists_universal_tuple X S
  refine ⟨op (ULift.down T), s, hs, fun I t ht => ?_⟩
  obtain ⟨f, hf, -⟩ := hu (AsSmall.up.obj I.unop) t ht
  exact ⟨(ULift.down f).op, hf⟩

end LanglandsSpectral

end
