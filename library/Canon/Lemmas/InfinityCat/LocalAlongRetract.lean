import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Locality along retracts

## Main result

* `SSet.IsLocalAlong.of_retractArrow`: a left fibration is local along a retract of a map along
  which it is local.
-/

universe u

open CategoryTheory

namespace SSet

variable {B : SSet.{u}} {W T T' U U' : Over B}

/-- A left fibration is local along a retract of a map along which it is local. -/
theorem IsLocalAlong.of_retractArrow (hW : leftFibrations W.hom) {g : T ⟶ T'} {h : U ⟶ U'}
    (r : RetractArrow g h) (H : IsLocalAlong h W) : IsLocalAlong g W := by
  have (V : Over B) : KanComplex (InfinityCat.mapOver V.hom W.hom) := hW.kanComplex_mapOver V.hom
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at H ⊢
  have key {V V' : Over B} {a b : V ⟶ V'} (e : a = b) :
      InfinityCat.mapOver.precomp a.left (Over.w a) W.hom =
        InfinityCat.mapOver.precomp b.left (Over.w b) W.hom := by
    subst e
    rfl
  refine .of_retractArrow (h := {
    i := Arrow.homMk (InfinityCat.mapOver.precomp r.r.right.left (Over.w _) W.hom)
      (InfinityCat.mapOver.precomp r.r.left.left (Over.w _) W.hom) ?_
    r := Arrow.homMk (InfinityCat.mapOver.precomp r.i.right.left (Over.w _) W.hom)
      (InfinityCat.mapOver.precomp r.i.left.left (Over.w _) W.hom) ?_
    retract := Arrow.hom_ext _ _ ?_ ?_ }) H
  · exact (precomp_comp _ _ W).symm.trans ((key r.r.w.symm).trans (precomp_comp _ _ W))
  · exact (precomp_comp _ _ W).symm.trans ((key r.i.w.symm).trans (precomp_comp _ _ W))
  · exact (precomp_comp _ _ W).symm.trans ((key r.right.retract).trans (precomp_id _ W))
  · exact (precomp_comp _ _ W).symm.trans ((key r.left.retract).trans (precomp_id _ W))

end SSet
