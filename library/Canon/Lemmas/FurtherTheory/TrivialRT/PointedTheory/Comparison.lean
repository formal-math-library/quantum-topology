import Canon.Lemmas.FurtherTheory.TrivialRT.BallStates
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.Coordinates
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SameStates

/-!
# The trivial theory with points and other theories with points

Every theory that extends the trivial theory without points agrees with the trivial theory with
points, whose labels have the states of its own.

* `DefectTQFT.exists_hasStates`: every label of points has the states of one of the trivial theory.
* `DefectTQFT.exists_isTrivialRTTheory`: the trivial theory with points.
-/

universe u

open CategoryTheory DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.PointDefects

noncomputable section

namespace DefectTQFT

open Ribbonisation

variable {k : Type u} [Field k] {D : DefectData.{u + 1} 3} {h : DefectMap (eulerRTData k) D}
  {Z' : DefectObj D ⥤ ModuleCat.{u} k} [Z'.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    (h.functor ⋙ Z').obj X →ₗ[k] (EndColouring X.complex → k)}

/-- A label of points has the states of a label of the trivial theory. -/
theorem exists_hasStates (hι : IsEulerRTTheory (h.functor ⋙ Z') ι) {p : D.Label 0}
    (S : PointSphere (eulerRTData k)) (hS : Class.mk (h.obj S.1).complex = D.adjacency 0 p 1) :
    ∃ x, HasStates ι p x := by
  obtain ⟨x, hx, hst⟩ := PointDefect.exists_of_isPointBall h hι S.2 hS
  let S' : PointSphere (eulerRTData k) :=
    ⟨⟨S.1.complex.reverse, fun v hv => (S.1.isModelled v hv).reverse Nat.one_pos⟩, S.2.reverse⟩
  have hS' : Class.mk (h.obj S'.1).complex = D.adjacency 0 p (-1) :=
    (congrArg Class.mk (mapLabel_reverse _ _)).trans
      ((congrArg Class.reverse hS).trans (D.adjacency_neg 0 p).symm)
  obtain ⟨y, hy, hst'⟩ := PointDefect.exists_of_isPointBall h hι S'.2 hS'
  refine ⟨⟨fun s => if s = 1 then x else y, hy.symm.trans (congrArg Class.reverse hx)⟩,
    fun s => ?_, fun s => ?_⟩ <;> rcases Int.units_eq_one_or s with rfl | rfl
  exacts [⟨S, hx, hS⟩, ⟨S', hy, hS'⟩, hst, hst']

/-- **The trivial theory with points exists.**  On bordisms without points it is every theory that
extends the trivial theory without points, and labels with the same states correspond. -/
theorem exists_isTrivialRTTheory (hι : IsEulerRTTheory (h.functor ⋙ Z') ι) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided)
      (e : (addPoints k).functor ⋙ Z ≅ h.functor ⋙ Z'), NatTrans.IsMonoidal e.hom ∧
        IsTrivialRTTheory Z ∧ ∀ {p x}, HasStates ι p x → SameStates e x p := by
  obtain ⟨Z, _, e, _, he⟩ := exists_extension_pointDefect hι
  exact ⟨Z, inferInstance, e, inferInstance,
    isTrivialRTTheory_of_isEulerRTTheory (hι.of_iso e) he, fun hp => hp.sameStates hι he⟩

end DefectTQFT
