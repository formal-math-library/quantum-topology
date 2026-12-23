import Canon.Bridge.Proofs.DerivedGeometry.PerfectSheafDualisable
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusExponential

/-!
# Pullbacks of the exponential crystal are dualisable

At every dg point a pullback of the exponential crystal has a frame, so its value is
quasi-isomorphic to the algebra of the point.  Hence it is perfect, and so dualisable.

## Main results

* `DerivedGeometry.Prestack.isPerfectObject_of_isFrame`: sheaves with frames are perfect.
* `LanglandsStatement.IsExponentialDModule.isDualisable_pullback`: pullbacks of the exponential
  crystal are dualisable.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry CommDGAlgCat
open MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- A module with a frame at level zero of the forms is perfect. -/
theorem IsFrame.isPerfect {R : CommDGAlgCat.{u} k} {N : SemifreeModule R.obj}
    {v : (DGModule.levelMod N (op ⦋0⦌)).toDGModule.cycles 0}
    (hv : IsFrame (DGModule.levelMod N (op ⦋0⦌)).toDGModule v) : N.toDGModule.IsPerfect := by
  obtain ⟨g, hg⟩ := hv.exists_quasiIso
  refine ⟨SemifreeModule.unit R.obj, ⟨_, (DGModule.homCycleOfHom g).2, fun n =>
    ⟨fun y hy => ?_, fun x hx h => (hg n).2 x hx h⟩⟩, ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (hg n).1 y hy
    exact ⟨x, hx, (QuotientAddGroup.eq_iff_sub_mem).2 hxy⟩
  · refine ⟨SemifreeModule.unit R.obj, inferInstanceAs (Finite PUnit.{u + 1}), _,
      (DGModule.homCycleOfHom (𝟙 _)).2, _, (DGModule.homCycleOfHom (𝟙 _)).2, ?_⟩
    convert AddSubgroup.zero_mem (DGModule.homBoundaries (SemifreeModule.unit R.obj).toDGModule
      (SemifreeModule.unit R.obj).toDGModule 0) using 1
    exact sub_eq_zero.2 (AddMonoidHom.ext fun _ => rfl)

end LanglandsStatement

namespace DerivedGeometry.Prestack

open LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A sheaf with a frame at every dg point is perfect. -/
theorem isPerfectObject_of_isFrame {Y : Prestack k} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ y M (_ : tupleOf ((sectionMap Y x).app _ y) = M) (j : Fin M.index.card),
      ∃ v, IsFrame (levelModule M j) v) : IsPerfectObject Y x := by
  intro y
  have h : tupleOf ((sectionMap Y x).app _ y) =
      tupleOf ((evaluation Y y ≫ (Mod _).ι).app _ x.1) :=
    congrArg tupleOf (evaluation_eq_section Y y x.1).symm
  intro a
  obtain ⟨v, hv⟩ := hx y _ h a
  exact IsFrame.isPerfect hv

end DerivedGeometry.Prestack

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **Pullbacks of the exponential crystal are dualisable.** -/
theorem IsExponentialDModule.isDualisable_pullback [Algebra ℚ k]
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) {Z : Prestack k}
    (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham) :
    IsDualisable (Prestack.qcohProj Z) ((Prestack.underlyingPullback c).app _ e) :=
  (Prestack.isDualisable_iff_isPerfectObject Z).2
    (Prestack.isPerfectObject_of_isFrame (he.exists_isFrame_pullback c))

end LanglandsStatement

end
