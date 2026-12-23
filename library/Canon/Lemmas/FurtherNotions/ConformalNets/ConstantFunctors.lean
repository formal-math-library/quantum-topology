/-
Functors to defects and to sectors that are not isomorphic.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteSets

/-!
# Constant functors to defects and sectors

The functions on the empty set form a net with zero algebras, which is not isomorphic to the net of
a point. So from every nonempty category there are two constant functors to defects, and two to
sectors, that are not isomorphic.

## Main results

* `FurtherNotions.ConformalNets.exists_defectFunctors`: two functors to defects.
* `FurtherNotions.ConformalNets.exists_sectorFunctors`: two functors to sectors.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

/-- The net of the empty set is not that of a point. -/
theorem isEmpty_hom_setNet : IsEmpty (setNet Empty ⟶ setNet Unit) := ⟨fun (α : NetIso _ _) => by
  let I : Interval := BiInterval.standard.toInterval
  have h0 : (1 : ((setNet Empty).net.alg I).Elements) = 0 :=
    (isPointNet_constantPoint.coordinates I).ext fun k => k.elim
  have h1 := congrArg (fun x => (constantPoint ()).character I (α.hom I x)) h0
  simp only [map_one, map_zero] at h1
  exact one_ne_zero h1⟩

variable (C : Type*) [Category C] [Nonempty C]

/-- **Two constant functors to defects that are not isomorphic.** -/
theorem exists_defectFunctors : ∃ F G : C ⥤ DefectObj, IsEmpty (F ≅ G) :=
  ⟨(Functor.const C).obj ⟨_, _, Defect.identity (setNet Empty)⟩,
    (Functor.const C).obj ⟨_, _, Defect.identity (setNet Unit)⟩, ⟨fun τ =>
      isEmpty_hom_setNet.false (DefectObj.srcFunctor.map (τ.hom.app (Classical.arbitrary C)))⟩⟩

/-- **Two constant functors to sectors that are not isomorphic.** -/
theorem exists_sectorFunctors (O : Operations) : ∃ F G : C ⥤ SectorObj, IsEmpty (F ≅ G) :=
  ⟨(Functor.const C).obj ⟨_, _, _, _, O.vacuum (Defect.identity (setNet Empty))⟩,
    (Functor.const C).obj ⟨_, _, _, _, O.vacuum (Defect.identity (setNet Unit))⟩, ⟨fun τ =>
      isEmpty_hom_setNet.false ((SectorObj.upperFunctor ⋙ DefectObj.srcFunctor).map
        (τ.hom.app (Classical.arbitrary C)))⟩⟩

end FurtherNotions.ConformalNets
