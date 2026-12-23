/-
The two ends of a visit at a fusion vertex as words of points.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitFamily
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitEnds

/-!
# The two ends of a visit at a fusion vertex

Seen from the tail of its edge, the point at which a visit leaves a fusion vertex has the bundle
of an entry at a splitting vertex and the point at which it enters that of an exit.  So the
bundles of the family of a visit at a fusion vertex are the words of its two points.

## Main definitions

* `LatticeConjectures.Modular.fusionExitIso`, `LatticeConjectures.Modular.fusionEntryIso`.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {p : P} {dir : E → D}

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)
  {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent) {r : D}
  (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r) {i : ℕ}
  (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ

omit [Fintype M] [DecidableEq M] in
/-- A dart at a vertex given by its leg has that leg. -/
theorem leg_dart (r : D) (l : Leg) : FusionVertex.leg Γ r (FusionVertex.dart Γ r l) = l := by
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  cases l <;> simp [FusionVertex.leg, FusionVertex.dart, n1, n2, n3]

/-- The word of the exit at a leg of a fusion vertex. -/
theorem exitWord_dart (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r) (l : Leg) :
    exitWord L dir p (FusionVertex.dart Γ r l) i =
      if FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l then
        [edgePoint L dir (L.exitPoint (L.entryPoint p i))] else [] := by
  have hz := (L.vert_exitPoint (L.entryPoint_side p i)).trans hv
  rw [exitWord]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, leg_dart hΓ]
  · rw [← h, FusionVertex.dart_leg hΓ hz]

/-- The word of the entry at a leg of a fusion vertex. -/
theorem entryWord_dart (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r) (l : Leg) :
    entryWord L dir p (FusionVertex.dart Γ r l) i =
      if FusionVertex.leg Γ r (L.entryPoint p i).1 = l then
        [edgePoint L dir (L.entryPoint p i)] else [] := by
  rw [entryWord]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, leg_dart hΓ]
  · rw [← h, FusionVertex.dart_leg hΓ hv]

include hr ho

omit hΓ [DecidableEq D] in
/-- At a fusion vertex the root is outgoing and the legs are incoming. -/
theorem dir_dart_iff (l : Leg) :
    b.1 (Γ.edge (FusionVertex.dart Γ r l)) = FusionVertex.dart Γ r l ↔ l = .root := by
  obtain ⟨hA, hB⟩ := hr
  cases l <;> simp [FusionVertex.dart, ho] <;> simp_all

include hv

/-- The bundle of a leaving point is the string of the point. -/
theorem entryObj_leg_exit :
    entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1)
        (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) =
      pointObj T (pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i)))) := by
  have h := dir_dart_iff (Γ := Γ) hr ho (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1)
  rw [FusionVertex.dart_leg hΓ ((L.vert_exitPoint (L.entryPoint_side p i)).trans hv)] at h
  unfold edgePoint
  revert h
  generalize FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = o
  intro h
  cases o <;> simp [h, entryObj, pointLabel_exitPoint, pointLabel_joinPoint, pointObj]

/-- The bundle of an entering point is the string of the point. -/
theorem exitObj_leg_entry :
    exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1)
        (FusionVertex.leg Γ r (L.entryPoint p i).1) =
      pointObj T (pointLabel L lab (edgePoint L b.1 (L.entryPoint p i))) := by
  have h := dir_dart_iff (Γ := Γ) hr ho (FusionVertex.leg Γ r (L.entryPoint p i).1)
  rw [FusionVertex.dart_leg hΓ hv] at h
  unfold edgePoint
  revert h
  generalize FusionVertex.leg Γ r (L.entryPoint p i).1 = o
  intro h
  cases o <;> simp [h, exitObj, pointLabel_entryPoint, pointLabel_joinPoint, pointObj]

/-- The bundle of the exit on the edge of a leg of a fusion vertex as the word of points there. -/
noncomputable def fusionExitIso (l : Leg) :
    entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) l ≅
      pointsObj T (pointLabel L lab) (exitWord L b.1 p (FusionVertex.dart Γ r l) i) :=
  if h : FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l then
    eqToIso ((congrArg (entryObj T (lab p) _) h.symm).trans
      (entryObj_leg_exit L T lab hΓ hr ho hv)) ≪≫ (ρ_ _).symm ≪≫
      eqToIso (congrArg (pointsObj T (pointLabel L lab))
        ((exitWord_dart L hΓ hv l).trans (if_pos h)).symm)
  else
    eqToIso (((exitObj_of_ne T (lab p) h).2).trans
      (congrArg (pointsObj T (pointLabel L lab))
        ((exitWord_dart L hΓ hv l).trans (if_neg h)).symm))

/-- The bundle of the entry on the edge of a leg of a fusion vertex as the word of points
there. -/
noncomputable def fusionEntryIso (l : Leg) :
    exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) l ≅
      pointsObj T (pointLabel L lab) (entryWord L b.1 p (FusionVertex.dart Γ r l) i) :=
  if h : FusionVertex.leg Γ r (L.entryPoint p i).1 = l then
    eqToIso ((congrArg (exitObj T (lab p) _) h.symm).trans
      (exitObj_leg_entry L T lab hΓ hr ho hv)) ≪≫ (ρ_ _).symm ≪≫
      eqToIso (congrArg (pointsObj T (pointLabel L lab))
        ((entryWord_dart L hΓ hv l).trans (if_pos h)).symm)
  else
    eqToIso (((exitObj_of_ne T (lab p) h).1).trans
      (congrArg (pointsObj T (pointLabel L lab))
        ((entryWord_dart L hΓ hv l).trans (if_neg h)).symm))

end LatticeConjectures.Modular
