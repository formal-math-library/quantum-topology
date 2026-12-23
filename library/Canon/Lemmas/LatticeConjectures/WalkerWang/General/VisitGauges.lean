/-
The ends of a visit at the legs of a splitting vertex as bundles.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitBundles
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitEnds

/-!
# The ends of a visit at the legs as bundles

At a splitting vertex the exit and the entry of a visit are, on the edge of each leg, the string
of one point in its sheet or nothing.

## Main definitions

* `LatticeConjectures.Modular.exitGauge`, `LatticeConjectures.Modular.entryGauge`: the bundles of
  a string as those of the exit and of the entry in their sheets.

## Main results

* `LatticeConjectures.Modular.exitGauge_of_eq`, `LatticeConjectures.Modular.exitGauge_of_ne`.
* `LatticeConjectures.Modular.entryGauge_of_eq`, `LatticeConjectures.Modular.entryGauge_of_ne`.
* `LatticeConjectures.Modular.edgePoint_eq_self`, `LatticeConjectures.Modular.edgePoint_eq_join`.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {i : ℕ}
  {b : {dir : E → D // Γ.IsBranching dir}} {r : D}

section EdgePoint

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
include hΓ hr hin hy

/-- Off the root a point is its own point on its edge. -/
theorem edgePoint_eq_self (h : legOf Γ r y.1 ≠ .root) : edgePoint L b.1 y = y := by
  have hd := (dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r y.1)).2 h
  rw [dartOf_legOf hΓ hy] at hd
  exact if_pos hd

/-- On the root the point on the edge is the one across. -/
theorem edgePoint_eq_join (h : legOf Γ r y.1 = .root) : edgePoint L b.1 y = joinPoint y := by
  have hd := mt (dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r y.1)).1 (not_not.2 h)
  rw [dartOf_legOf hΓ hy] at hd
  exact if_neg hd

end EdgePoint

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (lab : P → M)
  (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)

/-- The bundle of an exit on the edge of a leg as the exit in its sheet. -/
noncomputable def exitGauge (l : Leg) :
    exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) l ⟶
      wordBundle T (pointLabel L lab) (exitSheets L b.1 p (dartOf Γ r l) i) :=
  (exitIso L T lab hΓ hr hin hv l).hom ≫
    (sheetIso T (pointLabel L lab) (fun x => x.2.2.1)
      (length_exitWord_le L (dartOf Γ r l) i)).hom

/-- The bundle of an entry on the edge of a leg as the entry in its sheet. -/
noncomputable def entryGauge (l : Leg) :
    entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) l ⟶
      wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r l) i) :=
  (entryIso L T lab hΓ hr hin hv l).hom ≫
    (sheetIso T (pointLabel L lab) (fun x => x.2.2.1)
      (length_entryWord_le L (dartOf Γ r l) i)).hom

section Sheets

variable {α : Type*} {pt : α → M × Bool} {over : α → Bool} {w : List α}

/-- The string of one point put in its sheet, between equal objects. -/
theorem eqToHom_comp_sheetIso_single {a : α} (hw : w = [a]) (h : w.length ≤ 1) {X Y : T.Obj}
    (hY : Y = X) (hX : X = pointObj T (pt a)) :
    ∃ e : sheetsOf over w = singleWords (over a) a,
      eqToHom hY ≫ ((eqToIso hX ≪≫ (ρ_ _).symm ≪≫
          eqToIso (congrArg (pointsObj T pt) hw.symm)).hom ≫ (sheetIso T pt over h).hom) ≫
            eqToHom (congrArg (wordBundle T pt) e) =
        eqToHom (hY.trans hX) ≫ (singleBundle T pt a (over a)).hom := by
  subst hY hX
  obtain ⟨e, he⟩ := sheetIso_of_singleton (T := T) (pt := pt) hw h (over := over)
  refine ⟨e, ?_⟩
  simpa using he

/-- Nothing put in its sheet, between equal objects. -/
theorem eqToHom_comp_sheetIso_nil (hw : w = []) (h : w.length ≤ 1) {X : T.Obj}
    (hX : X = 𝟙_ T.Obj) :
    ∃ e : sheetsOf over w = fun _ => [],
      eqToHom hX.symm ≫ ((eqToIso (hX.trans (congrArg (pointsObj T pt) hw.symm))).hom ≫
          (sheetIso T pt over h).hom) ≫ eqToHom (congrArg (wordBundle T pt) e) =
        emptyBundle pt rfl := by
  subst hX
  obtain ⟨e, he⟩ := sheetIso_of_nil (T := T) (pt := pt) hw h (over := over)
  refine ⟨e, ?_⟩
  simpa using he

end Sheets

/-- On the edge of its leg an exit is the string of its point. -/
theorem exitGauge_of_eq {l : Leg} (h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l)
    {Y : T.Obj} (hY : Y = exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) l)
    (hp : Y = pointObj T (pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))))) :
    ∃ e : exitSheets L b.1 p (dartOf Γ r l) i =
        singleWords (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))).2.2.1
          (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))),
      eqToHom hY ≫ exitGauge lab hΓ hr hin hv l ≫
          eqToHom (congrArg (wordBundle T (pointLabel L lab)) e) =
        eqToHom hp ≫ (singleBundle T (pointLabel L lab)
          (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))) _).hom := by
  rw [exitGauge, exitIso, dif_pos h]
  exact eqToHom_comp_sheetIso_single ((exitWord_dartOf L hΓ hv l).trans (if_pos h)) _ hY
    ((congrArg (exitObj T (lab p) _) h.symm).trans (exitObj_self L T lab hΓ hr hin hv))

/-- On the edges of the other legs an exit has nothing. -/
theorem exitGauge_of_ne {l : Leg} (h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 ≠ l) :
    ∃ e : exitSheets L b.1 p (dartOf Γ r l) i = fun _ => [],
      eqToHom (exitObj_of_ne T (lab p) h).1.symm ≫ exitGauge lab hΓ hr hin hv l ≫
          eqToHom (congrArg (wordBundle T (pointLabel L lab)) e) =
        emptyBundle (pointLabel L lab) rfl := by
  rw [exitGauge, exitIso, dif_neg h]
  exact eqToHom_comp_sheetIso_nil ((exitWord_dartOf L hΓ hv l).trans (if_neg h)) _
    (exitObj_of_ne T (lab p) h).1

/-- On the edge of its leg an entry is the string of its point. -/
theorem entryGauge_of_eq {l : Leg} (h : legOf Γ r (L.entryPoint p i).1 = l)
    {Y : T.Obj} (hY : Y = entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) l)
    (hp : Y = pointObj T (pointLabel L lab (edgePoint L b.1 (L.entryPoint p i)))) :
    ∃ e : entrySheets L b.1 p (dartOf Γ r l) i =
        singleWords (edgePoint L b.1 (L.entryPoint p i)).2.2.1
          (edgePoint L b.1 (L.entryPoint p i)),
      eqToHom hY ≫ entryGauge lab hΓ hr hin hv l ≫
          eqToHom (congrArg (wordBundle T (pointLabel L lab)) e) =
        eqToHom hp ≫ (singleBundle T (pointLabel L lab)
          (edgePoint L b.1 (L.entryPoint p i)) _).hom := by
  rw [entryGauge, entryIso, dif_pos h]
  exact eqToHom_comp_sheetIso_single ((entryWord_dartOf L hΓ hv l).trans (if_pos h)) _ hY
    ((congrArg (entryObj T (lab p) _) h.symm).trans (entryObj_self L T lab hΓ hr hin hv))

/-- On the edges of the other legs an entry has nothing. -/
theorem entryGauge_of_ne {l : Leg} (h : legOf Γ r (L.entryPoint p i).1 ≠ l) :
    ∃ e : entrySheets L b.1 p (dartOf Γ r l) i = fun _ => [],
      eqToHom (exitObj_of_ne T (lab p) h).2.symm ≫ entryGauge lab hΓ hr hin hv l ≫
          eqToHom (congrArg (wordBundle T (pointLabel L lab)) e) =
        emptyBundle (pointLabel L lab) rfl := by
  rw [entryGauge, entryIso, dif_neg h]
  exact eqToHom_comp_sheetIso_nil ((entryWord_dartOf L hΓ hv l).trans (if_neg h)) _
    (exitObj_of_ne T (lab p) h).2

end LatticeConjectures.Modular
