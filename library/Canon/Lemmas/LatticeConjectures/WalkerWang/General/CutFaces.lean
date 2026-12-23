/-
The faces and the pieces of the cut surface.
-/
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutGaps
import Canon.Lemmas.CombinatorialMap.EdgeWord

/-!
# Faces and pieces of the cut surface

A face of the cut surface follows one side of a curve or goes round the rim at a dart, and its
connected components are the classes of adjacent gaps.

## Main definitions

* `LatticeConjectures.cutFace`: the face of a gap, a dart or a side of a curve.
* `LatticeConjectures.faceGap`: a gap on each face.

## Main results

* `LatticeConjectures.cutFace_faceGap`, `LatticeConjectures.cutFace_cutTurn_join`: a classifier.
* `LatticeConjectures.sup_sameCycle_iff`: the components are the classes of adjacent gaps.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- One step along the side of a curve keeps the entries. -/
theorem entersAt_chord_join_iff (p : P) (x : Γ.SidePoint L.mid L.corner) :
    EntersAt L.chord joinPoint L.start p (L.chord (joinPoint x)) ↔
      EntersAt L.chord joinPoint L.start p x := by
  rw [← L.isCurveFamily.entersAt_next_iff p (L.chord (joinPoint x)), L.chord_chord,
    joinPoint_joinPoint]

open Classical in
/-- The side of a curve at a point: the curve, and whether it enters there. -/
noncomputable def sideFace (x : Γ.SidePoint L.mid L.corner) : P × Bool :=
  (Modular.pointCurve L x,
    decide (EntersAt L.chord joinPoint L.start (Modular.pointCurve L x) x))

/-- One step along the side of a curve keeps the side. -/
theorem sideFace_chord_join (x : Γ.SidePoint L.mid L.corner) :
    sideFace L (L.chord (joinPoint x)) = sideFace L x := by
  simp only [sideFace, Modular.pointCurve_chord, Modular.pointCurve_joinPoint]
  refine Prod.ext rfl (decide_eq_decide.2 ?_)
  rw [entersAt_chord_join_iff, Modular.pointCurve_chord, Modular.pointCurve_joinPoint]

/-- The dart that names the face round the rim at the end of a side: the dart whose upper middle
ends in that face. -/
def rimDart (Γ : CombinatorialMapB D V E F) : D × Bool × Bool → D
  | (d, false, true) => d
  | (d, true, true) => Γ.flip (Γ.rot d)
  | (d, false, false) => Γ.flip d
  | (d, true, false) => d

omit [DecidableEq D] in
/-- One step round the rim keeps the face. -/
theorem rimDart_rimStep (Γ : CombinatorialMapB D V E F) :
    ∀ k, rimDart Γ (rimStep (Γ := Γ) k) = rimDart Γ k
  | (d, false, true) => by simp [rimDart, rimStep, Γ.flip_flip]
  | (d, true, true) => rfl
  | (d, false, false) => rfl
  | (d, true, false) => rfl

/-- The face of a gap as a dart of the cut surface. -/
noncomputable def cutFace (g : L.Gap) : D ⊕ P × Bool :=
  ((gapEquiv L).symm g).elim (Sum.inr ∘ sideFace L) (Sum.inl ∘ rimDart Γ)

/-- A gap on each face. -/
def faceGap : D ⊕ P × Bool → L.Gap
  | Sum.inl d => rimGap L (d, false, true)
  | Sum.inr (p, b) => sideGap L (if b then L.start p else L.chord (L.start p))

/-- The face at the side of a curve. -/
theorem cutFace_sideGap (x : Γ.SidePoint L.mid L.corner) :
    cutFace L (sideGap L x) = Sum.inr (sideFace L x) := by
  rw [cutFace, show (gapEquiv L).symm (sideGap L x) = Sum.inl x from
    (gapEquiv L).symm_apply_eq.2 rfl]
  rfl

/-- The face round the rim. -/
theorem cutFace_rimGap (k : D × Bool × Bool) :
    cutFace L (rimGap L k) = Sum.inl (rimDart Γ k) := by
  rw [cutFace, show (gapEquiv L).symm (rimGap L k) = Sum.inr k from
    (gapEquiv L).symm_apply_eq.2 rfl]
  rfl

/-- The face is constant along the cycles of the step round a face. -/
theorem cutFace_cutTurn_join (g : L.Gap) :
    cutFace L (cutTurn L (joinGapPerm L g)) = cutFace L g := by
  obtain ⟨(x | k), rfl⟩ := (gapEquiv L).surjective g
  · change cutFace L (cutTurn L (joinGapPerm L (sideGap L x))) = cutFace L (sideGap L x)
    rw [cutTurn_join_sideGap, cutFace_sideGap, cutFace_sideGap, sideFace_chord_join]
  · change cutFace L (cutTurn L (joinGapPerm L (rimGap L k))) = cutFace L (rimGap L k)
    rw [cutTurn_join_rimGap, cutFace_rimGap, cutFace_rimGap, rimDart_rimStep]

/-- The chosen gap of a face lies on it. -/
theorem cutFace_faceGap (k : D ⊕ P × Bool) : cutFace L (faceGap L k) = k := by
  rcases k with d | ⟨p, _ | _⟩
  · exact cutFace_rimGap L _
  · have hp := IsCurveFamily.entersAt_start (α := L.chord) (β := joinPoint) (start := L.start) p
    have hc : Modular.pointCurve L (L.chord (L.start p)) = p :=
      Modular.eq_pointCurve (Or.inr ((L.chord_chord _).symm ▸ hp))
    simp [faceGap, cutFace_sideGap, sideFace, hc, L.isCurveFamily.not_entersAt_chord hp]
  · have hp := IsCurveFamily.entersAt_start (α := L.chord) (β := joinPoint) (start := L.start) p
    simp [faceGap, cutFace_sideGap, sideFace, Modular.eq_pointCurve (Or.inl hp), hp]

/-- A gap and the next one round its region are on one cycle of the turn. -/
theorem sameCycle_gapNext (g : L.Gap) : (cutTurn L).SameCycle g (gapNext L g) := by
  rcases Bool.eq_false_or_eq_true g.2.2.1 with h | h
  · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    rw [zpow_one, cutTurn_of_top L ((sheet_gapNext L g).trans h), gapPrev_gapNext]
  · exact ⟨1, by rw [zpow_one, cutTurn_of_bottom L h]⟩

/-- Two gaps are in one component of the cut surface exactly when they are in one class of
adjacent gaps. -/
theorem sup_sameCycle_iff (g g' : L.Gap) :
    (Equiv.Perm.SameCycle.setoid (cutTurn L) ⊔ Equiv.Perm.SameCycle.setoid (joinGapPerm L)) g g' ↔
      Quot.mk L.AreAdjacent g = Quot.mk L.AreAdjacent g' := by
  constructor
  · have hturn : ∀ a, Quot.mk L.AreAdjacent (gapNext L a) = Quot.mk L.AreAdjacent a := by
      intro a
      rcases eq_gapBefore_or_last L a with ⟨x, rfl⟩ | h
      · rw [gapNext_gapBefore]
        refine Quot.sound (Or.inr (Or.inr (Or.inr ⟨L.chord x, rfl, ?_⟩)))
        rw [L.chord_chord]
        rfl
      · obtain ⟨d, c, t, i⟩ := a
        dsimp only at h
        rw [h, gapNext_last]
        refine (Quot.sound ?_).symm
        cases c
        · exact Or.inr (Or.inl ⟨d, t, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩))
    refine fun h => (sup_le (c := Setoid.ker (Quot.mk L.AreAdjacent)) ?_ ?_) h
    · refine fun a b hab => apply_eq_of_sameCycle (fun c => ?_) hab
      rcases Bool.eq_false_or_eq_true c.2.2.1 with h | h
      · rw [cutTurn_of_top L h]
        conv_rhs => rw [← gapNext_gapPrev L c]
        rw [hturn]
      · rw [cutTurn_of_bottom L h, hturn]
    · refine fun a b hab => apply_eq_of_sameCycle (fun c => ?_) hab
      exact (Quot.sound (show L.AreAdjacent c (joinGapPerm L c) from Or.inl rfl)).symm
  · intro h
    have hl : ∀ a b, (cutTurn L).SameCycle a b →
        (Equiv.Perm.SameCycle.setoid (cutTurn L) ⊔
          Equiv.Perm.SameCycle.setoid (joinGapPerm L)) a b :=
      fun a b hab => (le_sup_left : Equiv.Perm.SameCycle.setoid (cutTurn L) ≤ _) hab
    induction Quot.eqvGen_exact h with
    | rel a b hab =>
      rcases hab with rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact (le_sup_right : Equiv.Perm.SameCycle.setoid (joinGapPerm L) ≤ _)
          ⟨1, by rw [zpow_one]; rfl⟩
      · refine hl _ _ ?_
        have := sameCycle_gapNext L ⟨d, false, t, Fin.last _⟩
        rwa [gapNext_last] at this
      · refine hl _ _ ?_
        have := sameCycle_gapNext L ⟨d, true, t, Fin.last _⟩
        rwa [gapNext_last] at this
      · refine hl _ _ (Equiv.Perm.SameCycle.symm ?_)
        have := sameCycle_gapNext L (gapBefore L (L.chord x))
        rwa [gapNext_gapBefore, L.chord_chord] at this
    | refl a => exact Setoid.refl' _ a
    | symm a b hab ih => exact Setoid.symm' _ (ih (Quot.eqvGen_sound hab))
    | trans a b c hab hbc ih ih' =>
      exact Setoid.trans' _ (ih (Quot.eqvGen_sound hab)) (ih' (Quot.eqvGen_sound hbc))

end LatticeConjectures
