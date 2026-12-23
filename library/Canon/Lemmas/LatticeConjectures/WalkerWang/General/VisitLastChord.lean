/-
The end of the last chord of a visit leaves a splitting vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitLeave
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitGauges
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitProgress

/-!
# The end of the last chord leaves

After its last chord the end of a visit stands on the edge of the leg by which it leaves, and all
other points of the visit are passed.  Joined to that leg it gives the open vertex of the whole
visit, times the twist of the last chord.

## Main results

* `LatticeConjectures.Modular.leave_passedVertex`.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  BraidSlide

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {p : P} {r : D}
  {i : ℕ} (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  (hi : i < L.visitCount p) (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (lab : P → M) (B : T.Braiding)

include hi in
/-- After the last chord all corners of the visit are passed. -/
theorem passedVertex_last_corner :
    (fun j => ((legVertex L b p r i).corner j).filter
      (passedPoint L (L.entryPoint p i) (L.visitLength (L.entryPoint p i) - 1))) =
      (legVertex L b p r i).corner := by
  classical
  refine funext fun j => List.filter_eq_self.2 fun x hx => ?_
  obtain ⟨hx, hv⟩ := List.mem_filter.1 hx
  have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1
  rw [passedPoint_last hi, hv, Bool.true_and, decide_eq_true_eq]
  rintro rfl
  rw [L.exitPoint_side (L.entryPoint_side p i)] at hc
  exact Bool.noConfusion hc

/-- An exit is the string of its point on its edge. -/
theorem exitGauge_eq_singleBundle {l : Leg}
    (h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l) {w : Γ.SidePoint L.mid L.corner}
    (hw : edgePoint L b.1 (L.exitPoint (L.entryPoint p i)) = w) {q : M × Bool}
    (hq : pointLabel L lab w = q) {t : Bool} (ht : w.2.2.1 = t)
    (hY : pointObj T q = exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) l) :
    ∃ e : exitSheets L b.1 p (dartOf Γ r l) i = singleWords t w,
      (eqToHom hY ≫ exitGauge lab hΓ hr hin hv l) ≫
          eqToHom (congrArg (wordBundle T (pointLabel L lab)) e) =
        (pointEq hq).inv ≫ (singleBundle T (pointLabel L lab) w t).hom := by
  subst hw hq ht
  obtain ⟨e, he⟩ := exitGauge_of_eq lab hΓ hr hin hv h hY rfl
  exact ⟨e, (Category.assoc _ _ _).trans he⟩

include hr hin hi B in
open Classical in
/-- Without the partner of the leaving point the words before the exit have cups. -/
theorem exists_isCups_passedVertex_last :
    ∃ f, IsCups (obj := fun a => pointObj T (pointLabel L lab a)) (vertexChord L false)
        (cupAt (pointLabel_vertexChord lab false))
        (((passedVertex L b p r i (L.visitLength (L.entryPoint p i) - 1)).word joinPoint
            (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)).2.2.1).filter
          fun x => decide (x ≠ vertexChord L false
            (L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i))))) f := by
  have hx := L.entryPoint_side p i
  have hn : L.visitLength (L.entryPoint p i) - 1 < L.visitLength (L.entryPoint p i) :=
    Nat.sub_lt (L.visitLength_spec hx).1 Nat.one_pos
  have hexit : L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)) =
      L.exitPoint (L.entryPoint p i) := rfl
  rw [passedVertex_word hr hin hi hn, List.filter_filter]
  refine (hasCups_legVertex hr hin lab B).exists_filter _ B (involutive_vertexChord false) _
    fun x hx' => ?_
  have hxi := ((mem_legVertex_word hr hin hi).1 hx').2.2
  change (decide (L.chord x ≠ L.chord (L.chord _)) && passedPoint L _ _ (L.chord x)) = _
  rw [passedPoint_last hi, passedPoint_last hi, visitOf_chord, ← hexit]
  have e₁ : L.chord x =
      L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i) ↔
      x = L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)) :=
    ⟨fun e => by simpa [L.chord_chord] using congrArg L.chord e,
      fun e => by rw [e, L.chord_chord]⟩
  have e₂ : L.chord x = L.chord
      (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)) ↔
      x = L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i) :=
    ⟨fun e => by simpa [L.chord_chord] using congrArg L.chord e, fun e => congrArg L.chord e⟩
  simp only [ne_eq, L.chord_chord, e₁, e₂, vertexChord, hxi, decide_true, Bool.true_and,
    cond_false]
  exact Bool.and_comm _ _

include hΓ hr hin hi hv in
/-- The end of the last chord joined to the leg by which the visit leaves. -/
theorem leave_passedVertex (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫ exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) .root ◁
        (capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
            (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
              (passedVertex L b p r i (L.visitLength (L.entryPoint p i) - 1))
              (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab
                (L.visitLength (L.entryPoint p i) - 1))
              (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)).2.2.1 A X) ≫
          (place (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)).2.2.1
            (simpleObj T (lab p))
            [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
              wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
            (gap (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true))).hom) ≫
        leave (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1)
          (wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A)
          (wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (exitGauge lab hΓ hr hin hv .fst ▷ _ ≫
            bundleShuffle B (pointLabel L lab) (exitSheets L b.1 p (dartOf Γ r .fst) i)
              (entrySheets L b.1 p (dartOf Γ r .fst) i) ((legVertex L b p r i).fst)) ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ (exitGauge lab hΓ hr hin hv .snd ▷ _ ≫
            bundleShuffle B (pointLabel L lab) (exitSheets L b.1 p (dartOf Γ r .snd) i)
              (entrySheets L b.1 p (dartOf Γ r .snd) i) ((legVertex L b p r i).snd)) ▷ X)) =
      chordKink B L r (lab p)
          (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)) •
        ((exitGauge lab hΓ hr hin hv .root ▷
              wordBundle T (pointLabel L lab) (entrySheets L b.1 p r i) ≫
            bundleShuffle B (pointLabel L lab) (exitSheets L b.1 p r i)
              (entrySheets L b.1 p r i) ((legVertex L b p r i).root)) ▷ (A ⊗ X) ≫
          (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
            (legVertex L b p r i)).app A X) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hx := L.entryPoint_side p i
  have hn : L.visitLength (L.entryPoint p i) - 1 < L.visitLength (L.entryPoint p i) :=
    Nat.sub_lt (L.visitLength_spec hx).1 Nat.one_pos
  rw [← kink_eq_chordKink hr hin hi B hn hv (lab p)]
  have hz := (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab
    (L.visitLength (L.entryPoint p i) - 1))
  have hexit : L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)) =
      L.exitPoint (L.entryPoint p i) := rfl
  have hzv : Γ.vert (L.exitPoint (L.entryPoint p i)).1 = Γ.vert r := (L.vert_exitPoint hx).trans hv
  -- the end and the point before it
  have hy₀ : L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i) ∈
      (legVertex L b p r i).word joinPoint
        (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)).2.2.1 :=
    (mem_legVertex_word hr hin hi).2 ⟨(L.vert_iterate_of_lt hn).trans hv, rfl,
      (visitOf_eq_iff hi).2 (Or.inl (List.mem_iterate.2 ⟨_, hn, rfl⟩))⟩
  have hy : vertexChord L false
      (L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i))) ∈
      (passedVertex L b p r i (L.visitLength (L.entryPoint p i) - 1)).word joinPoint
        (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)).2.2.1 := by
    rw [show vertexChord L false
      (L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i))) = _ from
        L.chord_chord _, passedVertex_word hr hin hi hn]
    exact List.mem_filter.2 ⟨hy₀, (passedPoint_iterate hi hn hn).trans (decide_eq_true le_rfl)⟩
  have hf := exists_isCups_passedVertex_last (T := T) hr hin hi lab B
  have hW := hasCups_legVertex (L := L) (T := T) (i := i) (p := p) hr hin lab B
  have hs := fun d => fun top => splits_endSheets (L := L) (p := p) (d := d) b.2 hi top
  -- the bundles of the exit
  have hne := fun l (h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 ≠ l) =>
    exitGauge_of_ne (T := T) lab hΓ hr hin hv h
  have hsingle := fun l (h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l)
      (w : Γ.SidePoint L.mid L.corner) (hw : edgePoint L b.1 (L.exitPoint (L.entryPoint p i)) = w)
      (q : M × Bool) (hq : pointLabel L lab w = q) (t : Bool) (ht : w.2.2.1 = t)
      (hY : pointObj T q = exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) l) =>
    exitGauge_eq_singleBundle hΓ hr hin hv lab h hw hq ht hY
  have hself := edgePoint_eq_self (L := L) hΓ hr hin hzv
  have hjoin := edgePoint_eq_join (L := L) hΓ hr hin hzv
  have hsheet := L.chord_sheet (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i))
  have hc := cupAt_comp_crossing B (pointLabel_vertexChord lab false) (congrArg Prod.fst hz)
    (involutive_vertexChord false _)
    (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)).2.2.1
  revert hy hf
  simp only [passedVertex]
  rw [passedVertex_last_corner hi]
  intro hy hf
  revert hne hsingle hself hjoin
  generalize exitGauge (T := T) lab hΓ hr hin hv = G
  revert G
  generalize legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = o
  intro G hne hsingle hself hjoin
  cases o
  · have hzj : pointLabel L lab (joinPoint (L.exitPoint (L.entryPoint p i))) = (lab p, false) := by
      rw [pointLabel_joinPoint, ← hexit, hz]; rfl
    obtain ⟨er, hxr⟩ := hsingle .root rfl _ (hjoin rfl) _ hzj _
      (((joinPoint_mid (L.exitPoint_side hx)).2.2).trans hsheet) rfl
    obtain ⟨ef, hxf⟩ := hne .fst (by simp)
    obtain ⟨es, hxs⟩ := hne .snd (by simp)
    exact endVertex_leave_root (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab false) B (involutive_vertexChord false) hz _
      (joinPoint_joinPoint _) hzj er ef es (hs r) (hs _) (hs _)
      ((congrArg (· ≫ _) (Category.id_comp _).symm).trans hxr)
      ((Category.id_comp _).symm.trans hxf) ((Category.id_comp _).symm.trans hxs) hc hy hf hW A X
  · obtain ⟨ef, hxf⟩ := hsingle .fst rfl _ (hself (by simp)) _ hz _ hsheet rfl
    obtain ⟨er, hxr⟩ := hne .root (by simp)
    obtain ⟨es, hxs⟩ := hne .snd (by simp)
    exact endVertex_leave_fst (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab false) B (involutive_vertexChord false) hz _ er ef es (hs r)
      (hs _) (hs _) ((Category.id_comp _).symm.trans hxr)
      ((congrArg (· ≫ _) (Category.id_comp _).symm).trans hxf)
      ((Category.id_comp _).symm.trans hxs) hc hy hf hW A X
  · obtain ⟨es, hxs⟩ := hsingle .snd rfl _ (hself (by simp)) _ hz _ hsheet rfl
    obtain ⟨er, hxr⟩ := hne .root (by simp)
    obtain ⟨ef, hxf⟩ := hne .fst (by simp)
    exact endVertex_leave_snd (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab false) B (involutive_vertexChord false) hz _ er ef es (hs r)
      (hs _) (hs _) ((Category.id_comp _).symm.trans hxr) ((Category.id_comp _).symm.trans hxf)
      ((congrArg (· ≫ _) (Category.id_comp _).symm).trans hxs) hc hy hf hW A X

end LatticeConjectures.Modular
