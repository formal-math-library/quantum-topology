/-
The end of a visit runs through a fusion vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitMoves
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitPoints
import Canon.Lemmas.LatticeConjectures.Modular.VisitExit
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FusionVisitWords

/-!
# The run of an end at a fusion vertex

After some chords of a visit at a fusion vertex the string that undoes its walk is the open
vertex of the points passed so far with the end in front, times the twists of the chords run
through. One chord more is one turn at a corner.

## Main definitions

* `LatticeConjectures.Modular.fusionEntryBundle`: the bundle of the entry in its sheet.
* `LatticeConjectures.Modular.visitState`: the vertex of the passed points with the end.

## Main results

* `LatticeConjectures.Modular.visitState_turn`: one turn.
* `LatticeConjectures.Modular.pointEnter_comp_walkHom_inv`: the vertex after all chords.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex
  CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {p : P} {b : {dir : E → D // Γ.IsBranching dir}}
  {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)
  (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r) {i : ℕ}
  (hi : i < L.visitCount p) (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ hr ho hv

/-- The bundle of the entry at a leg of a fusion vertex as the entry in its sheet. -/
noncomputable def fusionEntryBundle (l : Leg) :
    exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) l ≅
      wordBundle T (pointLabel L lab)
        (entrySheets L b.1 p (FusionVertex.dart Γ r l) i) :=
  fusionEntryIso L T lab hΓ hr ho hv l ≪≫
    sheetIso T (pointLabel L lab) (fun x => x.2.2.1) (length_entryWord_le L _ i)

variable (B : T.Braiding)

/-- The vertex of the points passed after `k` chords, with the end in front. -/
noncomputable def visitState (k : ℕ) (A X : T.Obj) :
    exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) .root ⊗ (A ⊗ X) ⟶
      pointObj T (lab p, false) ⊗
        ((wordBundle T (pointLabel L lab)
          (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A) ⊗
          ((wordBundle T (pointLabel L lab)
            (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X) ⊗ 𝟙_ T.Obj)) :=
  (fusionEntryBundle L T lab hΓ hr ho hv .root).hom ▷ (A ⊗ X) ≫
    capRoot (pointLabel_joinPoint (L := L) lab) B
      (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i)
      (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab true) B
        ⟨entrySheets L b.1 p (FusionVertex.dart Γ r .root) i,
          entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i,
          entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i, passedCorners L p b.1 r i k⟩
        (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab k)
        (L.next^[k] (L.entryPoint p i)).2.2.1 A X)

include hi in
/-- **One turn.** At the corner after chord `k` the end changes its sheet, with the twist of a
start on a corner and that of a chord whose first point comes first. -/
theorem visitState_turn {k : ℕ} (hk : k + 1 < L.visitLength (L.entryPoint p i)) (A X : T.Obj) :
    letI := B.braidedCategory
    visitState L T lab hΓ hr ho hv B k A X ≫
        (place (L.next^[k] (L.entryPoint p i)).2.2.1 (pointObj T (lab p, false))
            [wordBundle T (pointLabel L lab)
              (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
              wordBundle T (pointLabel L lab)
                (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X]
            (gap (FusionVertex.leg Γ r (L.chord (L.next^[k] (L.entryPoint p i))).1,
              !((L.chord (L.next^[k] (L.entryPoint p i))).2.1 &&
                decide ((L.chord (L.next^[k] (L.entryPoint p i))).1 ≠ r))))).hom ≫
          (place (!(L.next^[k] (L.entryPoint p i)).2.2.1) (pointObj T (lab p, false))
            [wordBundle T (pointLabel L lab)
              (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
              wordBundle T (pointLabel L lab)
                (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X]
            (gap (FusionVertex.leg Γ r (L.chord (L.next^[k] (L.entryPoint p i))).1,
              !((L.chord (L.next^[k] (L.entryPoint p i))).2.1 &&
                decide ((L.chord (L.next^[k] (L.entryPoint p i))).1 ≠ r))))).inv =
      (turnPhase B (!(L.next^[k] (L.entryPoint p i)).2.2.1) (lab p) *
        if wordKey L r true (L.next^[k] (L.entryPoint p i)) <
            wordKey L r true (L.chord (L.next^[k] (L.entryPoint p i)))
          then turnPhase B (!(L.next^[k] (L.entryPoint p i)).2.2.1) (lab p) else 1) •
        visitState L T lab hΓ hr ho hv B (k + 1) A X := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set y := L.next^[k] (L.entryPoint p i) with hy
  obtain ⟨hc, -, -, ht⟩ := next_iterate_corner (x := L.entryPoint p i) (L := L) hk
  rw [← hy] at hc ht
  have hvy : Γ.vert y.1 = Γ.vert r := vert_iterate_eq hv (by omega)
  have hvi : visitOf L p y = i :=
    (visitOf_eq_iff hi).2 (Or.inl (List.mem_iterate.2 ⟨k, by omega, rfl⟩))
  obtain ⟨g, hg, hag⟩ := exists_turnPoint hi hvy hvi hc
  have hnext : L.next^[k + 1] (L.entryPoint p i) = joinPoint (L.chord y) :=
    Function.iterate_succ_apply' L.next k _
  have hbundle := fun (j : ℕ) (hj : j < L.visitLength (L.entryPoint p i)) =>
    fun top => entrySheets_eq_filter_fusionPassed b.2 hr ho hi hj top
  have hkey := endVertex_select_turn (pointLabel_joinPoint (L := L) lab)
    (pointLabel_vertexChord lab true) B L.isCurveFamily.involutive_join
    (involutive_vertexChord true) (hasCups_fusionWords b.2 hr ho B lab)
    (over := fun v => (joinPoint v).2.2.1)
    (fun top v hv' => (sheet_joinPoint_of_mem_fusionWords b.2 hr ho hi hv').1)
    (g := g) (a := bif y.2.2.1 then L.chord y else joinPoint (L.chord y))
    (z := joinPoint (L.chord y))
    (z' := joinPoint (L.chord (L.next^[k + 1] (L.entryPoint p i)))) (t := y.2.2.1) hag
    (by cases y.2.2.1 <;> simp)
    (by rw [vertexChord_joinPoint, L.chord_chord, hnext])
    (pointLabel_fusionEnd lab k) (pointLabel_fusionEnd lab (k + 1))
    (q := fusionPassed L p i k) (q' := fusionPassed L p i (k + 1))
    (by
      rw [fusionPassed, joinPoint_joinPoint, hy, passedPoint_chord_iterate hi (by omega) (by omega)]
      simp)
    (by
      rw [vertexChord_joinPoint, L.chord_chord, fusionPassed, joinPoint_joinPoint, hy,
        passedPoint_iterate hi (by omega) (by omega)]
      simp)
    (fun v h₁ h₂ => by
      simp only [fusionPassed, vertexChord, cond_true, joinPoint_joinPoint]
      refine passedPoint_chord (fun e => h₁ ?_) (fun e => h₂ ?_)
      · rw [← joinPoint_joinPoint v, e]
      · rw [vertexChord_joinPoint, L.chord_chord, ← joinPoint_joinPoint v, e])
    (fun j v hv' => fusionPassed_joinPoint hi (by omega) hv')
    (fun v => by
      have e₁ : joinPoint v = L.chord y ↔ v = joinPoint (L.chord y) :=
        ⟨fun e => by rw [← e, joinPoint_joinPoint], fun e => by rw [e, joinPoint_joinPoint]⟩
      simp only [fusionPassed, passedPoint_succ, ← hy, e₁, joinPoint_joinPoint,
        L.isCurveFamily.involutive_join.injective.eq_iff])
    (R := (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i))
      (F := (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i))
    (S := (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i))
    (fun top => (hbundle k (by omega) top).1) (fun top => (hbundle k (by omega) top).2.1)
    (fun top => (hbundle k (by omega) top).2.2) A X
  rw [← hg]
  rw [vertexChord_joinPoint, L.chord_chord] at hkey
  simp only [cond_false, idxOf_fusionWords_lt_iff b.2 hr ho hi hvy hvi] at hkey
  have e := congrArg ((fusionEntryBundle L T lab hΓ hr ho hv .root).hom ▷ (A ⊗ X) ≫ ·)
    ((congrArg (capRoot (pointLabel_joinPoint (L := L) lab) B
      (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i))
      hkey).trans (capRoot_smul _ B _ _ _))
  simp only [Linear.comp_smul] at e
  rw [visitState, visitState, Category.assoc, capRoot_comp]
  refine e.trans (congrArg (_ • ·) (congrArg (_ ≫ ·) (congrArg (capRoot _ B _) ?_)))
  rw [ht]
  rfl

include hi in
/-- **The end after all chords.** If it starts as the vertex of the entry times a twist, the
string that undoes the moves of the first chords is the vertex of the points passed with the end
in front, times the twists of the chords. -/
theorem pointEnter_comp_walkHom_inv
    (hstart : ∀ A X : T.Obj,
      letI := B.braidedCategory
      pointEnter (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) A X ≫
          insMap (simpleObj T (T.dual (lab p)))
            ((fusionEntryBundle L T lab hΓ hr ho hv .fst).hom ▷ A)
            ((fusionEntryBundle L T lab hΓ hr ho hv .snd).hom ▷ X)
            (gap (FusionVertex.leg Γ r (L.entryPoint p i).1, true)) ≫
          (place (L.entryPoint p i).2.2.1 (simpleObj T (T.dual (lab p)))
            [wordBundle T (pointLabel L lab)
              (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
              wordBundle T (pointLabel L lab)
                (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X]
            (gap (FusionVertex.leg Γ r (L.entryPoint p i).1, true))).inv =
        (if (L.entryPoint p i).1 = r then turnPhase B (L.entryPoint p i).2.2.1 (lab p) else 1) •
          visitState L T lab hΓ hr ho hv B 0 A X) :
    ∀ {k : ℕ}, k < L.visitLength (L.entryPoint p i) →
      ∀ (u : Walk (FusionVertex.leg Γ r (L.chord (L.next^[k] (L.entryPoint p i))).1,
            !((L.chord (L.next^[k] (L.entryPoint p i))).2.1 &&
              decide ((L.chord (L.next^[k] (L.entryPoint p i))).1 ≠ r)))
          (FusionVertex.leg Γ r (L.entryPoint p i).1, true)),
        (u.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
            (((L.visitPoints (L.entryPoint p i)).take (k + 1)).flatMap
              fun y => L.chordSteps b y (L.chord y)).filterMap Sum.getLeft? →
        ∀ A X : T.Obj,
          letI := B.braidedCategory
          pointEnter (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) A X ≫
              insMap (simpleObj T (T.dual (lab p)))
                ((fusionEntryBundle L T lab hΓ hr ho hv .fst).hom ▷ A)
                ((fusionEntryBundle L T lab hΓ hr ho hv .snd).hom ▷ X)
                (gap (FusionVertex.leg Γ r (L.entryPoint p i).1, true)) ≫
              (walkHom B (simpleObj T (T.dual (lab p))) _ _ u).inv ≫
              (place (L.next^[k] (L.entryPoint p i)).2.2.1 (simpleObj T (T.dual (lab p)))
                [wordBundle T (pointLabel L lab)
                  (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
                  wordBundle T (pointLabel L lab)
                    (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X]
                (gap (FusionVertex.leg Γ r (L.chord (L.next^[k] (L.entryPoint p i))).1,
                  !((L.chord (L.next^[k] (L.entryPoint p i))).2.1 &&
                    decide ((L.chord (L.next^[k] (L.entryPoint p i))).1 ≠ r))))).inv =
            ((∏ j ∈ Finset.range k,
              (if (L.next^[j] (L.entryPoint p i)).2.1 = true ∨
                  (L.next^[j] (L.entryPoint p i)).1 = r
                then turnPhase B (L.next^[j] (L.entryPoint p i)).2.2.1 (lab p) else 1) *
              (if wordKey L r true (L.next^[j] (L.entryPoint p i)) <
                  wordKey L r true (L.chord (L.next^[j] (L.entryPoint p i)))
                then turnPhase B (!(L.next^[j] (L.entryPoint p i)).2.2.1) (lab p) else 1)) *
              (if (L.next^[k] (L.entryPoint p i)).2.1 = true ∨
                  (L.next^[k] (L.entryPoint p i)).1 = r
                then turnPhase B (L.next^[k] (L.entryPoint p i)).2.2.1 (lab p) else 1)) •
              visitState L T lab hΓ hr ho hv B k A X := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hx := L.entryPoint_side p i
  intro k
  induction k with
  | zero =>
    intro hk u hu A X
    rw [prefixWalk_inv_zero B hΓ hr ho hx hv hu rfl]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Function.iterate_zero_apply,
      Finset.prod_range_zero, one_mul, hx, Bool.false_eq_true, false_or]
    exact hstart A X
  | succ k ih =>
    intro hk u' hu' A X
    obtain ⟨u, hu⟩ := exists_prefixWalk hΓ hr ho hx hv (b := b) (k := k) (by omega)
    obtain ⟨hc, hs, -, ht⟩ := next_iterate_corner (x := L.entryPoint p i) (L := L) hk
    have h := ih (by omega) u hu A X
    rw [prefixWalk_inv_succ B hΓ hr ho hv hu hk hu']
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Iso.inv_hom_id_assoc (place (L.next^[k] (L.entryPoint p i)).2.2.1
      (simpleObj T (T.dual (lab p))) _ _)
        (place (L.next^[k + 1] (L.entryPoint p i)).2.2.1 _ _ _).inv]
    refine Eq.trans ?_ ((congrArg (· ≫ _) h).trans ((Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg (_ • ·) (visitState_turn L T lab hΓ hr ho hi hv B hk A X)).trans ?_)))
    · simp only [Category.assoc, ht]
      rfl
    · rw [smul_smul, Finset.prod_range_succ, ht, hs, if_pos (Or.inl rfl)]
      congr 1
      ring

end LatticeConjectures.Modular
