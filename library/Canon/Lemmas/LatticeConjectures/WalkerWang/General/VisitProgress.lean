/-
The end of a visit from corner to corner.
-/
import Canon.Lemmas.LatticeConjectures.Modular.ChordScalar
import Canon.Lemmas.LatticeConjectures.Modular.ChordWalk
import Canon.Lemmas.LatticeConjectures.Modular.VisitExit
import Canon.Lemmas.LatticeConjectures.Modular.VisitRun
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitChords

/-!
# The end of a visit from corner to corner

At a splitting vertex the end of a visit, read in front of the points that it has passed, goes
along the chords and turns at the corners.  The moves along the first chords are those of a walk,
and the scalar of that walk is inverse to the scalars of the turns.

## Main definitions

* `LatticeConjectures.Modular.legVertex`: the words of a visit, written at the darts of the legs.
* `LatticeConjectures.Modular.passedVertex`: the words of the points passed after some chords.

## Main results

* `LatticeConjectures.Modular.passedVertex_turn`: the turn after one more chord.
* `LatticeConjectures.Modular.exists_passedWalk`: the walk of the first chords.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  BraidSlide

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (p : P) (r : D)
  (i : ℕ)

open Classical in
/-- The words of a visit at a splitting root, written at the darts of the legs. -/
noncomputable def legVertex : VertexWords (Γ.SidePoint L.mid L.corner) where
  root := visitWords L p b.1 r i
  fst := visitWords L p b.1 (dartOf Γ r .fst) i
  snd := visitWords L p b.1 (dartOf Γ r .snd) i
  corner j := (cornerWord L (fun q => decide (q = p)) r false j).filter fun x =>
    decide (visitOf L p x = i)

/-- The words of the points of a visit that are passed after `k` chords. -/
noncomputable def passedVertex (k : ℕ) : VertexWords (Γ.SidePoint L.mid L.corner) where
  root := entrySheets L b.1 p r i
  fst := entrySheets L b.1 p (dartOf Γ r .fst) i
  snd := entrySheets L b.1 p (dartOf Γ r .snd) i
  corner j := ((legVertex L b p r i).corner j).filter (passedPoint L (L.entryPoint p i) k)

variable {L b p r i}

/-- The stop across a corner is the stop. -/
theorem stopOf_joinPoint : ∀ {y : Γ.SidePoint L.mid L.corner}, y.2.1 = true →
    stopOf Γ r (joinPoint y) = stopOf Γ r y
  | ⟨_, false, _, _⟩, h => by simp at h
  | ⟨_, true, _, _⟩, _ => rfl

omit [DecidableEq D] in
/-- The gap of a corner of a splitting vertex is its number in the word round the vertex. -/
theorem exists_corner_gap (l : Leg) (n : ℕ) :
    ∃ g : Fin 3, (g : ℕ) = gap (Stop.pos ⟨l, true, n⟩) ∧
      wordCorner Γ r false g = dartOf Γ r l := by
  cases l
  exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩]

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  (hi : i < L.visitCount p)

include hin in
/-- The words of a visit at the darts of the legs are its words. -/
theorem visitVertex_eq_legVertex : visitVertex L p b.1 r false i = legVertex L b p r i := by
  simp only [visitVertex, legVertex, CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg,
    if_neg hin, dartOf]

include hr hin hi in
/-- The word of a visit round the vertex is part of the word of the hexagon. -/
theorem legVertex_word (top : Bool) :
    (legVertex L b p r i).word joinPoint top =
      (hexagonWord L r false top).filter fun w => decide (visitOf L p w = i) := by
  rw [← visitVertex_eq_legVertex hin]
  exact visitVertex_word b.2 hr hin hi top

include hr hin hi in
/-- The points of the word of a visit are those of the visit at the vertex in the sheet. -/
theorem mem_legVertex_word {top : Bool} {w : Γ.SidePoint L.mid L.corner} :
    w ∈ (legVertex L b p r i).word joinPoint top ↔
      Γ.vert w.1 = Γ.vert r ∧ w.2.2.1 = top ∧ visitOf L p w = i := by
  rw [legVertex_word hr hin hi, List.mem_filter, mem_hexagonWord, decide_eq_true_eq, and_assoc]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (lab : P → M)
  (B : T.Braiding)

include hr hin B in
/-- The word of a visit round its vertex has cups. -/
theorem hasCups_legVertex :
    (legVertex L b p r i).HasCups T joinPoint (pointLabel_vertexChord lab false) := by
  classical
  have hout : b.1 (Γ.edge r) = r ↔ false = true := ⟨fun h => absurd h hin, fun h => nomatch h⟩
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr hout x
  have hfull : (VertexWords.mk (bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge r))
      (bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge (Γ.firstLeg b.1 r)))
      (bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge (Γ.secondLeg b.1 r)))
      (cornerWord L (fun q => decide (q = p)) r false)).HasCups T joinPoint
        (pointLabel_vertexChord lab false) := fun top =>
    have h := isCups_vertexCups (T := T) (lab := lab) (act := fun q => decide (q = p)) b.2 hr hout
      top
    ⟨h.1, _, h.2⟩
  rw [← visitVertex_eq_legVertex hin]
  exact hfull.select _ B (involutive_vertexChord false)
    (q := fun w => decide (visitOf L p w = i))
    (qr := fun x => decide (visitOf L p (dartPoint L b.1 r x) = i))
    (q₁ := fun x => decide (visitOf L p (dartPoint L b.1 (Γ.firstLeg b.1 r) x) = i))
    (q₂ := fun x => decide (visitOf L p (dartPoint L b.1 (Γ.secondLeg b.1 r) x) = i))
    (qc := fun x => decide (visitOf L p x = i))
    (fun _ x _ => by rw [(hd x).1]; rfl) (fun _ x _ => by rw [(hd x).2.1]; rfl)
    (fun _ x _ => by rw [(hd x).2.2]; rfl)
    (fun j x hx => ⟨rfl, decide_eq_decide.2 (by
      rw [visitOf_joinPoint p (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1])⟩)
    fun x => by simp [vertexChord, visitOf_chord]

include hi in
/-- The corners of a visit are passed on both sides together. -/
theorem passedPoint_corner {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i)) {j : Fin 3}
    {w : Γ.SidePoint L.mid L.corner} (hw : w ∈ (legVertex L b p r i).corner j) :
    passedPoint L (L.entryPoint p i) k (joinPoint w) = passedPoint L (L.entryPoint p i) k w := by
  classical
  obtain ⟨hw, hv⟩ := List.mem_filter.1 hw
  exact passedPoint_joinPoint hi hk (mem_sideWord.1 (List.mem_filter.1 hw).1).2.1
    (of_decide_eq_true hv)

include hr hin hi in
/-- Of the bundles of a visit only the entry is passed before the exit. -/
theorem passedVertex_sides {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i)) (top : Bool) :
    (passedVertex L b p r i k).root top = ((legVertex L b p r i).root top).filter
        (fun w => passedPoint L (L.entryPoint p i) k (joinPoint w)) ∧
      (passedVertex L b p r i k).fst top =
        ((legVertex L b p r i).fst top).filter (passedPoint L (L.entryPoint p i) k) ∧
      (passedVertex L b p r i k).snd top =
        ((legVertex L b p r i).snd top).filter (passedPoint L (L.entryPoint p i) k) := by
  classical
  have hout : b.1 (Γ.edge r) = r ↔ false = true := ⟨fun h => absurd h hin, fun h => nomatch h⟩
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr hout x
  have h1 : dartOf Γ r .fst = Γ.firstLeg b.1 r := by
    simp [CombinatorialMapB.firstLeg, if_neg hin, dartOf]
  have h2 : dartOf Γ r .snd = Γ.secondLeg b.1 r := by
    simp [CombinatorialMapB.secondLeg, if_neg hin, dartOf]
  have key : ∀ d, ∀ w ∈ visitWords L p b.1 d i top,
      passedPoint L (L.entryPoint p i) k (dartPoint L b.1 d w) =
        decide (dartPoint L b.1 d w = L.entryPoint p i) := fun d w hw => by
    obtain ⟨hw, hv⟩ := List.mem_filter.1 hw
    refine passedPoint_of_mid hi hk ?_ (of_decide_eq_true hv)
    have hm := (mem_sideWord.1 (List.mem_filter.1 hw).1).2.1
    unfold dartPoint
    by_cases h : b.1 (Γ.edge d) = d
    · rw [if_pos h]
      exact hm
    · rw [if_neg h]
      exact (joinPoint_side w).trans hm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [passedVertex, legVertex]
  · rw [← filter_visitWords_entry hi b.2]
    refine List.filter_congr fun w hw => ?_
    rw [← key r w hw, (hd w).1]
    rfl
  · rw [← filter_visitWords_entry hi b.2]
    refine List.filter_congr fun w hw => ?_
    rw [← key _ w hw, h1, (hd w).2.1]
    rfl
  · rw [← filter_visitWords_entry hi b.2]
    refine List.filter_congr fun w hw => ?_
    rw [← key _ w hw, h2, (hd w).2.2]
    rfl

include hr hin hi in
/-- The word of the passed points is part of the word of the visit. -/
theorem passedVertex_word {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i)) (top : Bool) :
    (passedVertex L b p r i k).word joinPoint top =
      ((legVertex L b p r i).word joinPoint top).filter
        (passedPoint L (L.entryPoint p i) k) := by
  rw [← (legVertex L b p r i).word_select joinPoint
    (qr := fun w => passedPoint L (L.entryPoint p i) k (joinPoint w))
    (q₁ := passedPoint L (L.entryPoint p i) k) (q₂ := passedPoint L (L.entryPoint p i) k)
    (qc := passedPoint L (L.entryPoint p i) k)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun j x hx => ⟨rfl, (passedPoint_corner hi hk hx).symm⟩) top]
  refine congrArg (fun W => VertexWords.word W joinPoint top) ?_
  simp only [VertexWords.select, ← funext fun t => (passedVertex_sides hr hin hi hk t).1,
    ← funext fun t => (passedVertex_sides hr hin hi hk t).2.1,
    ← funext fun t => (passedVertex_sides hr hin hi hk t).2.2]
  rfl

/-- The twist of a chord of a visit whose other end comes later in the word of the hexagon. -/
noncomputable def chordKink (L : PlaquetteCurves Γ P) (r : D) (s : M)
    (y : Γ.SidePoint L.mid L.corner) : ℂ :=
  if wordKey L r false (L.chord y) < wordKey L r false y then turnPhase B (!y.2.2.1) s else 1

include hr hin hi in
/-- The scalar of a chord in the word of the visit is its twist. -/
theorem kink_eq_chordKink {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r) (s : M) :
    (if ((legVertex L b p r i).word joinPoint (L.next^[k] (L.entryPoint p i)).2.2.1).idxOf
          (L.chord (L.chord (L.next^[k] (L.entryPoint p i)))) <
        ((legVertex L b p r i).word joinPoint (L.next^[k] (L.entryPoint p i)).2.2.1).idxOf
          (L.chord (L.next^[k] (L.entryPoint p i))) then
        turnPhase B (!(L.next^[k] (L.entryPoint p i)).2.2.1) s else 1) =
      chordKink B L r s (L.next^[k] (L.entryPoint p i)) := by
  rw [L.chord_chord, chordKink, legVertex_word hr hin hi]
  have hy : Γ.vert (L.next^[k] (L.entryPoint p i)).1 = Γ.vert r :=
    (L.vert_iterate_of_lt hk).trans hv
  have hm : L.next^[k] (L.entryPoint p i) ∈ L.visitPoints (L.entryPoint p i) :=
    List.mem_iterate.2 ⟨k, hk, rfl⟩
  refine if_congr (idxOf_filter_hexagonWord_lt ?_ ?_) rfl rfl <;>
    refine List.mem_filter.2 ⟨mem_hexagonWord.2 ⟨?_, ?_⟩, decide_eq_true ((visitOf_eq_iff hi).2 ?_)⟩
  · exact hy
  · rfl
  · exact Or.inl hm
  · exact (L.chord_vert _).trans hy
  · exact L.chord_sheet _
  · exact Or.inr (by rw [L.chord_chord]; exact hm)

variable (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ hr hin hi hv

/-- **One more turn.** The end at the other end of the chord `k` turns at its corner to the
point `k + 1`. -/
theorem passedVertex_turn {k : ℕ} (hk : k + 1 < L.visitLength (L.entryPoint p i)) (A X : T.Obj) :
    letI := B.braidedCategory
    capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
          (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
            (passedVertex L b p r i k) (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab k)
            (L.next^[k] (L.entryPoint p i)).2.2.1 A X) ≫
        ((place (L.next^[k] (L.entryPoint p i)).2.2.1 (simpleObj T (lab p))
              [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
              (gap (stopOf Γ r (L.chord (L.next^[k] (L.entryPoint p i)))).pos)).hom ≫
          (place (L.next^[k + 1] (L.entryPoint p i)).2.2.1 (simpleObj T (lab p))
              [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
              (gap (stopOf Γ r (L.chord (L.next^[k] (L.entryPoint p i)))).pos)).inv) =
      chordKink B L r (lab p) (L.next^[k] (L.entryPoint p i)) •
        capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
          (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
            (passedVertex L b p r i (k + 1))
            (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab (k + 1))
            (L.next^[k + 1] (L.entryPoint p i)).2.2.1 A X) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hk' : k < L.visitLength (L.entryPoint p i) := by omega
  have hside : (L.chord (L.next^[k] (L.entryPoint p i))).2.1 = true := by
    rw [← joinPoint_side]
    have h := L.side_iterate_of_lt k.succ_pos hk
    rwa [Function.iterate_succ_apply'] at h
  have hnext : L.next^[k + 1] (L.entryPoint p i) =
      joinPoint (L.chord (L.next^[k] (L.entryPoint p i))) := Function.iterate_succ_apply' _ _ _
  have hkink := kink_eq_chordKink hr hin hi B hk' hv (lab p)
  have hzv : Γ.vert (L.chord (L.next^[k] (L.entryPoint p i))).1 = Γ.vert r :=
    (L.chord_vert _).trans ((L.vert_iterate_of_lt hk').trans hv)
  have hzvis : visitOf L p (L.chord (L.next^[k] (L.entryPoint p i))) = i :=
    (visitOf_eq_iff hi).2 (Or.inr (by rw [L.chord_chord]; exact List.mem_iterate.2 ⟨k, hk', rfl⟩))
  have ht : (L.next^[k + 1] (L.entryPoint p i)).2.2.1 = !(L.next^[k] (L.entryPoint p i)).2.2.1 := by
    rw [hnext, (joinPoint_corner hside).2.2, L.chord_sheet]
  have hsheet := L.chord_sheet (L.next^[k] (L.entryPoint p i))
  obtain ⟨g, hg, hgd⟩ := exists_corner_gap (Γ := Γ) (r := r)
    (legOf Γ r (L.chord (L.next^[k] (L.entryPoint p i))).1)
    (L.chord (L.next^[k] (L.entryPoint p i))).2.2.2
  rw [dartOf_legOf hΓ hzv] at hgd
  have hgap : gap (stopOf Γ r (L.chord (L.next^[k] (L.entryPoint p i)))).pos = (g : ℕ) := by
    rw [hg]
    simp only [stopOf, hside]
  have hag : (bif (L.next^[k] (L.entryPoint p i)).2.2.1
      then joinPoint (L.chord (L.next^[k] (L.entryPoint p i)))
      else L.chord (L.next^[k] (L.entryPoint p i))) ∈ (legVertex L b p r i).corner g := by
    have hcurve : pointCurve L (L.chord (L.next^[k] (L.entryPoint p i))) = p :=
      visitOf_lt_iff.1 (hzvis.symm ▸ hi)
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨mem_sideWord.2 ?_, ?_⟩, ?_⟩ <;>
      cases htk : (L.next^[k] (L.entryPoint p i)).2.2.1
    · exact ⟨hgd.symm, hside, hsheet.trans htk⟩
    · exact ⟨(joinPoint_dart_of_corner hside).trans hgd.symm, (joinPoint_side _).trans hside,
        by rw [cond_true, (joinPoint_corner hside).2.2, hsheet, htk]; rfl⟩
    · simpa using hcurve
    · simpa [pointCurve_joinPoint] using hcurve
    · simpa using hzvis
    · simpa [visitOf_joinPoint p hside] using hzvis
  have haz : (bif (L.next^[k] (L.entryPoint p i)).2.2.1 then
      joinPoint (bif (L.next^[k] (L.entryPoint p i)).2.2.1
        then joinPoint (L.chord (L.next^[k] (L.entryPoint p i)))
        else L.chord (L.next^[k] (L.entryPoint p i)))
      else (bif (L.next^[k] (L.entryPoint p i)).2.2.1
        then joinPoint (L.chord (L.next^[k] (L.entryPoint p i)))
        else L.chord (L.next^[k] (L.entryPoint p i)))) =
      L.chord (L.next^[k] (L.entryPoint p i)) := by
    cases (L.next^[k] (L.entryPoint p i)).2.2.1
    · rfl
    · exact joinPoint_joinPoint _
  have hzp := (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab (k + 1))
  have step := endVertex_select_turn (T := T) (pointLabel_joinPoint (L := L) lab)
    (pointLabel_vertexChord lab false) B L.isCurveFamily.involutive_join
    (involutive_vertexChord false) (hasCups_legVertex hr hin lab B)
    (over := fun w => w.2.2.1) (fun top w hw => ((mem_legVertex_word hr hin hi).1 hw).2.1)
    hag haz (z' := L.chord (L.next^[k + 1] (L.entryPoint p i)))
    ((L.chord_chord _).trans hnext)
    (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab k) hzp
    (q := passedPoint L (L.entryPoint p i) k)
    (q' := passedPoint L (L.entryPoint p i) (k + 1))
    ((passedPoint_chord_iterate hi hk' hk').trans (by simp))
    ((congrArg _ (L.chord_chord _)).trans ((passedPoint_iterate hi hk' hk').trans (by simp)))
    (fun w h₁ h₂ => passedPoint_chord h₁
      (fun e => h₂ (e.trans (L.chord_chord _).symm)))
    (fun j w hw => passedPoint_corner hi hk' hw)
    (fun w => passedPoint_succ _ w k)
    (R := (passedVertex L b p r i k).root) (F := (passedVertex L b p r i k).fst)
    (S := (passedVertex L b p r i k).snd)
    (fun top => (passedVertex_sides hr hin hi hk' top).1)
    (fun top => (passedVertex_sides hr hin hi hk' top).2.1)
    (fun top => (passedVertex_sides hr hin hi hk' top).2.2) A X
  simp only [cond_true, one_mul] at step
  rw [← hkink, hgap]
  refine (capRoot_comp _ _ _ _ _).trans ?_
  clear hkink
  revert ht
  generalize (L.next^[k + 1] (L.entryPoint p i)).2.2.1 = t'
  intro ht
  subst ht
  refine (congrArg (capRoot _ B (entrySheets L b.1 p r i)) step).trans ?_
  exact capRoot_smul _ B _ _ _

/-- The twist of a start on the middle of the root. -/
noncomputable def startKink (s : M) : ℂ :=
  if (L.entryPoint p i).1 = r then turnPhase B (L.entryPoint p i).2.2.1 s else 1

/-- **The walk of the first chords** carries the end from the entry to the other end of the
chord `k`; its scalar and those of the start and the turns cancel. -/
theorem exists_passedWalk : ∀ k, k < L.visitLength (L.entryPoint p i) →
    ∃ (w : Walk (stopOf Γ r (L.entryPoint p i)).pos
        (stopOf Γ r (L.chord (L.next^[k] (L.entryPoint p i)))).pos) (κ : ℂ),
      w.steps.map (localOf Γ r) = ((List.iterate L.next (L.entryPoint p i) (k + 1)).flatMap
        fun y => L.chordSteps b y (L.chord y)).filterMap Sum.getLeft? ∧
      turnFactor B (lab p) ((List.iterate L.next (L.entryPoint p i) (k + 1)).flatMap
          fun y => L.chordSteps b y (L.chord y)) * w.phase B (lab p) *
        startKink (L := L) (r := r) (p := p) (i := i) B (lab p) * κ *
          chordKink B L r (lab p) (L.next^[k] (L.entryPoint p i)) = 1 ∧
      ∀ A X : T.Obj, letI := B.braidedCategory
        capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
            (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
              (passedVertex L b p r i 0) (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0)
              (L.entryPoint p i).2.2.1 A X) ≫
          (place (L.entryPoint p i).2.2.1 (simpleObj T (lab p))
              [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
              (gap (stopOf Γ r (L.entryPoint p i)).pos)).hom ≫
          (walkHom B (simpleObj T (lab p))
            (wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A)
            (wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X) w).hom =
        κ • (capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
              (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
                (passedVertex L b p r i k)
                (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab k)
                (L.next^[k] (L.entryPoint p i)).2.2.1 A X) ≫
            (place (L.next^[k] (L.entryPoint p i)).2.2.1 (simpleObj T (lab p))
              [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
              (gap (stopOf Γ r (L.chord (L.next^[k] (L.entryPoint p i)))).pos)).hom) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨w, hw, hm⟩ := exists_chordWalk hΓ hr hin B hv
    refine ⟨w, 1, by simpa using hw, ?_, fun A X => ?_⟩
    · have hx := L.entryPoint_side p i
      have h := turnFactor_mul_phase B hΓ hr hin (lab p) (L := L) hv
        ((L.chord_vert _).trans hv) (L.chord_sheet _) (L.chord_ne _) w hw
      simp only [hx, and_true] at h
      change _ * chordKink B L r (lab p) (L.entryPoint p i) = 1 at h
      simp only [startKink, Function.iterate_zero, id_eq, List.iterate,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, mul_one]
      split_ifs at h ⊢ <;> linear_combination h
    · refine (congrArg (fun g => _ ≫ _ ≫ g) (hm _ _ _)).trans ?_
      refine (congrArg (fun g => _ ≫ g) (Iso.hom_inv_id_assoc _ _)).trans ?_
      exact (one_smul ℂ _).symm
  | succ k ih =>
    intro hk
    obtain ⟨w, κ, hw, hs, hm⟩ := ih (Nat.lt_of_succ_lt hk)
    have hy : Γ.vert (L.next^[k + 1] (L.entryPoint p i)).1 = Γ.vert r :=
      (L.vert_iterate_of_lt hk).trans hv
    have hside := L.side_iterate_of_lt k.succ_pos hk
    have hstop : stopOf Γ r (L.next^[k + 1] (L.entryPoint p i)) =
        stopOf Γ r (L.chord (L.next^[k] (L.entryPoint p i))) := by
      rw [Function.iterate_succ_apply'] at hside ⊢
      exact stopOf_joinPoint ((joinPoint_side _).symm.trans hside)
    obtain ⟨wc, hwc, hmc⟩ := exists_chordWalk hΓ hr hin B hy
    have hsc := turnFactor_mul_phase B hΓ hr hin (lab p) (L := L) hy
      ((L.chord_vert _).trans hy) (L.chord_sheet _) (L.chord_ne _) wc hwc
    rw [if_neg (fun h => Bool.noConfusion (hside.symm.trans h.2)), mul_one] at hsc
    change _ * chordKink B L r (lab p) (L.next^[k + 1] (L.entryPoint p i)) = 1 at hsc
    clear hy hside
    have hsteps : (List.iterate L.next (L.entryPoint p i) (k + 1 + 1)).flatMap
          (fun y => L.chordSteps b y (L.chord y)) =
        (List.iterate L.next (L.entryPoint p i) (k + 1)).flatMap
            (fun y => L.chordSteps b y (L.chord y)) ++
          L.chordSteps b (L.next^[k + 1] (L.entryPoint p i))
            (L.chord (L.next^[k + 1] (L.entryPoint p i))) := by
      rw [List.iterate_add L.next (L.entryPoint p i) (k + 1) 1, List.flatMap_append]
      simp
    rw [hsteps]
    revert wc
    rw [hstop]
    intro wc hwc hmc hsc
    refine ⟨w.append wc, κ * chordKink B L r (lab p) (L.next^[k] (L.entryPoint p i)), ?_, ?_,
      fun A X => ?_⟩
    · rw [List.filterMap_append, ← hw, ← hwc, Walk.steps_append, List.map_append]
    · rw [turnFactor_append, Walk.phase_append]
      linear_combination hs + (turnFactor B (lab p) ((List.iterate L.next (L.entryPoint p i)
          (k + 1)).flatMap fun y => L.chordSteps b y (L.chord y)) * w.phase B (lab p) *
        startKink (L := L) (r := r) (p := p) (i := i) B (lab p) * κ *
          chordKink B L r (lab p) (L.next^[k] (L.entryPoint p i))) * hsc
    · have key : ∀ {U U₁ U₂ U₃ U₄ : T.Obj} (f : U ⟶ U₁) (g : U₁ ⟶ U₂) (h : U₂ ⟶ U₃)
          (h' : U₃ ⟶ U₄) (u : U ⟶ U₃), f ≫ g ≫ h = u → f ≫ g ≫ h ≫ h' = u ≫ h' :=
        fun f g h h' u e => by simp [← e]
      have key' : ∀ {U U₁ U₂ U₃ U₄ : T.Obj} (f : U ⟶ U₁) (g : U₁ ⟶ U₂) (h : U₂ ⟶ U₃)
          (h' : U₃ ⟶ U₄) (u : U ⟶ U₃) (c c' : ℂ), f ≫ g ≫ h = c' • u →
          (c • (f ≫ g)) ≫ h ≫ h' = (c * c') • (u ≫ h') := fun f g h h' u c c' e => by
        rw [Linear.smul_comp, Category.assoc, ← Category.assoc g, ← Category.assoc f, e,
          Linear.smul_comp, mul_smul]
      rw [walkHom_append, Iso.trans_hom]
      refine (key _ _ _ _ _ (hm A X)).trans ?_
      refine (congrArg (fun g => _ ≫ g) (hmc _ _ _)).trans ?_
      exact key' _ _ _ _ _ _ _ (passedVertex_turn hΓ hr hin hi lab B hv hk A X)

end LatticeConjectures.Modular
