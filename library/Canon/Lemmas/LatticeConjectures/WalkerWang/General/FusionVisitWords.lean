/-
The words of a visit at a fusion vertex as its end runs through it.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitEnds
import Canon.Lemmas.LatticeConjectures.Modular.HexagonGaps
import Canon.Lemmas.LatticeConjectures.Modular.VisitRun
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitChords

/-!
# The words of a visit at a fusion vertex

At a fusion vertex the word round the vertex is seen from across the sides: a point stands for
the point across from it. The end of a visit is then the other side of the end of a chord, with
the string running against it, and the point across a corner from it is the end of the chord
itself.

## Main definitions

* `LatticeConjectures.Modular.fusionWords`: the words of a visit at a fusion vertex, by its legs.
* `LatticeConjectures.Modular.passedCorners`: what the end has passed on the corners.

## Main results

* `LatticeConjectures.Modular.visitVertex_eq_fusionWords`.
* `LatticeConjectures.Modular.fusionWords_word`, `LatticeConjectures.Modular.hasCups_fusionWords`.
* `LatticeConjectures.Modular.exists_turnPoint`: the corner at which the end turns.
* `LatticeConjectures.Modular.passedCorners_last`: at the end all corners are passed.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

open Classical in
/-- The words of the visit number `i` round a fusion vertex, the legs as those of the mirror. -/
noncomputable def fusionWords (p : P) (dir : E → D) (r : D) (i : ℕ) :
    VertexWords (Γ.SidePoint L.mid L.corner) where
  root := visitWords L p dir (FusionVertex.dart Γ r .root) i
  fst := visitWords L p dir (FusionVertex.dart Γ r .fst) i
  snd := visitWords L p dir (FusionVertex.dart Γ r .snd) i
  corner j := (cornerWord L (fun q => decide (q = p)) r true j).filter fun x =>
    decide (visitOf L p x = i)

open Classical in
/-- Whether a point of the word round a fusion vertex is passed when the end of the visit stands
at the other end of its chord number `k`. -/
noncomputable def fusionPassed (p : P) (i k : ℕ) (v : Γ.SidePoint L.mid L.corner) : Bool :=
  passedPoint L (L.entryPoint p i) k (joinPoint v)

open Classical in
/-- The points on the corners of a fusion vertex that the end has passed after `k` chords. -/
noncomputable def passedCorners (p : P) (dir : E → D) (r : D) (i k : ℕ) (j : Fin 3) :
    List (Γ.SidePoint L.mid L.corner) :=
  ((fusionWords L p dir r i).corner j).filter (fusionPassed L p i k)

variable {L} {p : P} {dir : E → D} {r : D} {i : ℕ}

/-- The words of a visit at a fusion vertex are those of its layer. -/
theorem visitVertex_eq_fusionWords (ho : dir (Γ.edge r) = r) :
    visitVertex L p dir r true i = fusionWords L p dir r i := by
  simp [visitVertex, fusionWords, CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg,
    FusionVertex.dart, ho]

/-- The end of a visit at a fusion vertex runs against the string. -/
theorem pointLabel_fusionEnd {S : Type*} (σ : P → S) (k : ℕ) :
    pointLabel L σ (joinPoint (L.chord (L.next^[k] (L.entryPoint p i)))) = (σ p, false) := by
  simp [pointLabel_joinPoint, pointLabel_chord, pointLabel_iterate_next]

/-- Across from an entered point is the other end of its chord. -/
theorem vertexChord_joinPoint (y : Γ.SidePoint L.mid L.corner) :
    vertexChord L true (joinPoint y) = joinPoint (L.chord y) := by
  simp [vertexChord, joinPoint_joinPoint]

section Word

variable (hdir : Γ.IsBranching dir) (hr : Γ.IsRoot dir r) (ho : dir (Γ.edge r) = r)
  (hi : i < L.visitCount p)
include hdir hr ho hi

/-- **The word of a visit round a fusion vertex** is the part of the word of the hexagon, seen
from across the sides. -/
theorem fusionWords_word (top : Bool) :
    (fusionWords L p dir r i).word joinPoint top =
      ((hexagonWord L r true top).filter fun w => decide (visitOf L p w = i)).map joinPoint := by
  classical
  have hout : dir (Γ.edge r) = r ↔ true = true := iff_of_true ho rfl
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr hout x
  have h := vertexWord_eq (L := L) (act := fun q => decide (q = p)) hdir hr hout top
  have hsel := (VertexWords.mk (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)))
      (cornerWord L (fun q => decide (q = p)) r true)).word_select joinPoint
    (q := fun w => decide (visitOf L p (joinPoint w) = i))
    (qr := fun x => decide (visitOf L p (dartPoint L dir r x) = i))
    (q₁ := fun x => decide (visitOf L p (dartPoint L dir (Γ.firstLeg dir r) x) = i))
    (q₂ := fun x => decide (visitOf L p (dartPoint L dir (Γ.secondLeg dir r) x) = i))
    (qc := fun x => decide (visitOf L p x = i))
    (fun _ x _ => by rw [(hd x).1]; rfl) (fun _ x _ => by rw [(hd x).2.1]; rfl)
    (fun _ x _ => by rw [(hd x).2.2]; rfl)
    (fun j x hx => by
      have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1
      simp [joinPoint_joinPoint, visitOf_joinPoint p hc]) top
  rw [← visitVertex_eq_fusionWords ho]
  refine hsel.trans ((congrArg (List.filter _) h).trans ?_)
  rw [cond_true, List.filter_map, selectPoints, List.filter_filter]
  refine congrArg (List.map joinPoint) (List.filter_congr fun w _ => ?_)
  simp only [Function.comp, joinPoint_joinPoint]
  by_cases hv : visitOf L p w = i
  · simp [hv, visitOf_lt_iff.1 (hv.symm ▸ hi)]
  · simp [hv]

omit hi in
/-- The words of a visit at a fusion vertex have cups. -/
theorem hasCups_fusionWords {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    (B : T.Braiding) (lab : P → M) :
    (fusionWords L p dir r i).HasCups T joinPoint
      (pointLabel_vertexChord (L := L) lab true) := by
  classical
  rw [← visitVertex_eq_fusionWords ho]
  have hout : dir (Γ.edge r) = r ↔ true = true := iff_of_true ho rfl
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr hout x
  have hW : (VertexWords.mk (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)))
      (cornerWord L (fun q => decide (q = p)) r true)).HasCups T joinPoint
        (pointLabel_vertexChord lab true) := fun top =>
    have h := isCups_vertexCups (T := T) (lab := lab) (act := fun q => decide (q = p)) hdir hr
      hout top
    ⟨h.1, _, h.2⟩
  refine VertexWords.HasCups.select _ B hW (involutive_vertexChord true)
    (q := fun w => decide (visitOf L p (joinPoint w) = i))
    (qr := fun x => decide (visitOf L p (dartPoint L dir r x) = i))
    (q₁ := fun x => decide (visitOf L p (dartPoint L dir (Γ.firstLeg dir r) x) = i))
    (q₂ := fun x => decide (visitOf L p (dartPoint L dir (Γ.secondLeg dir r) x) = i))
    (qc := fun x => decide (visitOf L p x = i))
    (fun _ x _ => congrArg (fun v => decide (visitOf L p v = i)) (hd x).1)
    (fun _ x _ => congrArg (fun v => decide (visitOf L p v = i)) (hd x).2.1)
    (fun _ x _ => congrArg (fun v => decide (visitOf L p v = i)) (hd x).2.2)
    (fun j x hx => ?_) fun x => decide_eq_decide.2 (by
      rw [show visitOf L p (joinPoint (vertexChord L true x)) = visitOf L p (joinPoint x) from
        visitOf_vertexChord p true x])
  have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1
  simp [joinPoint_joinPoint, visitOf_joinPoint p hc]

/-- A point of the word of a visit round a fusion vertex stands for a point in its sheet. -/
theorem sheet_joinPoint_of_mem_fusionWords {top : Bool} {v : Γ.SidePoint L.mid L.corner}
    (hv : v ∈ (fusionWords L p dir r i).word joinPoint top) :
    (joinPoint v).2.2.1 = top ∧ visitOf L p (joinPoint v) = i := by
  rw [fusionWords_word hdir hr ho hi, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [joinPoint_joinPoint]
  obtain ⟨hw, hi'⟩ := List.mem_filter.1 hw
  exact ⟨(mem_hexagonWord.1 hw).2, of_decide_eq_true hi'⟩

/-- **The order of the two ends of a chord round a fusion vertex** is that of their ranks. -/
theorem idxOf_fusionWords_lt_iff
    {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) (hv : visitOf L p y = i) :
    ((fusionWords L p dir r i).word joinPoint y.2.2.1).idxOf (joinPoint y) <
        ((fusionWords L p dir r i).word joinPoint y.2.2.1).idxOf (joinPoint (L.chord y)) ↔
      wordKey L r true y < wordKey L r true (L.chord y) := by
  have hm : y ∈ hexagonWord L r true y.2.2.1 := mem_hexagonWord.2 ⟨hy, rfl⟩
  have hm' : L.chord y ∈ hexagonWord L r true y.2.2.1 :=
    mem_hexagonWord.2 ⟨(L.chord_vert y).trans hy, L.chord_sheet y⟩
  have hmap : ∀ (l : List (Γ.SidePoint L.mid L.corner)) (a : Γ.SidePoint L.mid L.corner),
      (l.map joinPoint).idxOf (joinPoint a) = l.idxOf a := fun l a => by
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.idxOf_cons, ih,
        beq_eq_decide, L.isCurveFamily.involutive_join.injective.eq_iff]
  rw [fusionWords_word hdir hr ho hi, hmap, hmap,
    idxOf_filter_lt_iff (q := fun w => decide (visitOf L p w = i)) (decide_eq_true hv)
      (decide_eq_true ((visitOf_chord p y).trans hv)) _ hm hm',
    idxOf_hexagonWord_lt_iff hm hm']
  rfl

omit ho hr in
/-- On the middles of the sides only the entry is passed. -/
theorem filter_visitWords_passed {d : D} {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    (top : Bool) :
    ((visitWords L p dir d i top).filter
        fun x => passedPoint L (L.entryPoint p i) k (dartPoint L dir d x)) =
      entrySheets L dir p d i top := by
  classical
  rw [← filter_visitWords_entry hi hdir top]
  refine List.filter_congr fun x hx => ?_
  obtain ⟨hb, hvi⟩ := List.mem_filter.1 hx
  have he := (List.mem_filter.1 hb).1
  obtain ⟨-, hm, -⟩ := mem_sideWord.1 he
  refine passedPoint_of_mid hi hk ?_ (of_decide_eq_true hvi)
  unfold dartPoint
  by_cases h : dir (Γ.edge d) = d
  · rw [if_pos h]; exact hm
  · rw [if_neg h]; exact (joinPoint_side x).trans hm

/-- The entry in the bundles is the passed part of the bundles. -/
theorem entrySheets_eq_filter_fusionPassed {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    (top : Bool) :
    entrySheets L dir p (FusionVertex.dart Γ r .root) i top =
        ((fusionWords L p dir r i).root top).filter (fun x => fusionPassed L p i k (joinPoint x)) ∧
      entrySheets L dir p (FusionVertex.dart Γ r .fst) i top =
        ((fusionWords L p dir r i).fst top).filter (fusionPassed L p i k) ∧
      entrySheets L dir p (FusionVertex.dart Γ r .snd) i top =
        ((fusionWords L p dir r i).snd top).filter (fusionPassed L p i k) := by
  classical
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr (out := true) (iff_of_true ho rfl) x
  have e₁ : Γ.firstLeg dir r = FusionVertex.dart Γ r .fst := if_pos ho
  have e₂ : Γ.secondLeg dir r = FusionVertex.dart Γ r .snd := if_pos ho
  refine ⟨?_, ?_, ?_⟩ <;>
    refine (filter_visitWords_passed hdir hi hk top).symm.trans
      (List.filter_congr fun x _ => congrArg (passedPoint L (L.entryPoint p i) k) ?_)
  · exact (hd x).1
  · rw [← e₁]
    exact (hd x).2.1
  · rw [← e₂]
    exact (hd x).2.2

omit hdir hr ho in
/-- Both sides of a corner of the visit are passed together, seen at a fusion vertex. -/
theorem fusionPassed_joinPoint {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i)) {j : Fin 3}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ (fusionWords L p dir r i).corner j) :
    fusionPassed L p i k (joinPoint x) = fusionPassed L p i k x := by
  classical
  obtain ⟨hx, hv⟩ := List.mem_filter.1 hx
  have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1
  simp only [fusionPassed, joinPoint_joinPoint]
  exact (passedPoint_joinPoint hi hk hc (of_decide_eq_true hv)).symm

omit hdir hr ho in
/-- **At the end of a visit all points on corners are passed.** -/
theorem passedCorners_last (j : Fin 3) :
    passedCorners L p dir r i (L.visitLength (L.entryPoint p i) - 1) j =
      (fusionWords L p dir r i).corner j := by
  classical
  refine List.filter_eq_self.2 fun x hx => ?_
  obtain ⟨hx, hv⟩ := List.mem_filter.1 hx
  have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1
  rw [fusionPassed, passedPoint_last hi, visitOf_joinPoint p hc,
    decide_eq_true (of_decide_eq_true hv), Bool.true_and, decide_eq_true_eq]
  intro e
  have := L.exitPoint_side (L.entryPoint_side p i)
  rw [← e, joinPoint_side, hc] at this
  exact Bool.noConfusion this

omit hdir hr ho hi in
/-- At the start no point on a corner is passed. -/
theorem passedCorners_zero (j : Fin 3) : passedCorners L p dir r i 0 j = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 (List.mem_filter.1 hx).1).1).2.1
  rw [fusionPassed, passedPoint_zero]
  simp only [decide_eq_true_eq]
  intro e
  have := L.entryPoint_side p i
  rw [← e, joinPoint_side, hc] at this
  exact Bool.noConfusion this

omit hdir hr ho in
/-- **The corner at which the end turns.** The end of a chord that ends on a corner is, seen from
across, on that corner of the vertex; the gap of its mirror is the number of the corner. -/
theorem exists_turnPoint {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hv : visitOf L p y = i) (hc : (L.chord y).2.1 = true) :
    ∃ g : Fin 3, (g : ℕ) = gap (FusionVertex.leg Γ r (L.chord y).1,
        !((L.chord y).2.1 && decide ((L.chord y).1 ≠ r))) ∧
      (bif y.2.2.1 then L.chord y else joinPoint (L.chord y)) ∈
        (fusionWords L p dir r i).corner g := by
  classical
  have hz : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hy
  have hvz : visitOf L p (L.chord y) = i := (visitOf_chord p y).trans hv
  have hp : pointCurve L (L.chord y) = p := visitOf_lt_iff.1 (hvz.symm ▸ hi)
  have ht := L.chord_sheet y
  obtain ⟨h1, h2, h3⟩ := joinPoint_corner hc
  have n1 := L.trivalent.rot_ne r
  have n2 := L.trivalent.rot_rot_ne r
  have n3 := L.trivalent.rot_rot_ne_rot r
  obtain ⟨g, hg, hgd⟩ : ∃ g : Fin 3, (g : ℕ) = gap (FusionVertex.leg Γ r (L.chord y).1,
      !((L.chord y).2.1 && decide ((L.chord y).1 ≠ r))) ∧
        wordCorner Γ r true g = (L.chord y).1 := by
    rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hz with h | h | h
    · exact ⟨0, by simp [h, FusionVertex.leg, gap], h.symm⟩
    · exact ⟨1, by simp [h, hc, FusionVertex.leg, gap, n1], h.symm⟩
    · exact ⟨2, by simp [h, hc, FusionVertex.leg, gap, n2, n3], h.symm⟩
  refine ⟨g, hg, List.mem_filter.2 ⟨List.mem_filter.2 ⟨mem_sideWord.2 ?_, ?_⟩, ?_⟩⟩
  · cases hty : y.2.2.1 <;> rw [hty] at ht <;> simp_all
  · cases y.2.2.1 <;> simp [pointCurve_joinPoint, hp]
  · cases y.2.2.1 <;> simp [visitOf_joinPoint p hc, hvz]

end Word

end LatticeConjectures.Modular
