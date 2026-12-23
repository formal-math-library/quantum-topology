/-
The words of the rows of the layers at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.MirrorContent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRows
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# The words of the layers at a vertex

The points of the loop of a plaquette in a sheet of a vertex stand below the crossing in the
order of the word of the hexagon with the first leg last. Above the crossing the two sides of a
point of a corner are next to each other, the one of the sheet that is left on the right, and
beside each leg stand its points of the bottom and of the top sheet, on the left seen along its
ribbon when this follows the branching. The rows are read as lists of labels of one type.

## Main definitions

* `LatticeConjectures.Skein.WordLabel`, `LatticeConjectures.Skein.wordIncl`: labels of lanes, and
  the points of the rows among them.
* `LatticeConjectures.Skein.loopWord`: the points of a loop in one sheet of a vertex.
* `LatticeConjectures.Skein.ThickGraph.lowWord`, `LatticeConjectures.Skein.ThickGraph.highWord`:
  the rows below and above the crossing.

## Main results

* `LatticeConjectures.Skein.ThickGraph.pairwise_lowWord`,
  `LatticeConjectures.Skein.ThickGraph.pairwise_highWord`: the lists are in the orders of the
  positions, and `LatticeConjectures.Skein.ThickGraph.mem_lowWord`,
  `LatticeConjectures.Skein.ThickGraph.mem_highWord` say that they hold every point of the rows.
-/

open CombinatorialMapB Set RibbonGraphB CategoryTheory
open LatticeConjectures.Modular (isExit pointCurve pointLabel selectPoints sideWord mem_sideWord
  bundleWord cornerSheet cornerWord opposite)

noncomputable section

namespace LatticeConjectures.Skein

open LabelledLanes

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The labels of the lanes at a vertex: points of the curves, and the two ends of each leg. -/
abbrev WordLabel : Type _ :=
  Γ.SidePoint L.mid L.corner ⊕ D × Bool

variable {L} {p : P} {v : V}

/-- A point of the rows at a vertex as a label. -/
def wordIncl : StackLabel L p v → WordLabel L :=
  Sum.map Subtype.val fun d => (d.1, true)

/-- The points of the rows are told apart by their labels. -/
theorem wordIncl_injective : Function.Injective (wordIncl : StackLabel L p v → WordLabel L) :=
  Function.Injective.sumMap Subtype.val_injective fun _ _ h =>
    Subtype.ext (congrArg Prod.fst h)

/-- The other side of a point and the other end of a leg. -/
def wordPartner : WordLabel L → WordLabel L :=
  Sum.map joinPoint fun d => (d.1, !d.2)

/-- The other end of the chord of a point and the other end of a leg. -/
def wordChord : WordLabel L → WordLabel L :=
  Sum.map L.chord fun d => (d.1, !d.2)

/-- The partners are an involution. -/
theorem involutive_wordPartner : Function.Involutive (wordPartner : WordLabel L → WordLabel L) := by
  rintro (q | d) <;> simp [wordPartner, L.isCurveFamily.involutive_join _]

/-- The layer in the crossing of a label. -/
def wordLevel : WordLabel L → ℝ :=
  Sum.elim (fun q => if q.2.2.1 then 2 else -1) fun _ => 1 / 2

/-- The layer of a point of the rows. -/
theorem wordLevel_wordIncl (i : StackLabel L p v) :
    wordLevel (wordIncl i) = ThickGraph.stackLevel i := by
  rcases i with q | d <;> rfl

section Words

variable (L) [DecidableEq P] (p : P)

/-- The points of a loop on one side of a hexagon, by decreasing number. -/
def loopSide (d : D) (c top : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  selectPoints L (fun q => decide (q = p)) (sideWord L d c top false)

/-- The points of a loop in a sheet of the vertex of `r`, ending at `r`. -/
def loopWord (r : D) (top : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  [Γ.rot (Γ.rot r), Γ.rot r, r].flatMap fun d =>
    loopSide L p d true top ++ loopSide L p d false top

variable {L} {p}

/-- The points of one side of a loop. -/
theorem mem_loopSide {d : D} {c top : Bool} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ loopSide L p d c top ↔
      x.1 = d ∧ x.2.1 = c ∧ x.2.2.1 = top ∧ pointCurve L x = p := by
  simp [loopSide, selectPoints, mem_sideWord, and_assoc]

/-- The word has the points of the loop in that sheet of the vertex. -/
theorem mem_loopWord {r : D} {top : Bool} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ loopWord L p r top ↔
      Γ.vert x.1 = Γ.vert r ∧ x.2.2.1 = top ∧ pointCurve L x = p := by
  simp only [loopWord, List.mem_flatMap, List.mem_append, mem_loopSide, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨d, hd, h⟩
    rcases h with ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩ <;> rcases hd with e | e | e <;>
      simp [e, h, Γ.vert_rot_apply]
  · rintro ⟨hv, ht, hp⟩
    refine ⟨x.1, ?_, ?_⟩
    · rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hv with e | e | e <;> simp [e]
    · rcases Bool.eq_false_or_eq_true x.2.1 with h | h <;> simp [h, ht, hp]

variable {dir : E → D}

/-- A bundle of selected curves is the side of the loop at the tail. -/
theorem bundleWord_eq {d : D} (h : dir (Γ.edge d) = d) (top : Bool) :
    bundleWord L (fun q => decide (q = p)) dir (Γ.edge d) top = loopSide L p d false top := by
  simp [bundleWord, Modular.edgeWord, loopSide, h]

/-- At the head the side of the loop is the mirrored bundle. -/
theorem reverse_map_bundleWord (hdir : Γ.IsBranching dir) {d : D} (h : dir (Γ.edge d) ≠ d)
    (top : Bool) :
    ((bundleWord L (fun q => decide (q = p)) dir (Γ.edge d) top).map joinPoint).reverse =
      loopSide L p d false top := by
  have hd : Γ.flip (dir (Γ.edge d)) = d :=
    ((((Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir.1 _)).resolve_left (Ne.symm h))).symm
  rw [bundleWord, ← Modular.selectPoints_map_joinPoint,
    Modular.map_joinPoint_edgeWord, hd, loopSide, Modular.reverse_selectPoints,
    Modular.reverse_sideWord, Bool.not_true]

/-- The other sides of the points on a corner are its points in the other sheet. -/
theorem map_joinPoint_loopSide_corner (d : D) (top : Bool) :
    (loopSide L p d true top).map joinPoint = loopSide L p d true (!top) := by
  rw [loopSide, ← Modular.selectPoints_map_joinPoint, Modular.map_joinPoint_sideWord]
  rfl

/-- A corner of an incoming root. -/
theorem cornerSheet_false_eq (r : D) (i : Fin 3) (top : Bool) :
    cornerSheet L (fun q => decide (q = p)) r false i top =
      loopSide L p (Modular.wordCorner Γ r false i) true top := by
  cases top <;> simp [cornerSheet, cornerWord, loopSide, ← Modular.selectPoints_map_joinPoint,
    Modular.map_joinPoint_sideWord]

end Words

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- The place below the crossing of a label. -/
def wordLow : WordLabel L → ℝ :=
  Sum.elim (fun q => bodySlot q.2.2.1 (G.pointAcross q)) fun d => legPosition Γ G.base d.1

/-- The place above the crossing of a label. -/
def wordHigh : WordLabel L → ℝ :=
  Sum.elim (G.slotEnd L) fun d => legPosition Γ G.base d.1

/-- The place below the crossing of a point of the rows. -/
theorem wordLow_wordIncl (i : StackLabel L p v) : G.wordLow (wordIncl i) = G.lowPosition i := by
  rcases i with q | d <;> rfl

/-- The place above the crossing of a point of the rows. -/
theorem wordHigh_wordIncl (i : StackLabel L p v) : G.wordHigh (wordIncl i) = G.topPosition i := by
  rcases i with q | d <;> rfl

/-- A rank that tells the labels of a row apart and refines the layers. -/
def wordRank (x : WordLabel L) : ℝ :=
  wordLevel x + G.wordLow x / 16

/-- Below the sheet, between the sheets, above the sheet. -/
theorem wordRank_mem (x : WordLabel L) :
    (∀ q, x = .inl q → if q.2.2.1 then 1 < G.wordRank x else G.wordRank x < 0) ∧
      ∀ d, x = .inr d → 0 ≤ G.wordRank x ∧ G.wordRank x ≤ 1 := by
  refine ⟨fun q hq => ?_, fun d hd => ?_⟩
  · subst hq
    have h := bodySlot_mem q.2.2.1 (X := G.pointAcross q)
      ⟨by linarith [(G.pointAcross_mem q).1], by linarith [(G.pointAcross_mem q).2]⟩
    cases hs : q.2.2.1 <;>
      simp only [hs, wordRank, wordLevel, wordLow, Sum.elim_inl, Bool.false_eq_true, if_false,
        if_true] at h ⊢ <;> linarith [h.1, h.2]
  · subst hd
    obtain ⟨h₁, h₂⟩ := legPosition_mem (Γ := Γ) G.base d.1
    simp only [wordRank, wordLevel, wordLow, Sum.elim_inr]
    constructor <;> linarith

/-- The rank refines the layers. -/
theorem wordRank_lt_of_level_lt {x y : WordLabel L} (h : wordLevel x < wordLevel y) :
    G.wordRank x < G.wordRank y := by
  have hx := G.wordRank_mem x
  have hy := G.wordRank_mem y
  rcases x with q | d <;> rcases y with q' | d'
  · have a := hx.1 q rfl
    have b := hy.1 q' rfl
    cases e : q.2.2.1 <;> cases e' : q'.2.2.1 <;> simp [wordLevel, e, e'] at h a b ⊢ <;> linarith
  · have a := hx.1 q rfl
    cases e : q.2.2.1 <;> simp [wordLevel, e] at h a ⊢ <;> linarith [(hy.2 d' rfl).1]
  · have b := hy.1 q' rfl
    cases e : q'.2.2.1 <;> simp [wordLevel, e] at h b ⊢ <;> linarith [(hx.2 d rfl).2]
  · simp [wordLevel] at h

/-- The signed label of a point of the rows: a leg by the branching, the loop by its direction. -/
def wordPoint {M : Type w} (s : M) (up : E → Bool) (col : E → M) : WordLabel L → M × Bool :=
  Sum.elim (fun q => (s, isExit L q))
    fun d => (col (Γ.edge d.1), (!(G.isHead d.1 == up (Γ.edge d.1))) == d.2)

/-- The signed colour of a point of the rows. -/
theorem pointLabel_wordPoint {M : Type w} {C : Type v} (S : M → C) (s : M) (up : E → Bool)
    (col : E → M) (i : StackLabel L p v) :
    (S (G.wordPoint s up col (wordIncl i)).1, (G.wordPoint s up col (wordIncl i)).2) =
      G.stackPoint (S s) true up (fun e => S (col e)) i := by
  rcases i with q | d
  · cases h : isExit L q.1 <;> simp [wordPoint, wordIncl, stackPoint, h]
  · cases h : (G.isHead d.1 == up (Γ.edge d.1)) <;>
      simp [wordPoint, wordIncl, stackPoint, legEnd, h]

/-- Partners have opposite labels. -/
theorem wordPoint_partner {M : Type w} (s : M) (up : E → Bool) (col : E → M) (x : WordLabel L) :
    G.wordPoint s up col (wordPartner x) = opposite (G.wordPoint s up col x) := by
  rcases x with q | d
  · exact Modular.pointLabel_joinPoint (fun _ => s) q
  · simp only [wordPoint, wordPartner, Sum.map_inr, Sum.elim_inr, opposite]
    cases (G.isHead d.1 == up (Γ.edge d.1)) <;> cases d.2 <;> rfl

/-- The ends of a chord have opposite labels. -/
theorem wordPoint_chord {M : Type w} (s : M) (up : E → Bool) (col : E → M) (x : WordLabel L) :
    G.wordPoint s up col (wordChord x) = opposite (G.wordPoint s up col x) := by
  rcases x with q | d
  · exact Modular.pointLabel_chord (fun _ => s) q
  · exact G.wordPoint_partner s up col (Sum.inr d)

variable (L) [DecidableEq P] (p : P)

/-- **The row below the crossing**: the bottom sheet, the top sheet and the legs. -/
def lowWord (v : V) : List (WordLabel L) :=
  (loopWord L p (G.base v) false).map Sum.inl ++ ((loopWord L p (G.base v) true).map Sum.inl ++
    (G.legDarts v).map fun d => Sum.inr (d, true))

/-- A leg with the points beside it: on the left seen along its ribbon, the top sheet nearer. -/
def legWindow (d : D) : List (WordLabel L) :=
  if G.tail (Γ.edge d) = d then
    (loopSide L p d false false).map Sum.inl ++
      ((loopSide L p d false true).map Sum.inl ++ [Sum.inr (d, true)])
  else [Sum.inr (d, true)] ++
    ((loopSide L p d false true).map Sum.inl ++ (loopSide L p d false false).map Sum.inl)

/-- The pairs of a corner, with the signs `pt`. -/
def cornerRow {M : Type w} (pt : WordLabel L → M × Bool) (d : D) : List (WordLabel L) :=
  rimWord pt wordPartner ((loopSide L p d true false).map Sum.inl)

/-- **The row above the crossing**: corners and legs from left to right. -/
def highWord {M : Type w} (pt : WordLabel L → M × Bool) (v : V) : List (WordLabel L) :=
  (G.legDarts v).flatMap fun d => cornerRow L p pt d ++ G.legWindow L p d

variable {L} {p}

/-- The labels of the row below are the points of the rows. -/
theorem mem_lowWord {v : V} {x : WordLabel L} :
    x ∈ G.lowWord L p v ↔ x ∈ range (wordIncl : StackLabel L p v → WordLabel L) := by
  have hv := G.vert_base v
  constructor
  · simp only [lowWord, List.mem_append, List.mem_map, mem_loopWord, hv]
    rintro (⟨q, ⟨h, -, hp⟩, rfl⟩ | ⟨q, ⟨h, -, hp⟩, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨.inl ⟨q, hp, h⟩, rfl⟩
    · exact ⟨.inl ⟨q, hp, h⟩, rfl⟩
    · refine ⟨.inr ⟨d, ?_⟩, rfl⟩
      simp only [legDarts, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [Γ.vert_rot_apply, hv]
  · rintro ⟨q | d, rfl⟩
    · simp only [lowWord, wordIncl, Sum.map_inl, List.mem_append, List.mem_map, mem_loopWord]
      cases h : q.1.2.2.1
      · exact Or.inl ⟨q.1, ⟨q.2.2.trans hv.symm, h, q.2.1⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨q.1, ⟨q.2.2.trans hv.symm, h, q.2.1⟩, rfl⟩)
    · simp only [lowWord, wordIncl, Sum.map_inr, List.mem_append, List.mem_map]
      refine Or.inr (Or.inr ⟨d.1, ?_, rfl⟩)
      rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq (r := G.base v) (d := d.1)
        (d.2.trans hv.symm) with e | e | e <;> simp [legDarts, e]

/-- A pair of a corner. -/
theorem mem_cornerRow {M : Type w} {pt : WordLabel L → M × Bool} {d : D} {x : WordLabel L} :
    x ∈ cornerRow L p pt d ↔
      ∃ q, pointCurve L q = p ∧ q.1 = d ∧ q.2.1 = true ∧ x = Sum.inl q := by
  have hj : ∀ q : Γ.SidePoint L.mid L.corner, q.2.1 = true → (joinPoint q).1 = q.1 ∧
      (joinPoint q).2.1 = true ∧ (joinPoint q).2.2.1 = !q.2.2.1 := fun q hq => joinPoint_corner hq
  simp only [cornerRow, rimWord, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
    obtain ⟨h₁, h₂, -, h₄⟩ := mem_loopSide.1 hq
    have hx' : x = Sum.inl q ∨ x = Sum.inl (joinPoint q) := by
      unfold pairList at hx
      cases e : (pt (Sum.inl q)).2 <;> simp [e, wordPartner] at hx <;> tauto
    rcases hx' with rfl | rfl
    · exact ⟨q, h₄, h₁, h₂, rfl⟩
    · exact ⟨joinPoint q, by rw [Modular.pointCurve_joinPoint, h₄], (hj q h₂).1.trans h₁,
        (hj q h₂).2.1, rfl⟩
  · rintro ⟨q, hp, hd, hc, rfl⟩
    cases hs : q.2.2.1
    · refine ⟨_, ⟨q, mem_loopSide.2 ⟨hd, hc, hs, hp⟩, rfl⟩, ?_⟩
      unfold pairList
      cases (pt (Sum.inl q)).2 <;> simp
    · refine ⟨_, ⟨joinPoint q, mem_loopSide.2 ⟨(hj q hc).1.trans hd, (hj q hc).2.1,
        by rw [(hj q hc).2.2, hs, Bool.not_true], by rw [Modular.pointCurve_joinPoint, hp]⟩,
        rfl⟩, ?_⟩
      unfold pairList
      cases (pt (Sum.inl (joinPoint q))).2 <;>
        simp [wordPartner, L.isCurveFamily.involutive_join _]

/-- The points beside a leg. -/
theorem mem_legWindow {d : D} {x : WordLabel L} :
    x ∈ G.legWindow L p d ↔
      (∃ q, pointCurve L q = p ∧ q.1 = d ∧ q.2.1 = false ∧ x = Sum.inl q) ∨
        x = Sum.inr (d, true) := by
  have key : x ∈ (loopSide L p d false false).map Sum.inl ∨
      x ∈ (loopSide L p d false true).map Sum.inl ↔
      ∃ q, pointCurve L q = p ∧ q.1 = d ∧ q.2.1 = false ∧ x = Sum.inl q := by
    simp only [List.mem_map, mem_loopSide]
    constructor
    · rintro (⟨q, ⟨h₁, h₂, -, h₄⟩, rfl⟩ | ⟨q, ⟨h₁, h₂, -, h₄⟩, rfl⟩) <;>
        exact ⟨q, h₄, h₁, h₂, rfl⟩
    · rintro ⟨q, h₁, h₂, h₃, rfl⟩
      cases hs : q.2.2.1
      · exact Or.inl ⟨q, ⟨h₂, h₃, hs, h₁⟩, rfl⟩
      · exact Or.inr ⟨q, ⟨h₂, h₃, hs, h₁⟩, rfl⟩
  rw [← key, legWindow]
  split_ifs <;> simp only [List.mem_append, List.mem_singleton] <;> tauto

/-- The labels of the row above are the points of the rows. -/
theorem mem_highWord {M : Type w} {pt : WordLabel L → M × Bool} {v : V} {x : WordLabel L} :
    x ∈ G.highWord L p pt v ↔ x ∈ range (wordIncl : StackLabel L p v → WordLabel L) := by
  have hv := G.vert_base v
  have hd : ∀ d : D, d ∈ G.legDarts v ↔ Γ.vert d = v := fun d => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [legDarts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [Γ.vert_rot_apply, hv]
    · rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq (r := G.base v) (d := d)
        (h.trans hv.symm) with e | e | e <;> simp [legDarts, e]
  simp only [highWord, List.mem_flatMap, hd, List.mem_append, mem_cornerRow, mem_legWindow]
  constructor
  · rintro ⟨d, h, ⟨q, hp, rfl, -, rfl⟩ | ⟨q, hp, rfl, -, rfl⟩ | rfl⟩
    · exact ⟨.inl ⟨q, hp, h⟩, rfl⟩
    · exact ⟨.inl ⟨q, hp, h⟩, rfl⟩
    · exact ⟨.inr ⟨d, h⟩, rfl⟩
  · rintro ⟨q | d, rfl⟩
    · refine ⟨q.1.1, q.2.2, ?_⟩
      cases hc : q.1.2.1
      · exact Or.inr (Or.inl ⟨q.1, q.2.1, rfl, hc, rfl⟩)
      · exact Or.inl ⟨q.1, q.2.1, rfl, hc, rfl⟩
    · exact ⟨d.1, d.2, Or.inr (Or.inr rfl)⟩

/-- The places of one side of a hexagon follow the decreasing numbers. -/
theorem pairwise_loopSide (d : D) (c top : Bool) :
    (loopSide L p d c top).Pairwise fun x y => G.pointAcross x < G.pointAcross y := by
  refine List.Pairwise.filter _ ?_
  simp only [sideWord, cond_false, List.pairwise_reverse, List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {i j} hij => ?_
  have h : (((i : ℕ) : ℝ) + 1) / ((Γ.sidePoints L.mid L.corner d c top : ℕ) + 1) <
      (((j : ℕ) : ℝ) + 1) / ((Γ.sidePoints L.mid L.corner d c top : ℕ) + 1) := by
    have h' : (i : ℕ) < (j : ℕ) := hij
    gcongr
  cases c <;> simp only [pointAcross, Bool.false_eq_true, if_false, if_true] <;> linarith

/-- A leg dart further left stands at a smaller position. -/
theorem legPosition_legDarts (hΓ : Γ.IsTrivalent) (v : V) :
    (G.legDarts v).Pairwise fun d e => legPosition Γ G.base d + 1 ≤ legPosition Γ G.base e := by
  obtain ⟨h1, h0, h2⟩ := G.legPosition_values hΓ v
  simp [legDarts, h0, h1, h2]

/-- The word of the loop is in the order of the places. -/
theorem pairwise_loopWord (v : V) (top : Bool) :
    (loopWord L p (G.base v) top).Pairwise fun x y => G.pointAcross x < G.pointAcross y := by
  have hb : ∀ {d : D} {c : Bool} {x}, x ∈ loopSide L p d c top →
      (c = true → G.pointAcross x < legPosition Γ G.base d - 1 / 4) ∧
        (c = false → legPosition Γ G.base d - 1 / 8 < G.pointAcross x) ∧
        legPosition Γ G.base d - 3 / 4 < G.pointAcross x ∧
          G.pointAcross x < legPosition Γ G.base d + 1 / 8 := by
    intro d c x hx
    obtain ⟨rfl, rfl, -, -⟩ := mem_loopSide.1 hx
    rcases Bool.eq_false_or_eq_true x.2.1 with h | h
    · have a := G.pointAcross_corner_mem h
      simp only [h, one_div, forall_const, Bool.true_eq_false, IsEmpty.forall_iff, true_and]
      exact ⟨by linarith [a.2], by linarith [a.1], by linarith [a.2]⟩
    · have a := abs_lt.1 (G.abs_pointAcross_sub_lt h)
      simp only [h, Bool.false_eq_true, one_div, IsEmpty.forall_iff, forall_const, true_and]
      exact ⟨by linarith [a.1], by linarith [a.1], by linarith [a.2]⟩
  refine List.pairwise_flatMap.2 ⟨fun d _ => List.pairwise_append.2 ⟨G.pairwise_loopSide _ _ _,
    G.pairwise_loopSide _ _ _, fun x hx y hy => ?_⟩, (G.legPosition_legDarts L.trivalent v).imp ?_⟩
  · linarith [(hb hx).1 rfl, (hb hy).2.1 rfl]
  · intro d e hde x hx y hy
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy <;>
      linarith [(hb hx).2.2.2, (hb hy).2.2.1]

/-- **The row below is in the order of the places below.** -/
theorem pairwise_lowWord (v : V) :
    (G.lowWord L p v).Pairwise fun x y => G.wordLow x < G.wordLow y := by
  have hm : ∀ q : Γ.SidePoint L.mid L.corner, G.pointAcross q ∈ Ioo (-2 : ℝ) 2 := fun q =>
    ⟨by linarith [(G.pointAcross_mem q).1], by linarith [(G.pointAcross_mem q).2]⟩
  have hs : ∀ top, ((loopWord L p (G.base v) top).map Sum.inl :
      List (WordLabel L)).Pairwise fun x y => G.wordLow x < G.wordLow y := fun top =>
    List.pairwise_map.2 ((G.pairwise_loopWord v top).imp_of_mem fun {x y} hx hy h => by
      simp only [wordLow, Sum.elim_inl, bodySlot, (mem_loopWord.1 hx).2.1, (mem_loopWord.1 hy).2.1]
      linarith)
  have hl : ∀ q : Γ.SidePoint L.mid L.corner, ∀ d : D,
      bodySlot q.2.2.1 (G.pointAcross q) < legPosition Γ G.base d := fun q d => by
    linarith [(bodySlot_mem_box q.2.2.1 (hm q)).2, (legPosition_mem (Γ := Γ) G.base d).1]
  refine List.pairwise_append.2 ⟨hs false, List.pairwise_append.2 ⟨hs true, List.pairwise_map.2
    ((G.legPosition_legDarts L.trivalent v).imp fun h => by
      simp only [wordLow, Sum.elim_inr]; linarith), ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    exact hl q d
  · intro x hx y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hy
      simp only [wordLow, Sum.elim_inl, (mem_loopWord.1 hq).2.1, (mem_loopWord.1 hq').2.1]
      exact bodySlot_false_lt_true (hm q) (hm q')
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
      exact hl q d

/-- The two slots of the pair of a point of a corner are next to each other, and apart from the
next pair. -/
theorem pairwise_cornerRow {M : Type w} {pt : WordLabel L → M × Bool}
    (hpt : ∀ q, (pt (Sum.inl q)).2 = isExit L q) (d : D) :
    (cornerRow L p pt d).Pairwise fun x y => G.wordHigh x < G.wordHigh y := by
  obtain ⟨hg, -⟩ := G.collarGap_spec L
  refine List.pairwise_flatMap.2 ⟨fun a ha => ?_, List.pairwise_map.2
    ((G.pairwise_loopSide d true false).imp_of_mem ?_)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨-, hc, hs, -⟩ := mem_loopSide.1 hq
    obtain ⟨-, hjc, hjs⟩ := joinPoint_corner hc
    have e : G.slotEnd L (joinPoint q) = G.cornerSlot L q (1 / 2) := by
      simp [slotEnd, hjc, sheetSign, hjs, hs, cornerSlot_joinPoint hc]
    have e' : G.slotEnd L q = G.cornerSlot L q (-1 / 2) := by
      simp [slotEnd, hc, sheetSign, hs, neg_div]
    unfold pairList
    rw [hpt]
    cases he : isExit L q <;>
      simp [wordPartner, wordHigh, e, e', cornerSlot, cornerTilt, he, sheetSign, hs] <;>
      linarith
  · intro q q' hq hq' h x hx y hy
    obtain ⟨hd, hc, hs, -⟩ := mem_loopSide.1 hq
    obtain ⟨hd', hc', hs', -⟩ := mem_loopSide.1 hq'
    have hv : Γ.vert q'.1 = Γ.vert q.1 := by rw [hd, hd']
    have hne : q' ≠ q := fun e => by simp [e] at h
    have hsep := (G.collarGap_spec L).2.2.1 q' q hv.symm (by rw [hs, hs']) hne
    rw [abs_of_pos (sub_pos.2 h)] at hsep
    have hb := cornerBase_pointAcross_lt (G := G) (q := q) hc' hsep hg.le
    have key : ∀ (r : Γ.SidePoint L.mid L.corner) (z), r.2.1 = true →
        z ∈ pairList pt wordPartner (Sum.inl r) →
          |G.wordHigh z - cornerBase (G.pointAcross r)| ≤ G.collarGap L / 32 := by
      intro r z hr hz
      have hz' : z = Sum.inl r ∨ z = Sum.inl (joinPoint r) := by
        unfold pairList at hz
        cases e : (pt (Sum.inl r)).2 <;> simp [e, wordPartner] at hz <;> tauto
      rcases hz' with rfl | rfl
      · simp only [wordHigh, Sum.elim_inl, slotEnd, hr, if_true, cornerSlot, add_sub_cancel_left]
        exact abs_cornerTilt_mul_le r (by rcases sheetSign_cases r with e | e <;> norm_num [e])
      · simp only [wordHigh, Sum.elim_inl, slotEnd, (joinPoint_corner hr).2.1, if_true]
        rw [cornerSlot_joinPoint hr, cornerSlot, add_sub_cancel_left]
        exact abs_cornerTilt_mul_le r
          (by rcases sheetSign_cases (joinPoint r) with e | e <;> norm_num [e])
    linarith [abs_le.1 (key q x hc hx), abs_le.1 (key q' y hc' hy)]

/-- The bounds of the places beside a leg. -/
theorem abs_wordHigh_sub_le {d : D} {x : WordLabel L} (hx : x ∈ G.legWindow L p d) :
    |G.wordHigh x - legPosition Γ G.base d| < 3 / 16 := by
  rcases (G.mem_legWindow).1 hx with ⟨q, -, rfl, hc, rfl⟩ | rfl
  · simp only [wordHigh, Sum.elim_inl, slotEnd, hc, Bool.false_eq_true, if_false]
    exact (legSlot_mem hc).2
  · simp [wordHigh]

/-- The bounds of the places round a corner. -/
theorem wordHigh_cornerRow_mem {M : Type w} {pt : WordLabel L → M × Bool} {d : D} {x : WordLabel L}
    (hx : x ∈ cornerRow L p pt d) :
    G.wordHigh x ∈ Ioo (legPosition Γ G.base d - 51 / 64) (legPosition Γ G.base d - 3 / 16) := by
  obtain ⟨q, -, rfl, hc, rfl⟩ := mem_cornerRow.1 hx
  have ht := abs_le.1 (abs_cornerTilt_mul_le (G := G) q (z := sheetSign q / 2)
    (by rcases sheetSign_cases q with e | e <;> norm_num [e]))
  have hg := (G.collarGap_spec L).2.1
  have ha := G.pointAcross_corner_mem hc
  simp only [wordHigh, Sum.elim_inl, slotEnd, hc, if_true, cornerSlot]
  rcases cornerBase_pointAcross_cases (G := G) hc with ⟨hX, hb⟩ | ⟨-, -, hb⟩
  · obtain ⟨hl, -⟩ := legPosition_mem (Γ := Γ) G.base q.1
    have hp : legPosition Γ G.base q.1 = -1 := by
      rcases legPosition_cases (Γ := Γ) G.base q.1 with e | e | e <;> rw [e] at ha <;>
        linarith [ha.1, ha.2, hX.2]
    rw [hp]
    constructor <;> linarith [hb.1, hb.2]
  · rw [hb]
    constructor <;> linarith [ha.1, ha.2]

/-- The window of a leg is in the order of the places above. -/
theorem pairwise_legWindow (d : D) :
    (G.legWindow L p d).Pairwise fun x y => G.wordHigh x < G.wordHigh y := by
  have hs : ∀ top, ((loopSide L p d false top).map Sum.inl :
      List (WordLabel L)).Pairwise fun x y => G.wordHigh x < G.wordHigh y := fun top =>
    List.pairwise_map.2 ((G.pairwise_loopSide d false top).imp_of_mem fun {x y} hx hy h => by
      obtain ⟨hd, -, hs, -⟩ := mem_loopSide.1 hx
      obtain ⟨hd', -, hs', -⟩ := mem_loopSide.1 hy
      exact slotEnd_lt_slotEnd (by rw [hd, hd']) (by rw [hs, hs']) h)
  have off : ∀ {top} {x : WordLabel L}, x ∈ ((loopSide L p d false top).map Sum.inl :
      List (WordLabel L)) → |G.wordHigh x - legPosition Γ G.base d -
        (if G.tail (Γ.edge d) = d then -1 else 1) * (if top then 1 / 16 else 5 / 32)| < 1 / 32 := by
    intro top x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨rfl, hc, rfl, -⟩ := mem_loopSide.1 hq
    have a := abs_lt.1 (G.abs_pointAcross_sub_lt hc)
    simp only [wordHigh, Sum.elim_inl, slotEnd, hc, Bool.false_eq_true, if_false, legSlot]
    rw [abs_lt]
    constructor <;> linarith
  have leg : G.wordHigh (Sum.inr (d, true) : WordLabel L) = legPosition Γ G.base d := rfl
  by_cases h : G.tail (Γ.edge d) = d
  · rw [legWindow, if_pos h]
    refine List.pairwise_append.2 ⟨hs false, List.pairwise_append.2 ⟨hs true,
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
    · have a := abs_lt.1 (off hx)
      obtain rfl := List.mem_singleton.1 hy
      simp [h] at a
      rw [leg]
      linarith
    · have a := abs_lt.1 (off hx)
      simp [h] at a
      rcases List.mem_append.1 hy with hy | hy
      · have b := abs_lt.1 (off hy)
        simp [h] at b
        linarith
      · obtain rfl := List.mem_singleton.1 hy
        rw [leg]
        linarith
  · rw [legWindow, if_neg h]
    refine List.pairwise_append.2 ⟨List.pairwise_singleton _ _, List.pairwise_append.2
      ⟨hs true, hs false, fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
    · have a := abs_lt.1 (off hx)
      have b := abs_lt.1 (off hy)
      simp [h] at a b
      linarith
    · obtain rfl := List.mem_singleton.1 hx
      rw [leg]
      rcases List.mem_append.1 hy with hy | hy <;> have b := abs_lt.1 (off hy) <;>
        simp [h] at b <;> linarith

/-- **The row above is in the order of the places above.** -/
theorem pairwise_highWord {M : Type w} {pt : WordLabel L → M × Bool}
    (hpt : ∀ q, (pt (Sum.inl q)).2 = isExit L q) (v : V) :
    (G.highWord L p pt v).Pairwise fun x y => G.wordHigh x < G.wordHigh y := by
  refine List.pairwise_flatMap.2 ⟨fun d _ => List.pairwise_append.2 ⟨G.pairwise_cornerRow hpt d,
    G.pairwise_legWindow d, fun x hx y hy => ?_⟩, (G.legPosition_legDarts L.trivalent v).imp ?_⟩
  · linarith [(G.wordHigh_cornerRow_mem hx).2, abs_lt.1 (G.abs_wordHigh_sub_le hy)]
  · intro d e hde x hx y hy
    have hx' : G.wordHigh x < legPosition Γ G.base d + 3 / 16 := by
      rcases List.mem_append.1 hx with hx | hx
      · linarith [(G.wordHigh_cornerRow_mem hx).2]
      · linarith [abs_lt.1 (G.abs_wordHigh_sub_le hx)]
    have hy' : legPosition Γ G.base e - 51 / 64 < G.wordHigh y := by
      rcases List.mem_append.1 hy with hy | hy
      · exact (G.wordHigh_cornerRow_mem hy).1
      · linarith [abs_lt.1 (G.abs_wordHigh_sub_le hy)]
    linarith

variable (L p) in
/-- The two sheets of the side of the loop at a leg, as rows of labels. -/
abbrev windowPair (d : D) :
    FreeMonoidalCategory (WordLabel L) × FreeMonoidalCategory (WordLabel L) :=
  (listTree ((loopSide L p d false false).map Sum.inl),
    listTree ((loopSide L p d false true).map Sum.inl))

variable (L p) in
/-- The points of a corner in the bottom sheet, as labels. -/
abbrev cornerLabels (d : D) : List (WordLabel L) :=
  (loopSide L p d true false).map Sum.inl

variable (L) in
/-- A leg as a row of one label. -/
abbrev legTree (d : D) : FreeMonoidalCategory (WordLabel L) :=
  .of (Sum.inr (d, true))

/-- **The row above at a root that comes in**, when the ribbons follow the branching. -/
theorem highWord_eq_labels {M : Type w} (pt : WordLabel L → M × Bool) {v : V}
    (h₀ : G.tail (Γ.edge (Γ.rot (Γ.rot (G.base v)))) = Γ.rot (Γ.rot (G.base v)))
    (h₁ : G.tail (Γ.edge (Γ.rot (G.base v))) = Γ.rot (G.base v))
    (h₂ : G.tail (Γ.edge (G.base v)) ≠ G.base v) :
    G.highWord L p pt v = labels (contentRow pt wordPartner (windowPair L p (G.base v))
      (windowPair L p (Γ.rot (Γ.rot (G.base v)))) (windowPair L p (Γ.rot (G.base v)))
      (legTree L (Γ.rot (Γ.rot (G.base v)))) (legTree L (Γ.rot (G.base v))) (legTree L (G.base v))
      (cornerLabels L p (Γ.rot (Γ.rot (G.base v)))) (cornerLabels L p (Γ.rot (G.base v)))
      (cornerLabels L p (G.base v))) := by
  simp only [highWord, cornerRow, legWindow, h₀, h₁, h₂, if_true, if_false, legDarts,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, LabelledLanes.labels, labels_listTree,
    List.append_assoc, List.cons_append, List.nil_append]

/-- **The row above at a root that goes out**, when the ribbons follow the branching. -/
theorem highWord_eq_labels_mirror {M : Type w} (pt : WordLabel L → M × Bool) {v : V}
    (h₀ : G.tail (Γ.edge (Γ.rot (Γ.rot (G.base v)))) ≠ Γ.rot (Γ.rot (G.base v)))
    (h₁ : G.tail (Γ.edge (Γ.rot (G.base v))) ≠ Γ.rot (G.base v))
    (h₂ : G.tail (Γ.edge (G.base v)) = G.base v) :
    G.highWord L p pt v = labels (mirrorContentRow pt wordPartner (windowPair L p (G.base v))
      (windowPair L p (Γ.rot (Γ.rot (G.base v)))) (windowPair L p (Γ.rot (G.base v)))
      (legTree L (Γ.rot (Γ.rot (G.base v)))) (legTree L (Γ.rot (G.base v))) (legTree L (G.base v))
      (cornerLabels L p (Γ.rot (Γ.rot (G.base v)))) (cornerLabels L p (Γ.rot (G.base v)))
      (cornerLabels L p (G.base v))) := by
  simp only [highWord, cornerRow, legWindow, h₀, h₁, h₂, if_true, if_false, legDarts,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, LabelledLanes.labels,
    labels_listTree, List.append_assoc, List.cons_append, List.nil_append]

/-- The sides of the loop lie in their sheets. -/
theorem isSheeted_windowPair (d : D) : IsSheeted G.wordRank (windowPair L p d) := by
  constructor <;> intro x hx <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (labels_listTree _ ▸ hx) <;>
    simpa [(mem_loopSide.1 hq).2.2.1] using (G.wordRank_mem (Sum.inl q)).1 q rfl

/-- A point of a corner is below and the other side of it above. -/
theorem wordRank_cornerLabels (d : D) :
    ∀ x ∈ cornerLabels L p d, G.wordRank x < 0 ∧ 1 < G.wordRank (wordPartner x) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  obtain ⟨-, hc, hs, -⟩ := mem_loopSide.1 hq
  refine ⟨by simpa [hs] using (G.wordRank_mem (Sum.inl q)).1 q rfl, ?_⟩
  simpa [wordPartner, (joinPoint_corner hc).2.2, hs] using
    (G.wordRank_mem (Sum.inl (joinPoint q))).1 _ rfl

omit [DecidableEq P] in
/-- A leg lies between the sheets. -/
theorem isMiddle_legTree (d : D) : IsMiddle G.wordRank (legTree L d) := fun x hx => by
  obtain rfl := List.mem_singleton.1 hx
  exact (G.wordRank_mem _).2 _ rfl

/-- The labels of the row below have different ranks. -/
theorem nodup_map_wordRank (v : V) : ((G.lowWord L p v).map G.wordRank).Nodup := by
  refine List.nodup_map_iff_inj_on ((G.pairwise_lowWord v).imp fun h e => by simp [e] at h) |>.2 ?_
  intro x hx y hy h
  have hle : wordLevel x = wordLevel y := le_antisymm
    (not_lt.1 fun hlt => (G.wordRank_lt_of_level_lt hlt).ne' h)
    (not_lt.1 fun hlt => (G.wordRank_lt_of_level_lt hlt).ne h)
  by_contra hne
  have : G.wordLow x ≠ G.wordLow y :=
    haveI : Std.Symm fun a b : WordLabel L => G.wordLow a ≠ G.wordLow b := ⟨fun _ _ h => h.symm⟩
    List.Pairwise.forall ((G.pairwise_lowWord v).imp ne_of_lt) hx hy hne
  simp only [wordRank, hle] at h
  exact this (by linarith)

end ThickGraph

end LatticeConjectures.Skein
