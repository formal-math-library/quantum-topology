/-
The operations on full states, computed on a layout with the block in any place.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Kind

/-!
# Single steps of layered states

If a full state is given by a layout, each operation on it is given by the layout that
`HandleCalculus.FreeBP.OpsData.computes` gives; no condition on the range remains, because the
chords of the layout show that the operation is in range.

* `HandleCalculus.FreeBP.OpsData.isLeftEnd_of_lt`: an end below its mate is a left end.
* `crossAct_sorted`, `capAct_join`, `dblAct_block`, `eraseAct_block`: the steps.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- A position which is not its own mate lies among the ends. -/
theorem lt_size_of_mate_ne (s : d.St A) {x : ℕ} (h : (d.layeredOps A).mate s x ≠ x) :
    x < (d.layeredOps A).size s := by
  obtain ⟨q, l, y, hv, hr, rfl⟩ := s
  change mateIn l x ≠ x at h
  show x < 2 * l.length
  by_contra hx
  refine h (mateIn_of_not fun u hu e => ?_)
  have := hr u hu
  have := hv.good.lt u hu
  unfold Has at e
  omega

/-- An end below its mate is a left end. -/
theorem isLeftEnd_of_lt (s : d.St A) {p : ℕ} (h : p < (d.layeredOps A).mate s p) :
    (d.layeredOps A).IsLeftEnd s p :=
  ⟨h, (d.mate_spec s (d.lt_size_of_mate_ne s (Nat.ne_of_gt h))).1⟩

/-- The mate of an end of a chord of a layout of a state. -/
theorem mate_of_layout {s : d.St A} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (l, x)) (e : s.1 = (d.swapData A).cls (l, x))
    {u : Chord} (hu : u ∈ l) :
    (d.layeredOps A).mate s u.1 = u.2 ∧ (d.layeredOps A).mate s u.2 = u.1 := by
  show (d.swapData A).mate s.1 u.1 = u.2 ∧ (d.swapData A).mate s.1 u.2 = u.1
  rw [e, SwapData.mate_cls, SwapData.mate_cls]
  exact mateIn_left hv.good hu

/-- An erasing of a chord of the layout. -/
theorem eraseAct_block {s : d.St A} {pre post : List Chord} {p r : ℕ} {x : Elem A X}
    (hv : (d.swapData A).Valid (pre ++ (p, r) :: post, x))
    (e : s.1 = (d.swapData A).cls (pre ++ (p, r) :: post, x)) :
    (d.eraseAct p s).1 = (d.swapData A).cls (pre.map (reChord (eraseShift p r)) ++
        post.map (reChord (eraseShift p r)), place pre.length (removeMap d.counit) x) ∧
      (d.swapData A).Valid (pre.map (reChord (eraseShift p r)) ++
        post.map (reChord (eraseShift p r)), place pre.length (removeMap d.counit) x) := by
  have hm : (d.layeredOps A).mate s p = r := (d.mate_of_layout hv e (u := (p, r)) (by simp)).1
  have hl : p < r := hv.good.lt (p, r) (by simp)
  rw [d.eraseAct_val (d.isLeftEnd_of_lt s (hm.symm ▸ hl)), e]
  simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using
    d.computes (A := A) (K := .erase p r) trivial (pre := pre) (post := post) (x := x)
      (by simpa [BlockKind.block] using hv)

/-- A doubling of a chord of the layout. -/
theorem dblAct_block {s : d.St A} {pre post : List Chord} {p r : ℕ} {x : Elem A X}
    (hv : (d.swapData A).Valid (pre ++ (p, r) :: post, x))
    (e : s.1 = (d.swapData A).cls (pre ++ (p, r) :: post, x)) :
    (d.dblAct p s).1 = (d.swapData A).cls (pre.map (reChord (dblShift p r)) ++
        (p, r + 2) :: (p + 1, r + 1) :: post.map (reChord (dblShift p r)),
        place pre.length (splitMap d.comul) x) ∧
      (d.swapData A).Valid (pre.map (reChord (dblShift p r)) ++
        (p, r + 2) :: (p + 1, r + 1) :: post.map (reChord (dblShift p r)),
        place pre.length (splitMap d.comul) x) := by
  have hm : (d.layeredOps A).mate s p = r := (d.mate_of_layout hv e (u := (p, r)) (by simp)).1
  have hl : p < r := hv.good.lt (p, r) (by simp)
  rw [d.dblAct_val (d.isLeftEnd_of_lt s (hm.symm ▸ hl)), e]
  simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using
    d.computes (A := A) (K := .dbl p r) trivial (pre := pre) (post := post) (x := x)
      (by simpa [BlockKind.block] using hv)

/-- A maximum at two chords of the layout, the one at the left position higher. -/
theorem capAct_join {s : d.St A} {pre post : List Chord} {i : ℕ} {a b : Chord} {x : Elem A X}
    (ha : Has a i) (hb : Has b (i + 1))
    (hv : (d.swapData A).Valid (pre ++ a :: b :: post, x))
    (e : s.1 = (d.swapData A).cls (pre ++ a :: b :: post, x)) :
    (d.act .cap i s).1 = (d.swapData A).cls (pre.map (reChord (genShift .cap i)) ++
        reChord (genShift .cap i) (joinChord i a b) :: post.map (reChord (genShift .cap i)),
        place pre.length (joinMap (d.merge i a b)) x) ∧
      (d.swapData A).Valid (pre.map (reChord (genShift .cap i)) ++
        reChord (genShift .cap i) (joinChord i a b) :: post.map (reChord (genShift .cap i)),
        place pre.length (joinMap (d.merge i a b)) x) := by
  have hi : i + 1 < (d.layeredOps A).size s := by
    refine d.lt_size_of_mate_ne s ?_
    have := hv.good.lt b (by simp)
    obtain ⟨h₁, h₂⟩ := d.mate_of_layout hv e (u := b) (by simp)
    rcases hb with h | h <;> rw [← h]
    · omega
    · omega
  rw [d.act_val (g := .cap) (show i + Gen.cap.arity ≤ _ from hi), e]
  simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using
    d.computes (A := A) (K := .merge i a b) ⟨ha, hb⟩ (pre := pre) (post := post) (x := x)
      (by simpa [BlockKind.block] using hv)

/-- A crossing, read on a layout whose upper strand is higher. -/
theorem crossAct_sorted {s : d.St A} (o : Bool) {i : ℕ} (hi : i + 1 < (d.layeredOps A).size s) :
    ∃ l x, (d.swapData A).Valid (l, x) ∧ Ranged l ∧ s.1 = (d.swapData A).cls (l, x) ∧
      (d.act (.cross o) i s).1 = (d.swapData A).cls ((d.swapData A).crossRaw o i (l, x)) ∧
      (d.swapData A).Valid ((d.swapData A).crossRaw o i (l, x)) := by
  rw [d.act_val (g := .cross o) (show i + (Gen.cross o).arity ≤ _ from hi)]
  obtain ⟨q, l, x, hv, hr, rfl⟩ := s
  have hs := (d.swapData A).valid_sorted (key := posKey [upper o i, lower o i]) hv
  refine ⟨_, _, hs, hr.of_perm ((d.swapData A).sort_perm _ 0 l x).symm,
    ((d.swapData A).cls_sorted hv).symm, ?_, (d.swapData A).valid_crossRaw hs⟩
  show (d.swapData A).cross o i ((d.swapData A).cls (l, x)) = _
  rw [← (d.swapData A).cls_sorted (key := posKey [upper o i, lower o i]) hv]
  exact (d.swapData A).cross_cls hs ((d.swapData A).upperFirst_sorted hv)

end OpsData

end HandleCalculus.FreeBP
