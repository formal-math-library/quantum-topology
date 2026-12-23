/-
The special points and the branes of a surface that a list describes.
-/
import Canon.Lemmas.FurtherNotions.SurfaceStrata.CyclicWord
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Shapes

/-!
# The places of special points

The special points of a disc or an annulus lie at equal distances on its outer circle, with the
branes of its word on the arcs between them.

## Main definitions

* `FurtherNotions.SurfaceStrata.Shape.point`, `FurtherNotions.SurfaceStrata.Shape.brane`: the special points
  and the branes on the outer circle.

## Main results

* `FurtherNotions.SurfaceStrata.Shape.ListedBy.before`, `FurtherNotions.SurfaceStrata.Shape.ListedBy.after`:
  the branes on the two sides of a special point are those of the list.
* `FurtherNotions.SurfaceStrata.Sorting.exists_equiv`: the ends of the nodes and the open boundaries are
  the letters of the words.
* `FurtherNotions.SurfaceStrata.Sorting.existsUnique_annulus`: each closed boundary has one annulus.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Filter Set Topology

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {l : CellList α β}

namespace Shape

variable (C : Shape β)

/-- The first special point is `1`, or `1` halves the arc before it. -/
def offset : ℝ := cond C.marked 0 (1 / 2)

/-- The special points on the outer circle. -/
def point (j : ℕ) : Circle := arcPoint C.offset C.word.length j

/-- The branes on the outer circle. -/
def brane : Circle → L := arcLetter (C.word.map Prod.snd) C.outer C.offset

theorem offset_nonneg : 0 ≤ C.offset := by cases h : C.marked <;> norm_num [offset, h]

theorem offset_lt_one : C.offset < 1 := by cases h : C.marked <;> norm_num [offset, h]

variable {C} {j : ℕ}

theorem brane_point (h : j < C.word.length) : C.brane (C.point j) = C.word[j].2 := by
  rw [brane, point, ← List.length_map (as := C.word) Prod.snd, arcLetter_arcPoint (by simpa),
    List.getElem_map]

theorem before_brane (h : j < C.word.length) :
    Before C.brane (C.point j) (cyclicLetter (C.word.map Prod.snd) C.outer (j - 1)) := by
  simpa [brane, point] using before_arcLetter (w := C.word.map Prod.snd) (b := C.outer)
    (ε := C.offset) (List.ne_nil_of_length_pos (by simpa using (Nat.zero_le j).trans_lt h)) j

/-- The brane changes only at special points. -/
theorem eventually_brane {ζ : Circle} (h : ∀ j < C.word.length, C.point j ≠ ζ) :
    ∀ᶠ η in 𝓝 ζ, C.brane η = C.brane ζ :=
  eventually_arcLetter fun j hj => by simpa [point] using h j (by simpa using hj)

/-- The special points follow one another around the circle. -/
theorem angleDiff_point_lt {i : ℕ} (hij : i < j) (hj : j < C.word.length) :
    Circle.angleDiff 1 (C.point i) < Circle.angleDiff 1 (C.point j) :=
  angleDiff_arcPoint_lt C.offset_nonneg C.offset_lt_one hij hj

theorem point_zero (h : C.marked = true) : C.point 0 = 1 := by simp [point, arcPoint, offset, h]

theorem point_ne_one (h : C.marked = false) (hj : j < C.word.length) : C.point j ≠ 1 := fun h1 => by
  have := angleDiff_arcPoint C.offset_nonneg C.offset_lt_one hj
  rw [show arcPoint _ _ _ = 1 from h1, show Circle.angleDiff 1 1 = 0 by simp [Circle.angleDiff],
    offset, h, cond_false] at this
  have hn : (0 : ℝ) < C.word.length := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  exact absurd this.symm (by positivity)

variable {g : CellList α β}

/-- The brane at `1` if it is not a special point. -/
theorem ListedBy.brane_one (hC : C.ListedBy g) (h : C.marked = false) : C.brane 1 = C.outer := by
  rw [brane, ← Circle.exp_zero, arcLetter_exp,
    show ((C.word.map Prod.snd).length * 0 / (2 * Real.pi) - C.offset : ℝ) = -1 / 2 by
      norm_num [offset, h], show ⌊(-1 / 2 : ℝ)⌋ = -1 by norm_num [Int.floor_eq_iff]]
  cases hC with
  | @freeAnnulus _ _ w _ _ _ hw =>
    obtain rfl | hw' := eq_or_ne w []
    · rfl
    · rw [cyclicLetter_neg_one (by simpa), List.getLast_map,
        hw _ (List.getLast?_eq_some_getLast hw')]
  | disc | annulus => cases h
  | _ => rfl

/-- The branes on the two sides of a special point are those of the list. -/
theorem ListedBy.labels (h : l.IsNodal) (hC : C.ListedBy g) (hg : ∀ x ∈ g, x ∈ l)
    (hj : j < C.word.length) : l.labelAfter C.word[j].1 = some C.word[j].2 ∧
      l.labelBefore C.word[j].1 = some (cyclicLetter (C.word.map Prod.snd) C.outer (j - 1)) := by
  have key {x : CellItem L _ _ _ _} (hx : x ∈ l) {w} (hw : x.word = letters w) (b) {j}
      (hj : j < w.length) : l.labelAfter w[j].1 = some w[j].2 ∧
        l.labelBefore w[j].1 = some (cyclicLetter (w.map Prod.snd) b (j - 1)) :=
    ⟨CellList.labelAfter_eq h.nodup_slots hx (by
      rw [hw]
      exact List.mem_map_of_mem (List.getElem_mem hj)), labelBefore_word h hx hw b hj⟩
  cases hC with
  | freeDisc | exceptional => simp at hj
  | disc p w => exact key (hg _ List.mem_cons_self) rfl _ hj
  | annulus c p w => exact key (hg _ List.mem_cons_self) rfl _ hj
  | @freeAnnulus c b w p q x hw hx =>
    have hj' : j < w.length := hj
    refine (key (hg _ List.mem_cons_self) (w := (p, b) :: w) rfl b (j := j + 1)
      (by simpa)).imp_right fun h => h.trans (congrArg some ?_)
    rw [Nat.cast_add_one, add_sub_cancel_right, cyclicLetter_natCast (by simp; omega)]
    obtain _ | j := j
    · rw [Nat.cast_zero, zero_sub, cyclicLetter_neg_one (by simpa using List.length_pos_iff.1 hj'),
        List.getLast_map, hw _ (List.getLast?_eq_some_getLast _)]
      rfl
    · rw [Nat.cast_add_one, add_sub_cancel_right, cyclicLetter_natCast (by simp; omega)]
      simp

theorem ListedBy.after (h : l.IsNodal) (hC : C.ListedBy g) (hg : ∀ x ∈ g, x ∈ l)
    (hj : j < C.word.length) {b : L} (hb : l.labelAfter C.word[j].1 = some b) :
    After C.brane (C.point j) b := by
  rw [← Option.some.inj ((hC.labels h hg hj).1.symm.trans hb), ← brane_point hj]
  exact after_arcLetter _

theorem ListedBy.before (h : l.IsNodal) (hC : C.ListedBy g) (hg : ∀ x ∈ g, x ∈ l)
    (hj : j < C.word.length) {b : L} (hb : l.labelBefore C.word[j].1 = some b) :
    Before C.brane (C.point j) b :=
  Option.some.inj ((hC.labels h hg hj).2.symm.trans hb) ▸ before_brane hj

/-- The slots of a disc or an annulus are its special points and the ends of its own edge. -/
theorem ListedBy.coe_slots (hC : C.ListedBy g) : (g.slots : Multiset ℕ) =
    (g.flatMap CellItem.ends : Multiset ℕ) + (C.word.map Prod.fst : Multiset ℕ) := by
  have hw (w : List (ℕ × L)) : (letters w).map Prod.fst = w.map Prod.fst := List.map_map ..
  cases hC with
  | freeAnnulus h hx =>
    rw [← hw]
    obtain rfl | rfl := hx
    · exact Multiset.coe_eq_coe.2 (by simp [CellList.slots, CellItem.word, CellItem.ends])
    · exact Multiset.coe_eq_coe.2 (by
        simpa [CellList.slots, CellItem.word, CellItem.ends] using
          ((List.perm_append_singleton ..).cons _).trans (.swap ..))
  | exceptional hx =>
    obtain rfl | rfl := hx
    · rfl
    · exact Multiset.pair_comm ..
  | _ => simp [CellList.slots, CellItem.word, CellItem.ends, hw]

theorem ListedBy.coe_annulus (hC : C.ListedBy g) :
    (g.filterMap CellItem.annulusIndex : Multiset (Fin β.numClosed)) = C.annulus.join.toList := by
  cases hC with
  | freeAnnulus h hx | exceptional hx => obtain rfl | rfl := hx <;> rfl
  | _ => rfl

end Shape

namespace Sorting

variable (D : Sorting l)

/-- The slots of the open boundaries and of the ends of the nodes. -/
def slot : Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin D.nodes × Bool → ℕ :=
  Sum.elim D.slotIn (Sum.elim D.slotOut fun p => cond p.2 (D.edge p.1).1 (D.edge p.1).2)

/-- What is collected from the items of the list is collected from the discs and annuli, the nodes
and the marked boundaries. -/
theorem coe_flatMap {X : Type*} (f : CellItem L (Fin β.numClosed) (Fin α.numClosed)
      (Fin α.numOpen) (Fin β.numOpen) → List X) :
    (l.flatMap f : Multiset X) = ∑ k, ((D.items k).flatMap f : Multiset X) +
      ∑ i, (f (.edge (D.edge i).1 (D.edge i).2) : Multiset X) +
      ∑ o, (f (.openIn o (D.slotIn o)) : Multiset X) +
      ∑ o, (f (.openOut o (D.slotOut o)) : Multiset X) := by
  let F : Items α β →+ Multiset X := ⟨⟨fun m => m.bind fun a => (f a : Multiset X),
    Multiset.zero_bind _⟩, fun s t => Multiset.add_bind s t _⟩
  have := congrArg F D.eq_sum
  simp only [map_add, map_sum] at this
  simpa [F] using this

theorem mem_iff {x} : x ∈ l ↔ (∃ k, x ∈ D.items k) ∨ (∃ i, .edge (D.edge i).1 (D.edge i).2 = x) ∨
    (∃ o, .openIn o (D.slotIn o) = x) ∨ ∃ o, .openOut o (D.slotOut o) = x := by
  rw [← Multiset.mem_coe, D.eq_sum]
  simp [Multiset.mem_sum, or_assoc, eq_comm]

/-- The slots of the list are the special points and the ends of the edges that belong to one
component. -/
theorem coe_slots : (l.slots : Multiset ℕ) =
    ∑ k, ((D.items k).flatMap CellItem.ends : Multiset ℕ) +
      ∑ k, ((D.shape k).word.map Prod.fst : Multiset ℕ) := by
  have hs : l.slots = l.flatMap fun x => x.word.map Prod.fst := List.map_flatMap ..
  rw [hs, D.coe_flatMap, Finset.sum_congr rfl fun k _ => (congrArg _
    (List.map_flatMap ..).symm).trans (D.listedBy k).coe_slots, Finset.sum_add_distrib]
  simp only [CellItem.word, List.map_nil, Multiset.coe_nil, Finset.sum_const_zero, add_zero]

/-- **The special points** are the letters of the words. -/
theorem exists_equiv (h : l.IsNodal) :
    ∃ e : (Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin D.nodes × Bool) ≃
      Σ k, Fin (D.shape k).word.length,
        ∀ s, (D.shape (e s).1).word[((e s).2 : ℕ)].1 = D.slot s := by
  let f : (Σ k, Fin (D.shape k).word.length) → ℕ := fun q => (D.shape q.1).word[(q.2 : ℕ)].1
  have hw : Finset.univ.val.map f = ∑ k, ((D.shape k).word.map Prod.fst : Multiset ℕ) := by
    rw [← sum_singleton, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ => sum_getElem (D.shape k).word Prod.fst
  have hs : Finset.univ.val.map D.slot = ∑ k, ((D.shape k).word.map Prod.fst : Multiset ℕ) := by
    have := Multiset.coe_eq_coe.2 h.ends_perm
    rw [D.coe_slots, D.coe_flatMap, add_assoc, add_assoc] at this
    rw [← sum_singleton, ← add_left_cancel this]
    simp only [slot, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Sum.elim_inl,
      Sum.elim_inr, cond_true, cond_false]
    rw [← add_assoc, add_comm]
    rfl
  have hn := Multiset.nodup_of_le (Multiset.le_add_left _ _)
    (D.coe_slots ▸ Multiset.coe_nodup.2 h.nodup_slots)
  have hf : Function.Injective f := Fintype.nodup_map_univ_iff_injective.1 (hw ▸ hn)
  have hg : Function.Injective D.slot := Fintype.nodup_map_univ_iff_injective.1 (hs ▸ hn)
  have hr : range D.slot = range f := by
    ext x
    simpa using congrArg (x ∈ ·) (hs.trans hw.symm)
  exact ⟨(Equiv.ofInjective _ hg).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective f hf).symm),
    fun s => Equiv.apply_ofInjective_symm hf _⟩

/-- Each closed boundary belongs to one annulus. -/
theorem existsUnique_annulus (h : l.IsNodal) (o : Fin β.numClosed) :
    ∃! k, (D.shape k).annulus = some (some o) := by
  have hi : (List.finRange β.numClosed : Multiset (Fin β.numClosed)) =
      ∑ k, ((D.shape k).annulus.join.toList : Multiset (Fin β.numClosed)) := by
    rw [← Finset.sum_congr rfl fun k _ => (D.listedBy k).coe_annulus,
      ← Multiset.coe_eq_coe.2 h.annulus_perm]
    simp only [List.filterMap_eq_flatMap_toList]
    rw [D.coe_flatMap]
    simp [CellItem.annulusIndex]
  have hk (k) : o ∈ ((D.shape k).annulus.join.toList : Multiset (Fin β.numClosed)) ↔
      (D.shape k).annulus = some (some o) := by
    simp [Option.join_eq_some_iff]
  obtain ⟨k, -, hk'⟩ := Multiset.mem_sum.1 (hi ▸ Multiset.mem_coe.2 (List.mem_finRange o))
  refine ⟨k, (hk k).1 hk', fun k' h' => by_contra fun hne => ?_⟩
  have hn := hi ▸ Multiset.coe_nodup.2 (List.nodup_finRange β.numClosed)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Multiset.nodup_add] at hn
  exact Multiset.disjoint_left.1 hn.2.2 hk'
    (Multiset.mem_sum.2 ⟨k', by simpa using hne, (hk k').2 h'⟩)

end Sorting

end FurtherNotions.SurfaceStrata
