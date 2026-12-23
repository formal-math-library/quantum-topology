/-
The universal invariant of bottom tangles is an invariant of framed tangles.
-/
import Canon.Lemmas.Hopf.FramedMoves.Moves
import Canon.Lemmas.Hopf.FramedMoves.Scan
import Canon.Lemmas.Hopf.UniversalInvariantOne

/-!
# The universal invariant under framed Turaev moves

The universal invariant `Hopf.universalInvariant` of a bottom tangle for a ribbon Hopf algebra is
computed from a diagram.  Here it is found to be the value that is read from the diagram in the
sense of `Supplements.FramedMoves.readWord`, and therefore diagrams of the same framed tangle have
the same universal invariant.

The framed Turaev moves are those of `Published3.UnorientedFramedTangle`.  Both diagrams of a move
have to be sliced: the move that removes a row of vertical strands could otherwise remove a row with
a wrong number of strands.

## Main results

* `Supplements.FramedMoves.universalInvariant_eq_of_isFramedStep`: the universal invariant does
  not change under a framed Turaev move.
* `Supplements.FramedMoves.universalInvariant_eq_of_framedSetoid`: diagrams of the same framed
  tangle have the same universal invariant.
* `Supplements.FramedMoves.isBottomTangle_iff_of_isFramedStep`: a framed Turaev move turns
  diagrams of bottom tangles into diagrams of bottom tangles.
-/

open HopfAlgebra Hopf TensorProduct Diagram Diagram.Sliced
open Published3 Published3.Links.BeadProduct Published3.Links.BeadDecoration UnorientedSlicedTangle

namespace Supplements.FramedMoves

open Arcs

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {g : A} {φ : ℕ × ℕ → A × A}
  {w : List (List Elementary)} {n : ℕ} {s : Arcs A} {R : A ⊗[k] A} {v : A}

/-! ### The value at the lower end of a bottom tangle -/

variable (k) in
/-- The value of a system of arcs above the lower end of a diagram with `2 * n` ends: if its arcs
are those of an `n`-component bottom tangle, the tensor of the products along them, each followed
from its right to its left end, and `0` otherwise. -/
noncomputable def bottomValue (n : ℕ) (s : Arcs A) : PiTensorProduct k fun _ : Fin n => A :=
  if ∀ i < n, s.mate (2 * i + 1) = 2 * i then
    PiTensorProduct.tprod k fun i : Fin n => s.word (2 * i + 1) else 0

/-- The value is linear in the product along every arc. -/
theorem isLinear_bottomValue (hg : IsPivotalElem k g) (n : ℕ) :
    IsLinear k g (2 * n) (bottomValue (A := A) k n) := by
  intro s hs p hp
  by_cases h : ∀ i < n, s.mate (2 * i + 1) = 2 * i
  · have key : ∀ i : Fin n, ∃ L : A →ₗ[k] PiTensorProduct k fun _ : Fin n => A, ∀ y,
        bottomValue k n (s.put k g (2 * i + 1) y) = L y := by
      intro i
      refine ⟨(PiTensorProduct.tprod k).toLinearMap (fun i : Fin n => s.word (2 * i + 1)) i,
        fun y => (if_pos h).trans (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_))⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact if_pos rfl
      · have h1 : (2 * j.val + 1 : ℕ) ≠ 2 * i + 1 := fun h2 => hj (Fin.ext (by omega))
        have h3 : (2 * j.val + 1 : ℕ) ≠ s.mate (2 * i + 1) := by
          rw [h i i.isLt]
          omega
        rw [Function.update_of_ne hj]
        exact (if_neg h1).trans (if_neg h3)
    obtain ⟨i, rfl | rfl⟩ : ∃ i, p = 2 * i ∨ p = 2 * i + 1 := ⟨p / 2, by omega⟩
    · obtain ⟨L, hL⟩ := key ⟨i, by omega⟩
      refine ⟨L ∘ₗ antipode k ∘ₗ LinearMap.mulRight k g, fun y => ?_⟩
      have h1 : s.mate (2 * i) = 2 * i + 1 := by
        conv_lhs => rw [← h i (by omega), hs.mate_mate]
      rw [put_mate hg hs, h1]
      exact hL _
    · exact key ⟨i, by omega⟩
  · exact ⟨0, fun y => if_neg h⟩

/-- Above the upper end of a diagram without upper ends there is a system of arcs. -/
theorem exists_valid_zero (hg : IsPivotalElem k g) : ∃ s : Arcs A, Valid k g 0 s := by
  refine ⟨⟨fun a => if a % 2 = 0 then a + 1 else a - 1,
    fun a => if a % 2 = 0 then antipode k g else 1⟩, fun a => ?_, fun a => ?_, fun a ha => ?_,
    fun a => ?_⟩
  · dsimp only
    split_ifs <;> omega
  · dsimp only
    split_ifs <;> omega
  · omega
  · dsimp only
    split_ifs
    · omega
    · rw [hg.antipode_mul_cancel, antipode_one]
    · rw [one_mul]
    · omega

/-! ### Pure tensors at the crossings -/

/-- The arcs found by the scan are followed by the strands of the diagram. -/
theorem orbit_of_tracesAll {b : ℕ} (hw : IsSliced w b 0) (h : TracesAll k w g φ s (scan w))
    {x : ℕ} (hx : x < b) :
    (orbit w (w.length - 1, false, x)).getLast?.map (exit w) =
        some (w.length - 1, false, s.mate x) ∧
      s.word x = ((code w (orbit w (w.length - 1, false, x))).map
        (value k g (antipode k g) φ)).prod := by
  obtain ⟨hok, hinv⟩ := chainInv_scan w b hw
  obtain ⟨c, hc, rfl | rfl⟩ := mem_arcEnds.1 ((hok.2.1 x).2 hx)
  · obtain ⟨⟨h1, h2⟩, -⟩ := hinv.orbit_arc hw hc
    obtain ⟨⟨h3, h4⟩, -⟩ := h c hc
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩
  · obtain ⟨-, h1, h2⟩ := hinv.orbit_arc hw hc
    obtain ⟨-, h3, h4⟩ := h c hc
    rw [h1, h2]
    exact ⟨congrArg (fun y => some (w.length - 1, false, y)) h3.symm, h4⟩

/-- A diagram without closed components is one of a bottom tangle exactly if its arcs join the ends
`2 * i` and `2 * i + 1`. -/
theorem isBottomTangle_iff_of_tracesAll (hw : IsSliced w (2 * n) 0) (hloop : (scan w).2.1 = [])
    (hs : Valid k g (2 * n) s) (h : TracesAll k w g φ s (scan w)) :
    IsBottomTangle w n ↔ ∀ i < n, s.mate (2 * i + 1) = 2 * i := by
  constructor
  · intro hT i hi
    have h1 := (hT.2.1 i hi).symm.trans (orbit_of_tracesAll hw h (x := 2 * i) (by omega)).1
    have h2 : s.mate (2 * i) = 2 * i + 1 := by simpa using h1.symm
    rw [← h2, hs.mate_mate]
  · intro hm
    have hm' : ∀ i < n, s.mate (2 * i) = 2 * i + 1 := fun i hi => by
      conv_lhs => rw [← hm i hi, hs.mate_mate]
    refine ⟨hw, fun i hi => ?_, ?_⟩
    · rw [← hm' i hi]
      exact (orbit_of_tracesAll hw h (by omega)).1
    -- the arcs are numbered by the pairs of ends, and together they run through all pieces
    obtain ⟨hok, hinv⟩ := chainInv_scan w (2 * n) hw
    have hlt : ∀ c ∈ (scan w).1, c.1 < 2 * n := fun c hc =>
      (hok.2.1 _).1 (mem_arcEnds.2 ⟨c, hc, Or.inl rfl⟩)
    have hperm : ((scan w).1.map fun c => c.1 / 2).Perm (List.range n) := by
      rw [List.perm_ext_iff_of_nodup _ List.nodup_range]
      · intro j
        rw [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨c, hc, rfl⟩
          have := hlt c hc
          omega
        · intro hj
          obtain ⟨c, hc, h1 | h1⟩ := mem_arcEnds.1 ((hok.2.1 (2 * j)).2 (by omega))
          · exact ⟨c, hc, by omega⟩
          · have h2 : s.mate c.2.1 = c.1 := (h c hc).2.1
            rw [h1, hm' j hj] at h2
            exact ⟨c, hc, by omega⟩
      · refine List.Nodup.map_on (fun c hc c' hc' hcc => ?_) (nodup_of_nodup_arcEnds hok.1)
        refine eq_of_nodup_arcEnds hok.1 hc hc' (x := c'.1) ?_ (Or.inl rfl)
        have h1 : s.mate c.1 = c.2.1 := (h c hc).1.1
        have h2 := hlt c hc
        have h3 := hm (c.1 / 2) (by omega)
        have h4 := hm' (c.1 / 2) (by omega)
        rcases Nat.mod_two_eq_zero_or_one c.1 with h5 | h5
        · rw [show 2 * (c.1 / 2) = c.1 by omega, h1] at h4
          omega
        · rw [show 2 * (c.1 / 2) + 1 = c.1 by omega, h1] at h3
          omega
    have hcount : ((scan w).1.map fun c => c.2.2.1.length).sum = numStrands w := by
      have h1 : scanCount (scan w) = numStrands w := by
        rw [hinv.2.2.2.2, List.take_length]
        simp
      rw [← h1, scanCount, hloop]
      simp
    rw [← hcount, ← (hperm.map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    have h1 : s.mate c.1 = c.2.1 := (h c hc).1.1
    have h2 := hlt c hc
    have h3 := hm (c.1 / 2) (by omega)
    obtain ⟨⟨h4, -⟩, h5, -⟩ := hinv.orbit_arc hw hc
    simp only [Function.comp_apply, bottomPath]
    rcases Nat.mod_two_eq_zero_or_one c.1 with h6 | h6
    · rw [show 2 * (c.1 / 2) = c.1 by omega, h4, List.length_map]
    · rw [show 2 * (c.1 / 2) + 1 = c.1 by omega, h1] at h3
      rw [← h3, h5, List.length_map]
      exact (hinv.2.2.1 c hc).symm

/-- When every crossing carries a pure tensor, the value read from a diagram of a bottom tangle is
the tensor of the products of the elements on its components. -/
theorem readWord_tmul (hg : IsPivotalElem k g) (hw : IsSliced w (2 * n) 0) (hs : Valid k g 0 s) :
    readWord g 0 (markWord (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) 0 w) (bottomValue k n) s =
      if IsBottomTangle w n then PiTensorProduct.tprod k fun i : Fin n =>
        ((code w (orbit w (w.length - 1, false, 2 * i.val + 1))).map
          (value k g (antipode k g) φ)).prod
      else 0 := by
  obtain ⟨hok, hinv⟩ := chainInv_scan w (2 * n) hw
  rcases exists_tracesAll_scanFrom (φ := φ) hg (List.drop_zero (l := w)) hw scanOK_nil hs
    (fun c hc => absurd hc List.not_mem_nil) (isLinear_bottomValue hg n) with
    ⟨h1, h2⟩ | ⟨s', h1, h2, h3, h4⟩
  · rw [h2, if_neg fun hT => h1 ?_]
    obtain ⟨-, -, -, h3, -⟩ := hT.exists_pathOK_of_scan hok hinv
    exact h3
  · have h5 := isBottomTangle_iff_of_tracesAll hw h3 h1 h2
    rw [h4, bottomValue]
    by_cases hT : IsBottomTangle w n
    · rw [if_pos hT, if_pos (h5.1 hT)]
      exact congrArg _ (funext fun i => (orbit_of_tracesAll hw h2 (by omega)).2)
    · rw [if_neg hT, if_neg fun h => hT (h5.2 h)]

/-! ### The crossings of a diagram -/

/-- The crossings of a word are finitely many. -/
theorem exists_finset_isCross (w : List (List Elementary)) :
    ∃ K : Finset (ℕ × ℕ), ∀ c, c ∈ K ↔ ∃ e : Elementary, e.isCross = true ∧
      (w[c.1]?.bind fun t => t[c.2]?) = some e := by
  classical
  refine ⟨(Finset.range w.length ×ˢ Finset.range (w.map List.length).sum).filter fun c =>
    ∃ e : Elementary, e.isCross = true ∧ (w[c.1]?.bind fun t => t[c.2]?) = some e, fun c => ?_⟩
  rw [Finset.mem_filter, and_iff_right_of_imp]
  rintro ⟨e, -, h⟩
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨h5, -⟩ := List.getElem?_eq_some_iff.1 h2
  have h6 := List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := List.length) (List.getElem_mem h3))
  rw [h4] at h6
  exact Finset.mem_product.2 ⟨Finset.mem_range.2 h3, Finset.mem_range.2 (by omega)⟩

/-- The components of a bottom tangle run through ends of pieces. -/
theorem isEnd_of_mem_orbit (hT : IsBottomTangle w n) (i : Fin n) {x : ℕ × Bool × ℕ}
    (hx : x ∈ orbit w (w.length - 1, false, 2 * i.val + 1)) : IsEnd w x := by
  obtain ⟨hok, hinv⟩ := chainInv_scan w (2 * n) hT.1
  obtain ⟨path, -, -, -, -, -, -, hpath, -⟩ := hT.exists_pathOK_of_scan hok hinv
  rw [((hpath i).1.orbit_eq hT.1 (hpath i).2).1] at hx
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hx
  obtain ⟨s₁, s₂, hrow, hpos, hloc, -⟩ := (hpath i).1.2.2.2 ev hev
  have h := isEnd_of_row hrow ev.1.2.1 hloc
  rwa [← hpos] at h

/-- Each crossing of a bottom tangle has one first and one second leg on the components. -/
theorem countP_isLeg_of_isCross (hT : IsBottomTangle w n) {c : ℕ × ℕ} {e : Elementary}
    (he : e.isCross = true) (hc : (w[c.1]?.bind fun t => t[c.2]?) = some e) (second : Bool) :
    (beadSlots (List.ofFn fun i : Fin n =>
      code w (orbit w (w.length - 1, false, 2 * i.val + 1)))).countP (isLeg c second) = 1 := by
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  have hrow : w[c.1]? = some (t.take c.2 ++ e :: t.drop (c.2 + 1)) := by
    rw [h1, ← h4, List.getElem_cons_drop, List.take_append_drop]
  have hbase : Hennings.closureBracket.IsBasePoints (closure w n)
      (List.ofFn fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) := by
    have h := Hennings.closureBracket.isBasePoints_closure hT
    rwa [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map] at h
  obtain ⟨hend, hone⟩ := countP_of_mem_orbit hbase fun i =>
    ((hbase.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)).orbit_closed hbase.1).2.2.2.2
  have h5 := countP_isLeg_eq_one hend hone
    ((closure_getElem?_of_lt w n (List.getElem?_eq_some_iff.1 hrow).1).trans hrow) he second
  rw [List.length_take, Nat.min_eq_left h3.le] at h5
  obtain ⟨q, j, inv, anti, h6⟩ := exists_slot h5
  exact ((countP_isLeg_of_isBottomTangle hT
    (List.mem_append_left _ (h6 ▸ List.getElem_mem q.isLt))).2 second).2

/-! ### The universal invariant -/

/-- **The universal invariant is the value read from the diagram.** -/
theorem readWord_eq_universalInvariant (hv : IsRibbonElement k R v) (hw : IsSliced w (2 * n) 0)
    (hs : Valid k (balancingElement k R v) 0 s) :
    readWord (balancingElement k R v) 0 (w.map (List.map (decorate k R))) (bottomValue k n) s =
      universalInvariant k R v w n := by
  have hg := hv.isPivotalElem_balancingElement
  obtain ⟨K, hK⟩ := exists_finset_isCross w
  -- the two-tensors at the crossings
  let Z (c : ℕ × ℕ) : A ⊗[k] A := if c ∈ K then if isNeg w c then Ring.inverse R else R else 0
  have hZ : ∀ c ∉ K, ∃ a b : A, Z c = a ⊗ₜ b := fun c hc =>
    ⟨0, 0, (if_neg hc).trans (TensorProduct.zero_tmul A 0).symm⟩
  have h1 : markWord Z 0 w = w.map (List.map (decorate k R)) := by
    refine markWord_eq_map 0 w fun j q e h => ?_
    rw [Nat.zero_add]
    cases e
    case crossPos =>
      have h2 : (j, q) ∈ K := (hK _).2 ⟨_, rfl, h⟩
      simp [mark, decorate, Z, h2, isNeg, h]
    case crossNeg =>
      have h2 : (j, q) ∈ K := (hK _).2 ⟨_, rfl, h⟩
      simp [mark, decorate, Z, h2, isNeg, h]
    all_goals rfl
  let F (Z : ℕ × ℕ → A ⊗[k] A) : PiTensorProduct k fun _ : Fin n => A :=
    readWord (balancingElement k R v) 0 (markWord Z 0 w) (bottomValue k n) s
  have hlin : ∀ c ∈ K, ∀ Z, ∃ L : A ⊗[k] A →ₗ[k] PiTensorProduct k fun _ : Fin n => A, ∀ z,
      F (Function.update Z c z) = L z := fun c hc Z => by
    obtain ⟨e, he, h⟩ := (hK c).1 hc
    obtain ⟨L, hL⟩ := isLinearFamily_markWord hg he Z 0 h hw (isLinear_bottomValue hg n) s hs
    rw [Nat.zero_add] at hL
    exact ⟨L, hL⟩
  rw [← h1]
  by_cases hT : IsBottomTangle w n
  · have h2 : tangleBeads w n = List.ofFn fun i : Fin n =>
        code w (orbit w (w.length - 1, false, 2 * i.val + 1)) := by
      rw [tangleBeads, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
      rfl
    have hmem : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈
        beadSlots (List.ofFn fun i : Fin n =>
          code w (orbit w (w.length - 1, false, 2 * i.val + 1))) →
        c ∈ K ∧ inv = isNeg w c := fun i c second inv anti h => by
      obtain ⟨j, s₁, s₂, e, hrow, he, rfl, hinv⟩ := exists_row_of_mem_beadSlots
        (fun i x hx => isEnd_of_mem_orbit hT i hx) h
      exact ⟨(hK _).2 ⟨e, he, by simp [hrow]⟩, hinv⟩
    have hcount : ∀ c ∈ K, ∀ second, (beadSlots (List.ofFn fun i : Fin n =>
        code w (orbit w (w.length - 1, false, 2 * i.val + 1)))).countP (isLeg c second) = 1 :=
      fun c hc => by
        obtain ⟨e, he, h⟩ := (hK c).1 hc
        exact countP_isLeg_of_isCross hT he h
    rw [universalInvariant_of_isBottomTangle R v hT, h2,
      beadProduct_eq_total R _ n _ Z fun i c second inv anti h => by
        rw [(hmem i c second inv anti h).2]
        exact if_pos (hmem i c second inv anti h).1]
    refine eq_of_pure (F := F) (F' := fun Z => total n Z _ _ _) K hlin
      (fun c hc Z => exists_total_update_eq n Z _ _ (hcount c hc)) (fun φ => ?_) Z hZ
    refine (readWord_tmul hg hw hs).trans ((if_pos hT).trans ?_)
    rw [hv.ringInverse_balancingElement]
    exact (total_tmul _ _ φ _ fun i c second inv anti h =>
      hcount c (hmem i c second inv anti h).1).symm
  · rw [universalInvariant_of_not_isBottomTangle R v hT]
    refine eq_of_pure (F := F) (F' := fun _ => (0 : PiTensorProduct k fun _ : Fin n => A)) K hlin
      (fun _ _ _ => ⟨0, fun _ => rfl⟩) (fun φ => ?_) Z hZ
    exact (readWord_tmul hg hw hs).trans (if_neg hT)

/-- **The universal invariant does not change under a framed Turaev move.** -/
theorem universalInvariant_eq_of_isFramedStep (hv : IsRibbonElement k R v)
    {w w' : List (List Elementary)} (h : IsFramedStep w w') (hw : IsSliced w (2 * n) 0)
    (hw' : IsSliced w' (2 * n) 0) :
    universalInvariant k R v w n = universalInvariant k R v w' n := by
  have hg := hv.isPivotalElem_balancingElement
  obtain ⟨s, hs⟩ := exists_valid_zero hg
  rw [← readWord_eq_universalInvariant hv hw hs, ← readWord_eq_universalInvariant hv hw' hs]
  exact readWord_eq_of_isFramedStep hv h hw (isLinear_bottomValue hg n) hs

/-- **Diagrams of the same framed tangle have the same universal invariant.** -/
theorem universalInvariant_eq_of_framedSetoid (hv : IsRibbonElement k R v)
    {D E : UnorientedSlicedTangle (2 * n) 0} (h : (framedSetoid (2 * n) 0).r D E) :
    universalInvariant k R v D.1 n = universalInvariant k R v E.1 n := by
  induction h with
  | rel D E h => exact universalInvariant_eq_of_isFramedStep hv h D.2 E.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A framed Turaev move turns diagrams of bottom tangles into diagrams of bottom tangles.**  This
is seen from the universal invariant for the ring of integers, which is `1` for bottom tangles. -/
theorem isBottomTangle_iff_of_isFramedStep {w w' : List (List Elementary)} (h : IsFramedStep w w')
    (hw : IsSliced w (2 * n) 0) (hw' : IsSliced w' (2 * n) 0) :
    IsBottomTangle w n ↔ IsBottomTangle w' n := by
  have hv : IsRibbonElement ℤ (1 : ℤ ⊗[ℤ] ℤ) 1 :=
    isRibbonElement_one_iff.2 { isUniversalRMatrix_one_iff.2 fun x => Coalgebra.comm_comul ℤ x with
      flip_mul := by rw [comm_one, one_mul] }
  have h1 := universalInvariant_eq_of_isFramedStep hv h hw hw'
  have h2 : (1 : PiTensorProduct ℤ fun _ : Fin n => ℤ) ≠ 0 := fun h2 => by
    have h3 := piTensorForm_one (k := ℤ) (A := ℤ) fun _ : Fin n => LinearMap.id
    rw [h2, map_zero] at h3
    simp at h3
  by_cases hT : IsBottomTangle w n <;> by_cases hT' : IsBottomTangle w' n
  · exact iff_of_true hT hT'
  · rw [universalInvariant_one_one hT, universalInvariant_of_not_isBottomTangle _ _ hT'] at h1
    exact absurd h1 h2
  · rw [universalInvariant_one_one hT', universalInvariant_of_not_isBottomTangle _ _ hT] at h1
    exact absurd h1.symm h2
  · exact iff_of_false hT hT'

end Supplements.FramedMoves
