/-
Colourings on the way from the straight strands to the turnbacks of an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCount
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip

/-!
# From the straight strands to the turnbacks, on colourings

The step from the straight strands to the square, the two steps down at the crossings and the step
that takes the circle out join a colouring `v` of the straight strands to one `g` of the
turnbacks, with a pigment `e` for the circle.  Then the two strands of `v` have one pigment `a`,
`e` takes every other pigment, `g` does not depend on `e`, and `g` and `e` determine `v`.

* `GlFoam.DrawnDiagram.IsAntiBigon.straight_square`: the square where one goes straight on at a
  crossing.
* `GlFoam.DrawnDiagram.CircleTrace`: such colourings.
* `GlFoam.DrawnDiagram.IsAntiBigon.trace_unique`: `g` does not depend on `e`.
* `GlFoam.DrawnDiagram.IsAntiBigon.exists_trace_pigment`: the pigments `e` that occur.
* `GlFoam.DrawnDiagram.IsAntiBigon.trace_injective`: `g` and `e` determine `v`.
-/

namespace GlFoam

open LinkPoly.FoamEvaluation

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ}

/-- A colouring `v` below the square, one `g` below the circle and the pigment `e` of the circle,
joined by steps down at the two crossings. -/
def CircleTrace {r₁ r r₀ : D.State} {n m : ℕ} [NeZero n] [NeZero m] {P : Fin n → ℝ × ℝ}
    {Q : Fin m → ℝ × ℝ} {Γ W : PlaneWeb} {left left' : Bool}
    (hs : IsCycleStep Γ (D.resolution r₁) 2 P left)
    (h0 : IsCycleStep W (D.resolution r₀) 1 Q left') (κ₁ : D.Piece → Finset (Fin N))
    (κ : D.Piece → Finset (Fin N)) (v : Fin Γ.numEdges → Finset (Fin N))
    (g : Fin W.numEdges → Finset (Fin N)) (e : Fin N) : Prop :=
  ∃ (c : Colouring N hs.foam) (y : Colouring N h0.foam) (p q : Fin N),
    (hs.slab 1).bottomPigments c = v ∧ (h0.slab 1).bottomPigments y = g ∧
      y.1 h0.membraneFacet = {e} ∧ D.pieceColour r₁ ((hs.slab 1).topPigments c) = κ₁ ∧
      D.IsPieceColouring (D.pieceThickness r) κ ∧
      D.IsPigmentChange p (D.pieceThickness r₁) (D.pieceThickness r) κ₁ κ ∧
      D.IsPigmentChange q (D.pieceThickness r) (D.pieceThickness r₀) κ
        (D.pieceColour r₀ ((h0.slab 1).topPigments y))

/-- The pieces of a thick bigon that are not round the smoothed one are in the squares. -/
theorem mem_smoothed_of_mem_thick {A B : Fin D.numCrossings} {l : Bool} {x : D.Piece}
    (hx : x ∈ D.bigonPieces l true A B) :
    x ∈ D.bigonPieces l false A B ∨
      ∃ c i, (c = A ∨ c = B) ∧ i ∈ ([2, 3, 4, 5] : List (Fin 8)) ∧ x = .inr (c, i) := by
  have inner : ∀ l, ∀ i ∈ bigonInner l true, i ∈ ([2, 3, 4, 5] : List (Fin 8)) := by decide
  simp only [bigonPieces, bigonSide, List.mem_append, List.mem_cons, List.mem_map] at hx
  rcases hx with (h | h | h | ⟨i, hi, rfl⟩) | (h | h | h | ⟨i, hi, rfl⟩)
  all_goals first
    | exact .inr ⟨_, i, .inl rfl, inner l i hi, rfl⟩
    | exact .inr ⟨_, i, .inr rfl, inner l i hi, rfl⟩
    | (left; simp only [bigonPieces, bigonSide, List.mem_append, List.mem_cons]; tauto)

namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l : Bool} (h : D.IsAntiBigon A B l)
include h

section Descent

variable (hD : ∀ e, D.colour e = 1) {r₁ r r₀ : D.State} (hA : (r₁ A : ℕ) = 1)
  (hB : (r₁ B : ℕ) = 1) (hneB : ∀ d, d ≠ B → r d = r₁ d) (hB' : (r B : ℕ) = 0)
  (hneA : ∀ d, d ≠ A → r₀ d = r d) (hA' : (r₀ A : ℕ) = 0)
  {Γ W : PlaneWeb} {left left' : Bool}
  (hs : IsCycleStep Γ (D.resolution r₁) 2 (D.bigonLoop l true A B) left)
  (h0 : IsCycleStep W (D.resolution r₀) 1 (D.bigonLoop l false A B) left')

omit h in
/-- The rungs of the thick bigon and of the smoothed one. -/
theorem rung_descent (hD : ∀ e, D.colour e = 1) (hA : (r₁ A : ℕ) = 1) (hB : (r₁ B : ℕ) = 1)
    (hA' : (r₀ A : ℕ) = 0) (hB₀ : (r₀ B : ℕ) = 0) :
    (D.rung r₁ A = 1 ∧ D.rung r₁ B = 1) ∧ D.rung r₀ A = 0 ∧ D.rung r₀ B = 0 := by
  simp [rung, leftColour, rightColour, hD, hA, hB, hA', hB₀]

include hneA hB' in
/-- The other crossing stays smoothed. -/
theorem smoothed_other : (r₀ B : ℕ) = 0 := by
  rw [hneA B h.ne.symm]
  exact hB'

include hD hA hB hs in
open Classical in
/-- **The square where one goes straight on.**  The membrane has the pigment of the strands outside
and that of the sides. -/
theorem straight_square (c : Colouring N hs.foam)
    (hst : D.IsStraightAt B (D.pieceColour r₁ ((hs.slab 1).topPigments c))) :
    let κ := D.pieceColour r₁ ((hs.slab 1).topPigments c)
    ∃ a e, a ≠ e ∧ c.1 hs.membraneFacet = {a, e} ∧ κ (.inr (A, bigonEntry !l)) = {a} ∧
      κ (.inr (A, bigonExit !l)) = {a} ∧ κ (.inr (B, bigonEntry !l)) = {a} ∧
      κ (.inr (A, bigonEntry l)) = {e} ∧ κ (.inr (B, bigonEntry l)) = {e} ∧
      c.squareWeight ^ 2 = (∏ j ∈ ({a, e} : Finset (Fin N))ᶜ,
        diagonal ℤ a j / diagonal ℤ e j) ^ 2 := by
  intro κ
  have hrA : D.rung r₁ A = 1 := by simp [rung, leftColour, rightColour, hD, hA]
  have hrB : D.rung r₁ B = 1 := by simp [rung, leftColour, rightColour, hD, hB]
  obtain ⟨a, b, eAa, eBb, eBa, eAb, mA, mB, -, -, -, hsame⟩ :=
    h.thick_colouring hD hrA hrB hs 1 c
  have hκ : D.IsPieceColouring (D.pieceThickness r₁) κ :=
    isPieceColouring_of_isColouring ((hs.slab 1).isColouring_topPigments c)
  obtain ⟨d₁, d₂, -, -, u₁, u₂⟩ := hκ.disjoint (c := B)
    (by simp [pieceThickness_crossing hD hB])
  have hpass : κ (.inr (B, bigonEntry !l)) = κ (.inr (B, bigonExit !l)) := by
    cases l
    · show κ (.inr (B, 0)) = κ (.inr (B, 7))
      rw [← Finset.union_sdiff_cancel_right d₁, ← u₁, u₂, show κ (.inr (B, 1)) = _ from hst,
        Finset.union_sdiff_cancel_left d₂]
    · exact hst
  rw [show κ (.inr (B, bigonEntry !l)) = {b} from eBa,
    show κ (.inr (B, bigonExit !l)) = {a} from eBb, Finset.singleton_inj] at hpass
  subst hpass
  obtain ⟨e, hea, hS, hw⟩ := hsame rfl
  have inner : ∀ x, (x : Fin D.numCrossings) = A ∨ x = B → (r₁ x : ℕ) = 1 →
      c.1 hs.membraneFacet = κ (.inr (x, 2)) → κ (.inr (x, bigonEntry !l)) = {b} →
      κ (.inr (x, bigonEntry l)) = {e} := by
    intro x _ hx m hout
    obtain ⟨d, -, -, -, u, -⟩ := hκ.disjoint (c := x) (by simp [pieceThickness_crossing hD hx])
    have key : ({b, e} : Finset (Fin N)) \ {b} = {e} := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun h' => hea (h.symm.trans h')⟩⟩
    rw [hS, u] at m
    rw [← key, m, ← hout]
    cases l
    · exact (Finset.union_sdiff_cancel_left d).symm
    · exact (Finset.union_sdiff_cancel_right d).symm
  exact ⟨b, e, hea.symm, hS, eAa, eAb, eBa, inner A (.inl rfl) hA mA eAa,
    inner B (.inr rfl) hB mB eBa, hw⟩

include hD hA hB hneB hB' hneA hA' hs h0

omit h hs h0 hneA hA' hA hneB in
/-- Under a step down at the crossing `B` one goes straight on there. -/
theorem straightAt_of_change {p : Fin N} {γ : Fin (D.resolution r₁).numEdges → Finset (Fin N)}
    {κ : D.Piece → Finset (Fin N)} (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hch : D.IsPigmentChange p (D.pieceThickness r₁) (D.pieceThickness r) (D.pieceColour r₁ γ) κ) :
    D.IsStraightAt B (D.pieceColour r₁ γ) := by
  have e1 := hch.eq_of_eq (x := .inr (B, 1))
    (by simp [pieceThickness_crossing hD hB, pieceThickness_smooth hD hB'])
  have e6 := hch.eq_of_eq (x := .inr (B, 6))
    (by simp [pieceThickness_crossing hD hB, pieceThickness_smooth hD hB'])
  show D.pieceColour r₁ γ _ = D.pieceColour r₁ γ _
  rw [← e1, ← e6]
  exact (hκ.straight (c := B) (by simp [pieceThickness_smooth hD hB'])
    (by simp [pieceThickness_smooth hD hB'])).1

omit h hs h0 hA hB hB' hA' in
/-- The pieces outside the squares keep their pigments on the way down. -/
theorem eq_of_descent {p q : Fin N} {κ₁ κ κ₀ : D.Piece → Finset (Fin N)}
    (h₁ : D.IsPigmentChange p (D.pieceThickness r₁) (D.pieceThickness r) κ₁ κ)
    (h₂ : D.IsPigmentChange q (D.pieceThickness r) (D.pieceThickness r₀) κ κ₀) {x : D.Piece}
    (hx : ∀ c i, (c = A ∨ c = B) → i ∈ ([2, 3, 4, 5] : List (Fin 8)) → x ≠ .inr (c, i)) :
    κ₀ x = κ₁ x := by
  have hlocal : ∀ {s s' : D.State} {c : Fin D.numCrossings}, (c = A ∨ c = B) →
      (∀ d, d ≠ c → s' d = s d) → D.pieceThickness s' x = D.pieceThickness s x := by
    intro s s' c hc hne
    by_contra hn
    obtain ⟨i, rfl⟩ := D.exists_inr_of_thickness_ne hne hn
    refine hx c i hc ?_ rfl
    revert hn
    fin_cases i <;> simp [pieceThickness, ladderLabel, leftColour, rightColour, hD]
  rw [h₂.eq_of_eq (hlocal (.inl rfl) hneA), h₁.eq_of_eq (hlocal (.inr rfl) hneB)]

/-- The pigment of the circle is that of the sides in the square. -/
theorem trace_sides {v : Fin Γ.numEdges → Finset (Fin N)} {g : Fin W.numEdges → Finset (Fin N)}
    {e : Fin N} {κ₁ κ : D.Piece → Finset (Fin N)} (t : CircleTrace (r := r) hs h0 κ₁ κ v g e) :
    ∃ a, a ≠ e ∧ κ₁ (.inr (A, bigonEntry !l)) = {a} ∧ κ₁ (.inr (A, bigonExit !l)) = {a} ∧
      κ₁ (.inr (A, bigonEntry l)) = {e} ∧ κ₁ (.inr (B, bigonEntry l)) = {e} ∧
      κ₁ (.inr (B, bigonEntry !l)) = {a} := by
  obtain ⟨c, y, p, q, -, -, hy, rfl, hκ, h₁, h₂⟩ := t
  obtain ⟨a, e', hae, -, w₁, w₂, w₃, w₄, w₅, -⟩ := h.straight_square hD hA hB hs c
    (straightAt_of_change hD hB hB' hκ h₁)
  obtain ⟨e'', he'', hall, -⟩ := h.smoothed_colouring hD
    (rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)).2.1
    (rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)).2.2 h0 1 y
  obtain rfl : e = e'' := Finset.singleton_injective (hy.symm.trans he'')
  have outer : ∀ c i, (c = A ∨ c = B) → i ∈ ([2, 3, 4, 5] : List (Fin 8)) →
      (.inr (A, bigonEntry l) : D.Piece) ≠ .inr (c, i) := by
    intro c i _ hi hh
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective hh)
    revert hi
    cases l <;> simp [bigonEntry]
  have := hall (.inr (A, bigonEntry l)) (by simp [bigonPieces, bigonSide])
  rw [eq_of_descent hD hneB hneA h₁ h₂ outer, w₄, Finset.singleton_inj] at this
  subst this
  exact ⟨a, hae, w₁, w₂, w₄, w₅, w₃⟩

/-- **The turnbacks do not see the pigment of the circle.** -/
theorem trace_unique {v : Fin Γ.numEdges → Finset (Fin N)}
    {g g' : Fin W.numEdges → Finset (Fin N)} {e e' : Fin N}
    {κ₁ κ κ₁' κ' : D.Piece → Finset (Fin N)} (t : CircleTrace (r := r) hs h0 κ₁ κ v g e)
    (t' : CircleTrace (r := r) hs h0 κ₁' κ' v g' e') : g = g' := by
  classical
  obtain ⟨c, y, p, q, hcv, hyg, hy, rfl, -, h₁, h₂⟩ := t
  obtain ⟨c', y', p', q', hcv', hyg', hy', rfl, -, h₁', h₂'⟩ := t'
  obtain ⟨⟨hrA, hrB⟩, hrA', hrB'⟩ := rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)
  -- off the circle the colourings agree
  have outside : ∀ x, x ∉ D.bigonPieces l false A B →
      (∀ c i, (c = A ∨ c = B) → i ∈ ([2, 3, 4, 5] : List (Fin 8)) → x ≠ .inr (c, i)) →
      D.pieceColour r₀ ((h0.slab 1).topPigments y) x =
        D.pieceColour r₀ ((h0.slab 1).topPigments y') x := by
    intro x hx hx'
    rw [eq_of_descent hD hneB hneA h₁ h₂ hx', eq_of_descent hD hneB hneA h₁' h₂' hx']
    by_cases hz : D.pieceThickness r₁ x = 0
    · rw [D.pieceColour_of_absent _ hz, D.pieceColour_of_absent _ hz]
    have hx₁ : x ∉ D.bigonPieces l true A B := fun hm => by
      rcases mem_smoothed_of_mem_thick hm with hm | ⟨d, i, hd, hi, rfl⟩
      exacts [hx hm, hx' d i hd hi rfl]
    ext i
    have k := h.pigmentFlow_outside (thick := true) hD hrA hrB hs 1 c hz hx₁ i
    have k' := h.pigmentFlow_outside (thick := true) hD hrA hrB hs 1 c' hz hx₁ i
    rw [hcv] at k
    rw [hcv', k] at k'
    split_ifs at k' <;> simp_all
  have hκ₀ := isPieceColouring_of_isColouring ((h0.slab 1).isColouring_topPigments y)
  have hκ₀' := isPieceColouring_of_isColouring ((h0.slab 1).isColouring_topPigments y')
  have all : ∀ x, x ∉ D.bigonPieces l false A B →
      D.pieceColour r₀ ((h0.slab 1).topPigments y) x =
        D.pieceColour r₀ ((h0.slab 1).topPigments y') x := by
    intro x hx
    by_cases hloc : ∀ c i, (c = A ∨ c = B) → i ∈ ([2, 3, 4, 5] : List (Fin 8)) → x ≠ .inr (c, i)
    · exact outside x hx hloc
    simp only [not_forall, ne_eq, not_not] at hloc
    obtain ⟨d, i, hd, hi, rfl⟩ := hloc
    have hd0 : (r₀ d : ℕ) = 0 := by
      rcases hd with rfl | rfl
      exacts [hA', h.smoothed_other hB' hneA]
    have h4 : D.pieceThickness r₀ (.inr (d, 4)) = 0 := by simp [pieceThickness_smooth hD hd0]
    have h5 : D.pieceThickness r₀ (.inr (d, 5)) = 0 := by simp [pieceThickness_smooth hD hd0]
    obtain ⟨-, -, u2, u3⟩ := hκ₀.straight (c := d) h4 h5
    obtain ⟨-, -, u2', u3'⟩ := hκ₀'.straight (c := d) h4 h5
    have entry : ∀ j : Fin 8, j = bigonEntry !l → D.pieceColour r₀ ((h0.slab 1).topPigments y)
        (.inr (d, j)) = D.pieceColour r₀ ((h0.slab 1).topPigments y') (.inr (d, j)) := by
      rintro j rfl
      refine outside _ (h.outer_not_mem d) fun c i _ hi hh => ?_
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective hh)
      revert hi
      cases l <;> simp [bigonEntry]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · cases l with
      | false => rw [u2, u2']; exact entry 0 rfl
      | true => exact absurd (by
          rcases hd with rfl | rfl <;> simp [bigonPieces, bigonSide, bigonInner]) hx
    · cases l with
      | false => exact absurd (by
          rcases hd with rfl | rfl <;> simp [bigonPieces, bigonSide, bigonInner]) hx
      | true => rw [u3, u3']; exact entry 1 rfl
    · rw [hκ₀.eq_empty h4, hκ₀'.eq_empty h4]
    · rw [hκ₀.eq_empty h5, hκ₀'.eq_empty h5]
  obtain ⟨e₁, he₁, hall, -⟩ := h.smoothed_colouring hD hrA' hrB' h0 1 y
  obtain ⟨e₁', he₁', hall', -⟩ := h.smoothed_colouring hD hrA' hrB' h0 1 y'
  set L := D.bigonPieces l false A B with hL
  have hget : Function.Injective L.get :=
    List.nodup_iff_injective_get.1 (List.Nodup.of_map _ (h.nodup_tails false))
  have turns : ∀ u w, polygonTurns (D.bigonLoop l false A B) u w =
      ∑ x, if x ∈ L then D.pieceSign x u w else 0 := by
    intro u w
    rw [← Fintype.sum_of_injective L.get hget (fun j => D.pieceSign (L.get j) u w) _
      (fun x hx => if_neg fun hm => hx (List.mem_iff_get.1 hm))
      fun j => (if_pos (List.get_mem L j)).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.bigonLoop_succ]
    rfl
  have flow : ∀ (y : Colouring N h0.foam) (e₁ : Fin N), y.1 h0.membraneFacet = {e₁} →
      (∀ x ∈ L, D.pieceColour r₀ ((h0.slab 1).topPigments y) x = {e₁}) → ∀ i u w,
      W.pigmentFlow ((h0.slab 1).bottomPigments y) i u w = ∑ x, if x ∈ L then 0 else
        (if i ∈ D.pieceColour r₀ ((h0.slab 1).topPigments y) x then (1 : ℤ) else 0) *
          D.pieceSign x u w := by
    intro y e₁ he₁ hall i u w
    have k := h0.isPigmentStep 1 y i u w
    rw [he₁, turns, pigmentFlow_pieces] at k
    rw [eq_sub_of_add_eq k.symm]
    by_cases hi : i ∈ ({e₁} : Finset (Fin N))
    · rw [if_pos hi, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ L
      · rw [if_pos hx, if_pos hx, hall x hx, if_pos hi, one_mul, sub_self]
      · rw [if_neg hx, if_neg hx, sub_zero]
    · rw [if_neg hi, sub_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ L
      · rw [if_pos hx, hall x hx, if_neg hi, zero_mul]
      · rw [if_neg hx]
  rw [← hyg, ← hyg']
  funext k
  ext i
  have eflow := (flow y e₁ he₁ hall i (W.tail k) (W.head k)).trans
    ((Finset.sum_congr rfl fun x _ => by
      by_cases hx : x ∈ L
      · rw [if_pos hx, if_pos hx]
      · rw [if_neg hx, if_neg hx, all x hx]).trans
      (flow y' e₁' he₁' hall' i (W.tail k) (W.head k)).symm)
  rw [W.pigmentFlow_eq, W.pigmentFlow_eq] at eflow
  split_ifs at eflow <;> simp_all

/-- **The pigments of the circle** that occur over `v` are all but that of its strands. -/
theorem exists_trace_pigment {v : Fin Γ.numEdges → Finset (Fin N)}
    {g : Fin W.numEdges → Finset (Fin N)} {e : Fin N} {κ₁ κ : D.Piece → Finset (Fin N)}
    (t : CircleTrace (r := r) hs h0 κ₁ κ v g e) :
    ∃ a, κ₁ (.inr (A, bigonEntry !l)) = {a} ∧ ∀ e',
      e' ≠ a ↔ ∃ κ₁' κ', CircleTrace (r := r) hs h0 κ₁' κ' v g e' := by
  classical
  obtain ⟨a, hae, w₁, w₂, -, -, -⟩ := h.trace_sides hD hA hB hneB hB' hneA hA' hs h0 t
  obtain ⟨⟨hrA, hrB⟩, hrA', hrB'⟩ := rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)
  obtain ⟨c, y, p, q, hcv, -, -, hc₁, -, -, -⟩ := id t
  obtain ⟨a₀, b₀, fixed, mk⟩ := h.exists_thick_of_bottom hD hrA hrB hs 1
    (hcv ▸ (hs.slab 1).isColouring_bottomPigments c)
  have ha₀ := (fixed c hcv).1
  have hb₀ := (fixed c hcv).2
  rw [hc₁, w₁, Finset.singleton_inj] at ha₀
  rw [hc₁, w₂, Finset.singleton_inj] at hb₀
  obtain rfl : a = a₀ := ha₀
  obtain rfl : a = b₀ := hb₀
  refine ⟨a, w₁, fun e' => ⟨fun he' => ?_, fun ⟨κ₁', κ', t'⟩ => ?_⟩⟩
  · obtain ⟨c', hb', hS'⟩ := mk {a, e'} (Finset.card_pair he'.symm) (by simp) (by simp)
    set κ₁' := D.pieceColour r₁ ((hs.slab 1).topPigments c') with hκ₁'
    have hκ₁ : D.IsPieceColouring (D.pieceThickness r₁) κ₁' :=
      isPieceColouring_of_isColouring ((hs.slab 1).isColouring_topPigments c')
    obtain ⟨a', b', k₁, k₂, k₃, k₄, -, -, -, -, -, -⟩ := h.thick_colouring hD hrA hrB hs 1 c'
    have ka := (fixed c' hb').1
    rw [k₁, Finset.singleton_inj] at ka
    have kb := (fixed c' hb').2
    rw [k₄, Finset.singleton_inj] at kb
    subst a'
    subst b'
    have hstB : D.IsStraightAt B κ₁' := by
      cases l
      · obtain ⟨d₁, d₂, -, -, u₁, u₂⟩ := hκ₁.disjoint (c := B)
          (by simp [pieceThickness_crossing hD hB])
        show κ₁' (.inr (B, 1)) = κ₁' (.inr (B, 6))
        rw [← Finset.union_sdiff_cancel_left d₁, ← u₁, u₂,
          show κ₁' (.inr (B, 0)) = κ₁' (.inr (B, 7)) from k₃.trans k₂.symm,
          Finset.union_sdiff_cancel_right d₂]
      · exact k₃.trans k₂.symm
    obtain ⟨p', κ', hκ', hp'⟩ := exists_smoothen hD hneB hB hB' hκ₁ hstB
    have hrA₁ : (r A : ℕ) = 1 := by
      rw [hneB A h.ne]
      exact hA
    have hstA : D.IsStraightAt A κ' :=
      straight_of_digon hD (x := A) (y := B) hrA₁ hκ' hB' h.arc_negative h.arc_positive
    obtain ⟨q', κ₀', hκ₀', hq'⟩ := exists_smoothen hD hneA hrA₁ hA' hκ' hstA
    obtain ⟨y', hy'⟩ := h.exists_smoothed_of_top hD hrA' hrB' h0 1
      (γ' := fun k => κ₀' (D.pieceAt r₀ k))
      ((D.isColouring_pieces_iff hκ₀'.card).2 hκ₀'.flow)
    obtain ⟨e'', he'', -, -⟩ := h.smoothed_colouring hD hrA' hrB' h0 1 y'
    have t' : CircleTrace (r := r) hs h0 κ₁' κ' v ((h0.slab 1).bottomPigments y') e'' :=
      ⟨c', y', p', q', hb', rfl, he'', rfl, hκ', hp', by
        rw [hy', D.pieceColour_comp hκ₀'.card]
        exact hq'⟩
    obtain ⟨a', -, -, -, k₅, -, -⟩ := h.trace_sides hD hA hB hneB hB' hneA hA' hs h0 t'
    obtain ⟨a'', e₂, -, hS₂, m₁, -, -, m₄, -, -⟩ := h.straight_square hD hA hB hs c' hstB
    rw [Finset.singleton_injective (m₁.symm.trans k₁),
      Finset.singleton_injective (m₄.symm.trans k₅)] at hS₂
    obtain rfl : e'' = e' := by
      have := (hS'.symm.trans hS₂).symm ▸ (show e' ∈ ({a, e'} : Finset (Fin N)) by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact ((this.resolve_left he').symm)
    rw [← h.trace_unique hD hA hB hneB hB' hneA hA' hs h0 t' t]
    exact ⟨κ₁', κ', t'⟩
  · obtain ⟨a', hne, k₁, -, -, -, -⟩ := h.trace_sides hD hA hB hneB hB' hneA hA' hs h0 t'
    obtain ⟨c', -, -, -, hcv', -, -, hc₁', -, -, -⟩ := t'
    have ka := (fixed c' hcv').1
    rw [hc₁', k₁, Finset.singleton_inj] at ka
    exact ka ▸ hne.symm

/-- **The turnbacks and the pigment of the circle know the straight strands.** -/
theorem trace_injective {v v' : Fin Γ.numEdges → Finset (Fin N)}
    {g : Fin W.numEdges → Finset (Fin N)} {e : Fin N} {κ₁ κ κ₁' κ' : D.Piece → Finset (Fin N)}
    (t : CircleTrace (r := r) hs h0 κ₁ κ v g e)
    (t' : CircleTrace (r := r) hs h0 κ₁' κ' v' g e) : v = v' ∧ κ₁ = κ₁' ∧ κ = κ' := by
  obtain ⟨c, y, p, q, rfl, hyg, hy, rfl, hκ, h₁, h₂⟩ := t
  obtain ⟨c', y', p', q', rfl, hyg', hy', rfl, hκ', h₁', h₂'⟩ := t'
  obtain ⟨hκ₁, hκ₁'⟩ := And.intro
    (isPieceColouring_of_isColouring ((hs.slab 1).isColouring_topPigments c))
    (isPieceColouring_of_isColouring ((hs.slab 1).isColouring_topPigments c'))
  obtain rfl : y = y' := h0.colouring_eq_of_bottom 1 (hyg.trans hyg'.symm) (hy.trans hy'.symm)
  have hκ₀ := isPieceColouring_of_isColouring ((h0.slab 1).isColouring_topPigments y)
  have hrA₁ : (r A : ℕ) = 1 := by
    rw [hneB A h.ne]
    exact hA
  obtain rfl : κ = κ' := h₂.symm.eq_of_one_zero hκ₀ h₂'.symm (x := .inr (A, 3))
    (by simp [pieceThickness_smooth hD hA']) (by simp [pieceThickness_crossing hD hrA₁])
  have etop : D.pieceColour r₁ ((hs.slab 1).topPigments c) =
      D.pieceColour r₁ ((hs.slab 1).topPigments c') :=
    h₁.symm.eq_of_one_zero hκ h₁'.symm (x := .inr (B, 3))
      (by simp [pieceThickness_smooth hD hB']) (by simp [pieceThickness_crossing hD hB])
  refine ⟨?_, etop, rfl⟩
  obtain ⟨hrA, hrB⟩ := (rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)).1
  obtain ⟨-, -, -, -, -, -, m, -, -, -, -, -⟩ := h.thick_colouring hD hrA hrB hs 1 c
  obtain ⟨-, -, -, -, -, -, m', -, -, -, -, -⟩ := h.thick_colouring hD hrA hrB hs 1 c'
  rw [← etop] at m'
  exact exchanged_colouring_unique (hs.isPigmentStep 1 c).rev
    (by rw [m.trans m'.symm, D.pieceColour_injective etop]
        exact (hs.isPigmentStep 1 c').rev)

end Descent

end IsAntiBigon

end DrawnDiagram

end GlFoam
