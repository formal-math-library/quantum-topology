/-
Colourings of the cycle steps round an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelColours

/-!
# Colourings of the steps round an antiparallel bigon

A step of thickness two to the resolution with both crossings of an antiparallel bigon thick has
the pigments of the two thick edges as its membrane.  The strand outside the bigon that comes in
at one crossing and the one that goes out at the other have the same pigment; the square of the
number of a colouring is one if these two pigments differ.  A step of thickness one to the
resolution with both smoothed has the pigment of the circle as its membrane.  Both are stated for
any such step, so for the web pulled straight as well as for the lowered one.

* `GlFoam.DrawnDiagram.IsAntiBigon.exists_corners`: the two thick edges among the sides.
* `GlFoam.DrawnDiagram.IsAntiBigon.thick_colouring`: the colourings over thick edges.
* `GlFoam.DrawnDiagram.IsAntiBigon.exists_thick_of_bottom`,
  `GlFoam.DrawnDiagram.IsAntiBigon.exists_thick_of_top`: which there are.
* `GlFoam.DrawnDiagram.IsAntiBigon.smoothed_colouring`: the colourings over smoothed crossings.
* `GlFoam.DrawnDiagram.IsAntiBigon.exists_smoothed_of_bottom`,
  `GlFoam.DrawnDiagram.IsAntiBigon.exists_smoothed_of_top`: which there are.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {r : D.State}

/-- The pigments on the pieces of a coloured resolution. -/
theorem isPieceColouring_of_isColouring {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ : (D.resolution r).IsColouring γ) :
    D.IsPieceColouring (D.pieceThickness r) (D.pieceColour r γ) := by
  classical
  refine ⟨D.card_pieceColour hγ.1,
    (D.isColouring_pieces_iff (g := D.pieceColour r γ) (D.card_pieceColour hγ.1)).1 ?_⟩
  exact Eq.mpr (congrArg (D.resolution r).IsColouring
    (funext fun e => D.pieceColour_pieceAt γ e)) hγ

/-- The pieces at the ends of the middle piece of a bigon. -/
theorem middle_table : ∀ l : Bool, ∀ i ∈ bigonExit l :: bigonEntry l :: bigonInner l true,
    (ladderSource i = ladderTarget 2 → i = bif l then 7 else 5) ∧
      (ladderTarget i = ladderSource 2 → i = bif l then 0 else 4) ∧
      ladderLabel 1 1 1 i = if i = 2 then 2 else 1 := by
  decide

/-- The pieces of a smoothed bigon at a crossing are thin. -/
theorem smoothed_table : ∀ l : Bool, ∀ i ∈ bigonExit l :: bigonEntry l :: bigonInner l false,
    ladderLabel 1 1 0 i = 1 := by
  decide

namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l thick : Bool} (h : D.IsAntiBigon A B l)
include h

/-- The end of a side is the head of its piece. -/
theorem bigonLoop_succ (k : Fin (D.bigonPieces l thick A B).length) :
    D.bigonLoop l thick A B (k + 1) = D.pieceHead ((D.bigonPieces l thick A B).get k) :=
  ((h.isPath_pieces thick).head_get k).symm

section Values

variable (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = bif thick then 1 else 0)
  (hB : D.rung r B = bif thick then 1 else 0)
include hD hA hB

/-- The flow along a side is the thickness of its piece. -/
theorem netFlow_bigonLoop (k : Fin (D.bigonPieces l thick A B).length) :
    (D.resolution r).netFlow (D.bigonLoop l thick A B k) (D.bigonLoop l thick A B (k + 1)) =
      D.pieceThickness r ((D.bigonPieces l thick A B).get k) := by
  obtain ⟨e, he⟩ := D.exists_pieceAt (h.thickness_get hD hA hB k)
  rw [h.bigonLoop_succ k, bigonLoop, ← he]
  exact PlaneWeb.netFlow_eq (Δ := D.resolution r) (e := e) rfl rfl

/-- The flow of a pigment along a side is that of its piece. -/
theorem pigmentFlow_bigonLoop (γ : Fin (D.resolution r).numEdges → Finset (Fin N))
    (k : Fin (D.bigonPieces l thick A B).length) (i : Fin N) :
    (D.resolution r).pigmentFlow γ i (D.bigonLoop l thick A B k)
        (D.bigonLoop l thick A B (k + 1)) =
      if i ∈ D.pieceColour r γ ((D.bigonPieces l thick A B).get k) then 1 else 0 := by
  obtain ⟨e, he⟩ := D.exists_pieceAt (h.thickness_get hD hA hB k)
  rw [h.bigonLoop_succ k, bigonLoop, ← he, D.pieceColour_pieceAt γ e]
  exact PlaneWeb.pigmentFlow_eq _ γ i e

end Values

/-- The pieces next to the middle one at a crossing. -/
theorem get_next {k : Fin (D.bigonPieces l true A B).length} {c : Fin D.numCrossings}
    (hk : (D.bigonPieces l true A B).get k = .inr (c, 2)) :
    (D.bigonPieces l true A B).get (k + 1) = .inr (c, bif l then 7 else 5) ∧
      (D.bigonPieces l true A B).get (k - 1) = .inr (c, bif l then 0 else 4) := by
  constructor
  · have e := (h.isPath_pieces true).head_get k
    rw [hk] at e
    rcases mem_pieces (thick := true) (List.get_mem (D.bigonPieces l true A B) (k + 1)) with
      ⟨f, hf, -⟩ | ⟨d, i, hf, -, hi⟩ <;> rw [hf] at e ⊢
    · exact absurd e (D.inner_ne_end c (k := ladderTarget 2) (by decide) f).1
    · obtain ⟨rfl, hi'⟩ := D.inner_inj (by decide : (4 : Fin 8) ≤ ladderTarget 2) e
      rw [(middle_table l i hi).1 hi'.symm]
  · have e := (h.isPath_pieces true).head_get (k - 1)
    rw [sub_add_cancel, hk] at e
    rcases mem_pieces (thick := true) (List.get_mem (D.bigonPieces l true A B) (k - 1)) with
      ⟨f, hf, -⟩ | ⟨d, i, hf, -, hi⟩ <;> rw [hf] at e ⊢
    · exact absurd e.symm (D.inner_ne_end c (k := ladderSource 2) (by decide) f).2
    · obtain ⟨rfl, hi'⟩ := D.inner_inj (by decide : (4 : Fin 8) ≤ ladderSource 2) e.symm
      rw [(middle_table l i hi).2.1 hi'.symm]

/-- **The thick edges among the sides.** -/
theorem exists_corners (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 1) (hB : D.rung r B = 1) :
    ∃ u v, (D.bigonPieces l true A B).get u = .inr (A, 2) ∧
      (D.bigonPieces l true A B).get v = .inr (B, 2) ∧ u ≠ v ∧ u + 1 ≠ v ∧ v + 1 ≠ u ∧
      ∀ k, (D.resolution r).netFlow (D.bigonLoop l true A B k) (D.bigonLoop l true A B (k + 1)) =
        if k = u ∨ k = v then 2 else 1 := by
  have hmem : ∀ c, c = A ∨ c = B → (.inr (c, 2) : D.Piece) ∈ D.bigonPieces l true A B := by
    rintro c (rfl | rfl) <;> cases l <;> simp [bigonPieces, bigonSide, bigonInner]
  obtain ⟨u, hu⟩ := List.mem_iff_get.1 (hmem A (.inl rfl))
  obtain ⟨v, hv⟩ := List.mem_iff_get.1 (hmem B (.inr rfl))
  have huv : u ≠ v := fun e => by
    rw [e, hv] at hu
    exact h.ne (Prod.ext_iff.1 (Sum.inr_injective hu)).1.symm
  refine ⟨u, v, hu, hv, huv, fun e => ?_, fun e => ?_, fun k => ?_⟩
  · have := (h.get_next hu).1
    rw [e, hv] at this
    exact h.ne (Prod.ext_iff.1 (Sum.inr_injective this)).1.symm
  · have := (h.get_next hv).1
    rw [e, hu] at this
    exact h.ne (Prod.ext_iff.1 (Sum.inr_injective this)).1
  rw [h.netFlow_bigonLoop (thick := true) hD hA hB k]
  have hinj : Function.Injective (D.bigonPieces l true A B).get :=
    List.nodup_iff_injective_get.1 (List.Nodup.of_map _ (h.nodup_tails true))
  rcases mem_pieces (thick := true) (List.get_mem (D.bigonPieces l true A B) k) with
    ⟨e, hk, he⟩ | ⟨c, i, hk, hc, hi⟩
  · rw [hk, if_neg]
    · simp [pieceThickness, he, hD]
    · rintro (rfl | rfl)
      exacts [Sum.inl_ne_inr (hk.symm.trans hu), Sum.inl_ne_inr (hk.symm.trans hv)]
  · have hr : D.rung r c = 1 := by rcases hc with rfl | rfl <;> assumption
    have hiff : k = u ∨ k = v ↔ i = 2 := by
      constructor
      · rintro (rfl | rfl)
        exacts [(Prod.ext_iff.1 (Sum.inr_injective (hk.symm.trans hu))).2,
          (Prod.ext_iff.1 (Sum.inr_injective (hk.symm.trans hv))).2]
      · rintro rfl
        rcases hc with rfl | rfl
        exacts [.inl (hinj (hk.trans hu.symm)), .inr (hinj (hk.trans hv.symm))]
    rw [hk, if_congr hiff rfl rfl]
    simp only [pieceThickness, Sum.elim_inr, leftColour, rightColour, hD, hr,
      (middle_table l i hi).2.2]
    split_ifs <;> rfl

section Thick

variable (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 1) (hB : D.rung r B = 1)
  {Γ : PlaneWeb} {left : Bool}
  (hs : IsCycleStep Γ (D.resolution r) 2 (D.bigonLoop l true A B) left)
  (Q : MvPolynomial.symmetricSubalgebra (Fin 2) ℤ)
include hD hA hB

open Classical in
/-- **The pigments outside.**  If the first web has one pigment `a` backwards on the side before
the middle piece at a crossing and `b` after it, the strand outside comes in with `a` and goes out
with `b` there, and the middle piece has the pigments of the membrane. -/
theorem outer_pigments (c : Colouring N hs.foam) {k : Fin (D.bigonPieces l true A B).length}
    {x : Fin D.numCrossings} (hx : x = A ∨ x = B)
    (hk : (D.bigonPieces l true A B).get k = .inr (x, 2)) {a b : Fin N}
    (ha : ∀ i, Γ.pigmentFlow ((hs.slab Q).bottomPigments c) i (D.bigonLoop l true A B (k - 1))
      (D.bigonLoop l true A B k) = -if i = a then 1 else 0)
    (hb : ∀ i, Γ.pigmentFlow ((hs.slab Q).bottomPigments c) i (D.bigonLoop l true A B (k + 1))
      (D.bigonLoop l true A B (k + 1 + 1)) = -if i = b then 1 else 0) :
    let κ := D.pieceColour r ((hs.slab Q).topPigments c)
    c.1 hs.membraneFacet = κ (.inr (x, 2)) ∧ κ (.inr (x, bigonEntry !l)) = {a} ∧
      κ (.inr (x, bigonExit !l)) = {b} := by
  intro κ
  have hr : D.rung r x = 1 := by rcases hx with rfl | rfl <;> assumption
  have hγ := (hs.slab Q).isColouring_topPigments c
  have hκ : D.IsPieceColouring (D.pieceThickness r) κ := isPieceColouring_of_isColouring hγ
  have hside : ∀ j i, (if i ∈ κ ((D.bigonPieces l true A B).get j) then (1 : ℤ) else 0) =
      Γ.pigmentFlow ((hs.slab Q).bottomPigments c) i (D.bigonLoop l true A B j)
        (D.bigonLoop l true A B (j + 1)) + if i ∈ c.1 hs.membraneFacet then 1 else 0 :=
    fun j i => (h.pigmentFlow_bigonLoop (thick := true) hD hA hB _ j i).symm.trans
      (hs.pigmentFlow_side Q c i j)
  have hmid : c.1 hs.membraneFacet = κ (.inr (x, 2)) := by
    ext i
    have e := hside k i
    rw [hk, pigmentFlow_eq_zero_of_netFlow ((hs.slab Q).isColouring_bottomPigments c) (by
      have e := hs.netFlow_side k
      rw [h.netFlow_bigonLoop (thick := true) hD hA hB k, hk] at e
      simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hr] at e
      omega) i, zero_add] at e
    split_ifs at e <;> simp_all
  have h3 : D.pieceThickness r (.inr (x, 3)) = 0 := by
    simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hr]
  obtain ⟨-, -, h4, h5, -, -⟩ := hκ.disjoint h3
  obtain ⟨hnext, hprev⟩ := h.get_next hk
  have ind : ∀ {p q : Prop} [Decidable p] [Decidable q],
      (if p then (1 : ℤ) else 0) = (if q then 1 else 0) → (p ↔ q) := by
    intro p q _ _ e
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at e ⊢
  refine ⟨hmid, Finset.ext fun i => ?_, Finset.ext fun i => ?_⟩
  · have e := hside (k - 1) i
    rw [sub_add_cancel, ha, hprev, hmid] at e
    obtain ⟨c₁, -, -, -⟩ := hκ.crossing x i
    refine ind (p := i ∈ κ (.inr (x, bigonEntry !l))) (q := i ∈ ({a} : Finset (Fin N))) ?_
    simp only [Finset.mem_singleton]
    cases l <;> simp only [cond_true, cond_false, bigonEntry, Bool.not_false, Bool.not_true,
      h4] at e c₁ ⊢ <;> linarith
  · have e := hside (k + 1) i
    rw [hb, hnext, hmid] at e
    obtain ⟨-, -, c₃, -⟩ := hκ.crossing x i
    refine ind (p := i ∈ κ (.inr (x, bigonExit !l))) (q := i ∈ ({b} : Finset (Fin N))) ?_
    simp only [Finset.mem_singleton]
    cases l <;> simp only [cond_true, cond_false, bigonExit, Bool.not_false, Bool.not_true,
      h5] at e c₃ ⊢ <;> linarith

open Classical in
/-- **Colourings over thick edges.**  The two middle pieces have the pigments of the membrane, the
outside strand that comes in at each crossing has the pigment of the one that goes out at the
other, and if these differ the square of the number is one, otherwise a quotient of products over
the other pigments. -/
theorem thick_colouring (c : Colouring N hs.foam) :
    let κ := D.pieceColour r ((hs.slab Q).topPigments c)
    ∃ a b, κ (.inr (A, bigonEntry !l)) = {a} ∧ κ (.inr (B, bigonExit !l)) = {a} ∧
      κ (.inr (B, bigonEntry !l)) = {b} ∧ κ (.inr (A, bigonExit !l)) = {b} ∧
      c.1 hs.membraneFacet = κ (.inr (A, 2)) ∧ c.1 hs.membraneFacet = κ (.inr (B, 2)) ∧
      a ∈ c.1 hs.membraneFacet ∧ b ∈ c.1 hs.membraneFacet ∧
      (a ≠ b → c.1 hs.membraneFacet = {a, b} ∧ c.squareWeight ^ 2 = 1) ∧
      (a = b → ∃ e, e ≠ a ∧ c.1 hs.membraneFacet = {a, e} ∧ c.squareWeight ^ 2 =
        (∏ j ∈ ({a, e} : Finset (Fin N))ᶜ, LinkPoly.FoamEvaluation.diagonal ℤ a j /
          LinkPoly.FoamEvaluation.diagonal ℤ e j) ^ 2) := by
  intro κ
  by_contra hG
  obtain ⟨u, v, hu, hv, huv, hu1, hv1, hflow⟩ := h.exists_corners hD hA hB
  obtain ⟨a, b, ha, hb, hvb, hva, -⟩ :=
    hs.exists_runs hflow rfl huv hu1 hv1 ((hs.slab Q).isColouring_bottomPigments c)
  obtain ⟨m₁, p₁, q₁⟩ := h.outer_pigments hD hA hB hs Q c (.inl rfl) hu ha hb
  obtain ⟨m₂, p₂, q₂⟩ := h.outer_pigments hD hA hB hs Q c (.inr rfl) hv hvb hva
  obtain ⟨h₁, h₂⟩ := hs.mem_membrane_of_runs Q hflow rfl c ha hb
  exact hG ⟨a, b, p₁, q₂, p₂, q₁, m₁, m₂, h₁, h₂,
    hs.squareWeight_sq_of_runs Q hflow rfl huv hu1 hv1 c ha hb⟩

/-- **Colourings from the web pulled straight.**  Its colouring fixes the two pigments outside,
and every membrane that has them gives a colouring. -/
theorem exists_thick_of_bottom {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) :
    ∃ a b : Fin N,
      (∀ c : Colouring N hs.foam, (hs.slab Q).bottomPigments c = γ →
        D.pieceColour r ((hs.slab Q).topPigments c) (.inr (A, bigonEntry !l)) = {a} ∧
        D.pieceColour r ((hs.slab Q).topPigments c) (.inr (A, bigonExit !l)) = {b}) ∧
      ∀ S : Finset (Fin N), S.card = 2 → a ∈ S → b ∈ S → ∃ c : Colouring N hs.foam,
        (hs.slab Q).bottomPigments c = γ ∧ c.1 hs.membraneFacet = S := by
  obtain ⟨u, v, hu, hv, huv, hu1, hv1, hflow⟩ := h.exists_corners hD hA hB
  obtain ⟨a, b, ha, hb, -, -, hab⟩ := hs.exists_runs hflow rfl huv hu1 hv1 hγ
  refine ⟨a, b, fun c hc => ?_, fun S hS => hs.exists_colouring_of_runs Q hflow rfl hγ hab hS⟩
  subst hc
  exact (h.outer_pigments hD hA hB hs Q c (.inl rfl) hu ha hb).2

/-- Colourings of the resolution with the same pigments on both thick edges come from the step. -/
theorem exists_thick_of_top {γ' : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ' : (D.resolution r).IsColouring γ')
    (heq : D.pieceColour r γ' (.inr (A, 2)) = D.pieceColour r γ' (.inr (B, 2))) :
    ∃ c : Colouring N hs.foam, (hs.slab Q).topPigments c = γ' := by
  classical
  obtain ⟨u, v, hu, hv, huv, hu1, hv1, hflow⟩ := h.exists_corners hD hA hB
  refine hs.exists_colouring_of_equal_sides Q hflow rfl huv hu1 hv1 hγ' fun i => ?_
  rw [h.pigmentFlow_bigonLoop (thick := true) hD hA hB,
    h.pigmentFlow_bigonLoop (thick := true) hD hA hB, hu, hv, heq]

end Thick

section Smoothed

variable (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 0) (hB : D.rung r B = 0)
  {Γ : PlaneWeb} {left : Bool}
  (hs : IsCycleStep Γ (D.resolution r) 1 (D.bigonLoop l false A B) left)
  (Q : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
include hD hA hB

/-- The circle is thin. -/
theorem netFlow_circle (k : Fin (D.bigonPieces l false A B).length) :
    (D.resolution r).netFlow (D.bigonLoop l false A B k) (D.bigonLoop l false A B (k + 1)) = 1 := by
  rw [h.netFlow_bigonLoop (thick := false) hD hA hB k]
  rcases mem_pieces (thick := false) (List.get_mem (D.bigonPieces l false A B) k) with
    ⟨e, hk, he⟩ | ⟨c, i, hk, hc, hi⟩ <;> rw [hk]
  · simp [pieceThickness, he, hD]
  · have hr : D.rung r c = 0 := by rcases hc with rfl | rfl <;> assumption
    simp [pieceThickness, leftColour, rightColour, hD, hr, smoothed_table l i hi]

open Classical in
/-- **Colourings over smoothed crossings.**  The circle has the pigment of the membrane. -/
theorem smoothed_colouring (c : Colouring N hs.foam) :
    ∃ a, c.1 hs.membraneFacet = {a} ∧
      (∀ x ∈ D.bigonPieces l false A B,
        D.pieceColour r ((hs.slab Q).topPigments c) x = {a}) ∧
      c.squareWeight ^ 2 =
        ((∏ j ∈ ({a} : Finset (Fin N))ᶜ, LinkPoly.FoamEvaluation.diagonal ℤ a j)⁻¹) ^ 2 := by
  obtain ⟨a, ha, hflow, hw⟩ :=
    hs.squareWeight_sq_of_plain Q (h.netFlow_circle hD hA hB) rfl c
  refine ⟨a, ha, fun x hx => ?_, hw⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hx
  ext i
  have e := hflow k i
  rw [h.pigmentFlow_bigonLoop (thick := false) hD hA hB] at e
  rw [Finset.mem_singleton]
  split_ifs at e <;> simp_all

/-- Every pigment for the circle gives a colouring. -/
theorem exists_smoothed_of_bottom {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (a : Fin N) :
    ∃ c : Colouring N hs.foam,
      (hs.slab Q).bottomPigments c = γ ∧ c.1 hs.membraneFacet = {a} :=
  hs.exists_colouring_of_plain Q (h.netFlow_circle hD hA hB) rfl hγ a

/-- Every colouring of the resolution comes from the step. -/
theorem exists_smoothed_of_top {γ' : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ' : (D.resolution r).IsColouring γ') :
    ∃ c : Colouring N hs.foam, (hs.slab Q).topPigments c = γ' :=
  hs.exists_colouring_of_plain_top Q (h.netFlow_circle hD hA hB) rfl hγ'

end Smoothed

end IsAntiBigon

end DrawnDiagram

end GlFoam
