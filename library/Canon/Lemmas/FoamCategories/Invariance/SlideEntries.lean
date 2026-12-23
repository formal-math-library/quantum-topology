/-
The maps of a half slide between the idempotents of the divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.SlideCells

/-!
# The maps of a half slide as cut diagrams

The crossing of a column and, at the first column, the thick crossing are the crossing of the
first two strands between the idempotents of the divided powers
(`FoamCat.SlideData.mapOp_cross`, `FoamCat.SlideData.mapOp_low_zero`), and a differential is the
cup of the column between them (`FoamCat.SlideData.diff_eq_cut`); at the first column the
idempotents pass the crossing (`FoamCat.SlideData.idem_lowL_mul_cross`).

## Main results

* `FoamCat.SlideData.mapOp_cross`, `FoamCat.SlideData.mapOp_low_zero`,
  `FoamCat.SlideData.diff_eq_cut`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

noncomputable section

namespace FoamCat

section Corner

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {a b : k} {P X T : ℕ → A}
  {n p : ℕ}

/-- The corner of the crossing of a column is the crossing between the two idempotents. -/
theorem IsLinearMarked.cornerMap_crossAB (h : IsLinearMarked a b P X T n) (hn : p + 2 ≤ n) :
    cornerMap X T 2 p 2 p (MarkedColumn.crossAB P X T p) =
      kIdem P X T 0 2 p * (P 0 * T 0) * kIdem P X T 1 2 p := by
  have hL : Commute (T 0) (nilLong (fun c => T (2 + c)) p) :=
    h.commute_block (cross_mem_blockRing (X := X) (le_refl 0) (show 0 + 1 < 2 by omega))
      (nilLong_shift_mem 2 p) le_rfl (by omega)
  have hS : Commute (T 0) (nilStair (fun c => X (2 + c)) p) :=
    h.commute_block (cross_mem_blockRing (X := X) (le_refl 0) (show 0 + 1 < 2 by omega))
      (nilStair_shift_mem 2 p) le_rfl (by omega)
  have hB : ∀ j, j ≤ 1 → Commute (P j) (nilLong (fun c => T (2 + c)) p *
      nilStair (fun c => X (2 + c)) p) := fun j hj =>
    (h.commute_idem (nilLong_shift_mem 2 p) (by omega) (by omega) (by omega)).mul_right
      (h.commute_idem (nilStair_shift_mem 2 p) (by omega) (by omega) (by omega))
  have hz : P 0 * T 0 = T 0 * P 1 := h.cross_idem_lo 0 (by omega)
  have hPL : Commute (P 0) (nilLong (fun c => T (2 + c)) p) :=
    h.commute_idem (nilLong_shift_mem 2 p) (by omega) (by omega) (by omega)
  have h1 := (h.isNilHeckeAt (j := 0) (lo := 2) (N := p) (by omega) (by omega)
    (by omega)).long_mul_stair_mul_long (m := p) le_rfl
  -- both sides are the crossing, then the idempotent of the block
  set L := nilLong (fun c => T (2 + c)) p with hLdef
  set S := nilStair (fun c => X (2 + c)) p with hSdef
  have hmid : P 0 * (L * S * L) = P 0 * L := by
    have h1' : P 0 * L * S * L = P 0 * L := by simpa [mul_assoc] using h1
    simpa only [mul_assoc] using h1'
  have hl : cornerMap X T 2 p 2 p (MarkedColumn.crossAB P X T p) = P 0 * T 0 * (L * S) := by
    rw [cornerMap, MarkedColumn.crossAB, MarkedColumn.idA, KLRAlgebra.blockIdem]
    calc L * (P 0 * (S * L) * T 0) * S
        = P 0 * (L * S * L) * (T 0 * S) := by
          simp only [← mul_assoc, ← hPL.eq]
      _ = P 0 * T 0 * (L * S) := by
          rw [hmid, mul_assoc, ← mul_assoc L (T 0), ← hL.eq]
          simp only [mul_assoc]
  have hr : kIdem P X T 0 2 p * (P 0 * T 0) * kIdem P X T 1 2 p = P 0 * T 0 * (L * S) := by
    rw [kIdem, kIdem, ← hLdef, ← hSdef]
    calc P 0 * (L * S) * (P 0 * T 0) * (P 1 * (L * S))
        = P 0 * (L * S) * (P 0 * (T 0 * P 1)) * (L * S) := by simp only [mul_assoc]
      _ = P 0 * P 0 * P 0 * (L * S) * T 0 * (L * S) := by
          rw [← hz, mul_assoc (P 0) (L * S), ← mul_assoc (L * S) (P 0), ← (hB 0 (by omega)).eq,
            mul_assoc (P 0) (L * S), ← mul_assoc (L * S) (P 0), ← (hB 0 (by omega)).eq]
          simp only [mul_assoc]
      _ = P 0 * T 0 * (L * S * (L * S)) := by
          rw [h.idem 0 (by omega), h.idem 0 (by omega), mul_assoc (P 0) (L * S),
            ← (hL.mul_right hS).eq]
          simp only [mul_assoc]
      _ = T 0 * P 1 * (L * S) := by
          rw [hz, mul_assoc (T 0), mul_assoc (T 0)]
          have h2 := (h.isNilHeckeAt (j := 1) (lo := 2) (N := p) (by omega) (by omega)
            (by omega)).long_mul_stair_mul_long (m := p) le_rfl
          have h2' := congrArg (· * S) h2
          simp only [← hLdef, ← hSdef, mul_assoc] at h2' ⊢
          rw [h2']
      _ = P 0 * T 0 * (L * S) := by rw [hz]
  rw [hl, hr]

/-- At the first column the thick crossing is the crossing. -/
theorem IsLinearMarked.cornerMap_crossLW_zero (h : IsLinearMarked a b P X T n) (hn : 2 ≤ n) :
    cornerMap X T 1 1 0 1 (MarkedColumn.crossLW P X T 0) =
      kIdem P X T 0 1 1 * (P 0 * T 0) * kIdem P X T 1 0 1 := by
  have hz : P 0 * T 0 = T 0 * P 1 := h.cross_idem_lo 0 (by omega)
  have e : P 0 * (P 0 * T 0) * P 1 = P 0 * T 0 := by
    rw [← mul_assoc, h.idem 0 (by omega), hz, mul_assoc, h.idem 1 (by omega)]
  simpa [cornerMap, MarkedColumn.crossLW, MarkedColumn.idL, KLRAlgebra.blockIdem, kIdem,
    nilLong_succ, nilStair_succ, nilDots, nilCyc,
    upRun_succ] using e.symm

end Corner

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R]

namespace SlideData

attribute [local instance] fintypeWordOf

variable (D : SlideData α R Q) (hl : D.left = []) (hr : D.right = [])

include hl hr

/-- A differential is the middle of the cup between the idempotents. -/
theorem diff_eq_cut (t : SlideTerm) (p s : ℕ) :
    D.diff t p s = D.idem t p s * (P D.base [] (plainWord (slideWord t D.i D.j p s)) *
      diagOp α R D.base (slideDiffDiagram k α D.scalar D.base D.i D.j t p s)) *
        D.idem t (p + 1) (s + 1) := by
  rw [D.P_mul_diagOp_diffDiagram hl hr, ← mul_assoc (D.idem t p s), D.idem_mul_P hl hr, diff]
  simp only [mul_assoc]

/-- The crossing of the first two strands of a window, as an operator. -/
theorem P_mul_diagOp_windowCross {p s pos : ℕ} {x : List I}
    (e : markedWord D.i D.j (p + 1) pos = D.j :: D.i :: x) (hpos : pos ≤ p + 1) :
    P D.base [] (upWord (markedWord D.i D.j (p + 1) pos) ++ List.replicate s (-1, D.i)) *
        diagOp α R D.base
          (gen k α D.base [] (Gen.cross D.j D.i) (upWord x ++ List.replicate s (-1, D.i))) =
      windowP D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1) pos *
        windowT D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1) 0 := by
  rw [windowP_mul_windowT D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1) hpos (c := 0)
    (x₁ := []) (r := D.j) (r' := D.i) (x₂ := x) e.symm rfl]
  have e0 := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) D.base D.base [] [] []
    (upWord x ++ List.replicate s (-1, D.i)) (Gen.cross D.j D.i) rfl
  simp only [whisk_nil, List.reverse_nil, List.append_nil] at e0
  simp only [hl, tail, hr, upWord_nil, List.reverse_nil, List.append_nil]
  rw [diagOp, e0, ← Zgen_cross]
  ext f : 1
  rw [Module.End.mul_apply]
  have := (isCellOp_cross (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) D.base D.j D.i).isSpanOp.proj []
    (upWord x ++ List.replicate s (-1, D.i)) f
  simp only [Zgen_cross] at this ⊢
  rw [e]
  simpa [upWord_cons, P] using this

omit hl hr in
/-- Two idempotents of a column around an element that the downward block commutes with. -/
theorem idem_mul_mul_idem (t t' : SlideTerm) (p s : ℕ)
    (z : (KLRAlgebra Q (markedLetters D.i D.j (p + 1)))ᵐᵒᵖ) :
    D.idem t p s * D.window (p + 1) s z * D.idem t' p s =
      D.winIdem (p + 1) (D.tail s) (t.place p) t.start (t.size p) * D.window (p + 1) s z *
        D.winIdem (p + 1) (D.tail s) (t'.place p) t'.start (t'.size p) *
        D.down (p + 1) s := by
  have hd : D.down (p + 1) s * D.down (p + 1) s = D.down (p + 1) s :=
    slideDown_mul_self (Q := Q) D.hQ0 D.base D.left D.right D.i D.j (p + 1) s
  have key : ∀ A B Y : Module.End k (UFam k α R D.base), Commute Y (D.down (p + 1) s) →
      Commute B (D.down (p + 1) s) →
      A * D.down (p + 1) s * Y * (B * D.down (p + 1) s) = A * Y * B * D.down (p + 1) s :=
    fun A B Y hY hB => by
      rw [mul_assoc A, ← hY.eq]
      simp only [mul_assoc]
      rw [← mul_assoc (D.down (p + 1) s) B, ← hB.eq]
      simp only [mul_assoc, hd]
  rw [idem, idem, D.winIdem_eq, D.winIdem_eq]
  exact key _ _ _ (D.commute_down (p + 1) s z) (D.commute_down (p + 1) s _)

/-- **The crossing of a column** is the crossing of the first two strands between the
idempotents. -/
theorem mapOp_cross (p s : ℕ) :
    D.mapOp MergedColumn.cross p s = D.idem .srcA p s *
      (P D.base [] (plainWord (slideWord .srcA D.i D.j p s)) * diagOp α R D.base
        (gen k α D.base [] (Gen.cross D.j D.i)
          (List.replicate p (1, D.i) ++ List.replicate s (-1, D.i)))) *
        D.idem .srcB p s := by
  have e := D.P_mul_diagOp_windowCross hl hr (p := p) (s := s) (pos := 0)
    (x := List.replicate p D.i) (by simp [markedWord, List.replicate_succ]) (by omega)
  rw [plainWord_slideWord, show SlideTerm.srcA.place p = 0 from rfl,
    ← upWord_replicate, e,
    show windowP D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1) 0 *
        windowT D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1) 0 =
      D.window (p + 1) s (markedP Q D.i D.j (p + 1) 0 * markedT Q D.i D.j (p + 1) 0) from
      (map_mul (D.window (p + 1) s) _ _).symm,
    D.idem_mul_mul_idem, map_mul, mapOp, winColumn, cornerColumn]
  exact congrArg (· * _) ((D.isLinearMarked (p + 1) (D.tail s)).cornerMap_crossAB (by omega))

/-- **The thick crossing of the first column** is the crossing between the idempotents. -/
theorem mapOp_low_zero (s : ℕ) :
    D.mapOp MergedColumn.low 0 s = D.idem .lowL 0 s *
      (P D.base [] (plainWord (slideWord .lowL D.i D.j 0 s)) * diagOp α R D.base
        (gen k α D.base [] (Gen.cross D.j D.i) (List.replicate s (-1, D.i)))) *
        D.idem .lowW 0 s := by
  have e := D.P_mul_diagOp_windowCross hl hr (p := 0) (s := s) (pos := 0)
    (x := []) (by simp [markedWord]) (by omega)
  simp only [upWord_nil, List.nil_append] at e
  rw [plainWord_slideWord, show SlideTerm.lowL.place 0 = 0 from rfl, e,
    show windowP D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (0 + 1) 0 *
        windowT D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (0 + 1) 0 =
      D.window (0 + 1) s (markedP Q D.i D.j (0 + 1) 0 * markedT Q D.i D.j (0 + 1) 0) from
      (map_mul (D.window (0 + 1) s) _ _).symm,
    D.idem_mul_mul_idem, map_mul, mapOp, winColumn, cornerColumn]
  exact congrArg (· * _) ((D.isLinearMarked (0 + 1) (D.tail s)).cornerMap_crossLW_zero (by omega))

/-- At the first column the idempotents of the thick terms pass the crossing. -/
theorem idem_lowL_mul_cross (s : ℕ) :
    D.idem .lowL 0 s *
        (P D.base [] (plainWord (slideWord .lowL D.i D.j 0 s)) * diagOp α R D.base
          (gen k α D.base [] (Gen.cross D.j D.i) (List.replicate s (-1, D.i)))) =
      P D.base [] (plainWord (slideWord .lowL D.i D.j 0 s)) * diagOp α R D.base
          (gen k α D.base [] (Gen.cross D.j D.i) (List.replicate s (-1, D.i))) *
        D.idem .lowW 0 s := by
  have e := D.P_mul_diagOp_windowCross hl hr (p := 0) (s := s) (pos := 0)
    (x := []) (by simp [markedWord]) (by omega)
  simp only [upWord_nil, List.nil_append] at e
  rw [plainWord_slideWord, show SlideTerm.lowL.place 0 = 0 from rfl, e]
  have hM := D.isLinearMarked (0 + 1) (D.tail s)
  have hd := D.commute_down (0 + 1) s (markedP Q D.i D.j (0 + 1) 0 * markedT Q D.i D.j (0 + 1) 0)
  rw [map_mul] at hd
  have hz := hM.cross_idem_lo 0 (by omega)
  simp only [windowP, windowT, idem, winIdem] at hd hz ⊢
  set Z := markedWindow (α := α) (R := R) D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j
    (0 + 1) with hZ
  have hd' : Commute (Z (markedP Q D.i D.j (0 + 1) 0) * Z (markedT Q D.i D.j (0 + 1) 0))
      (D.down (0 + 1) s) := hd
  have h0 := hM.idem 0 (by omega)
  simp only [windowP] at h0
  have hk : ∀ j lo, kIdem (windowP (α := α) (R := R) D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j
      (0 + 1)) (windowX D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (0 + 1))
      (windowT D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (0 + 1)) j lo 1 =
      Z (markedP Q D.i D.j (0 + 1) j) := fun j lo => by
    simp [kIdem, nilLong_succ, nilStair_succ, nilDots, nilCyc, windowP, hZ]
  show _ * _ * (Z _ * Z _) = Z _ * Z _ * (_ * _)
  simp only [SlideTerm.place, SlideTerm.start, SlideTerm.size]
  rw [hk, hk, mul_assoc, ← hd'.eq, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  rw [← hZ] at h0
  rw [mul_assoc (Z (markedP Q D.i D.j (0 + 1) 0)) (Z (markedT Q D.i D.j (0 + 1) 0))
    (Z (markedP Q D.i D.j (0 + 1) (0 + 1))), ← hz, ← mul_assoc, h0]

end SlideData

end FoamCat

end
