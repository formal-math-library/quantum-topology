/-
The full crossings of two blocks between the idempotents of divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.LoopNilHecke
import Canon.Lemmas.FoamCategories.Invariance.SwapCrossing

/-!
# The full crossings of two blocks between the idempotents of divided powers

For data `S` and data `T` with the two letters exchanged (`FoamCat.SwapData.IsMirror`), the full
crossing of one is the full crossing back of the other.  Both move the longest words of the two
blocks to their other side, so each followed by the idempotent of its target is fixed by the
idempotent of its source, and the two are inverse up to the sign `(-1) ^ (n s)` between these
idempotents (`FoamCat.IsSwapData.rect_idem_mul_rect_idem`).

## Main results

* `FoamCat.IsSwapData.long_mul_rect`, `FoamCat.IsSwapData.idem_mul_rect_mul_idem`.
* `FoamCat.IsSwapData.rect_idem_mul_rect_idem`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))} {a : X}

namespace SwapData

variable (S T : SwapData k α R a)

/-- `T` has the operators of `S` with the two letters exchanged. -/
structure IsMirror : Prop where
  la : T.la = S.lb
  lb : T.lb = S.la
  σ : T.σ = S.σ'
  σ' : T.σ' = S.σ
  xA : T.xA = S.xB
  xB : T.xB = S.xA
  tA : T.tA = S.tB
  tB : T.tB = S.tA

/-- The dots of a block of strands `la` between two words. -/
abbrev dotsA (ur v : List (Letter I)) (m : ℕ) (r : ℕ) : Module.End k (UFam k α R a) :=
  S.xA (S.wa r ++ ur) (S.wa (m - 1 - r) ++ v)

/-- The crossings of a block of strands `la` between two words. -/
abbrev crossesA (ur v : List (Letter I)) (m : ℕ) (r : ℕ) : Module.End k (UFam k α R a) :=
  S.tA (S.wa r ++ ur) (S.wa (m - 2 - r) ++ v)

/-- The dots of a block of strands `lb` between two words. -/
abbrev dotsB (ur v : List (Letter I)) (m : ℕ) (r : ℕ) : Module.End k (UFam k α R a) :=
  S.xB (S.wb r ++ ur) (S.wb (m - 1 - r) ++ v)

/-- The crossings of a block of strands `lb` between two words. -/
abbrev crossesB (ur v : List (Letter I)) (m : ℕ) (r : ℕ) : Module.End k (UFam k α R a) :=
  S.tB (S.wb r ++ ur) (S.wb (m - 2 - r) ++ v)

/-- The longest words of `n` strands `la` left of `s` strands `lb`. -/
noncomputable def long (n s : ℕ) : Module.End k (UFam k α R a) :=
  P a [] (S.wa n ++ S.wb s) *
    (nilLong (S.crossesA [] (S.wb s) n) n * nilLong (S.crossesB (S.wa n) [] s) s)

/-- The staircases of the two blocks. -/
noncomputable def stair (n s : ℕ) : Module.End k (UFam k α R a) :=
  nilStair (S.dotsA [] (S.wb s) n) n * nilStair (S.dotsB (S.wa n) [] s) s

/-- The idempotent of the two divided powers. -/
noncomputable def idem (n s : ℕ) : Module.End k (UFam k α R a) :=
  S.long n s * S.stair n s

end SwapData

namespace IsSwapData

variable {S T : SwapData k α R a} {sA sB tA tB : k}

section One

variable (hS : IsSwapData S sA sB)

include hS

/-- The nilHecke relations of the left block of a word. -/
theorem leftBlock (n s : ℕ) :
    IsNilHeckeAt (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (S.dotsA [] (S.wb s) n) (S.crossesA [] (S.wb s) n) n :=
  hS.blockA [] (S.wb s) n

/-- The nilHecke relations of the right block of a word. -/
theorem rightBlock (n s : ℕ) :
    IsNilHeckeAt (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (S.dotsB (S.wa n) [] s) (S.crossesB (S.wa n) [] s) s := by
  have e := hS.blockB (S.wa n) [] s
  have hw : (P a (S.wa n) (S.wb s ++ []) : Module.End k (UFam k α R a)) =
      P a [] (S.wa n ++ S.wb s) := by simp [P]
  rw [hw] at e
  exact e

omit hS in
/-- The crossings and dots of the two blocks commute. -/
theorem commute_blocks {TA TB : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {dA dB : ℕ} (hA : IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a TA (S.wa dA) (S.wa dA))
    (hB : IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) a TB
      (S.wb dB) (S.wb dB)) {n s x y : ℕ} (hx : x + dA ≤ n) (hy : y + dB ≤ s) :
    Commute (TA (S.wa x ++ []) (S.wa (n - dA - x) ++ S.wb s))
      (TB (S.wb y ++ S.wa n) (S.wb (s - dB - y) ++ [])) :=
  exch_mul a hA hB (S.wa (n - dA - x) ++ S.wb y)
    (by
      simp only [List.append_assoc, List.append_nil, List.append_cancel_left_eq,
        List.replicate_append_replicate]
      congr 1; omega)
    (by
      simp only [List.reverse_append, List.reverse_replicate, List.append_assoc,
        List.append_cancel_left_eq, List.append_nil, List.replicate_append_replicate]
      congr 1; omega)
    (by
      simp only [List.reverse_append, List.reverse_replicate, List.append_assoc,
        List.append_cancel_left_eq, List.append_nil, List.replicate_append_replicate]
      congr 1; omega)
    (by
      simp only [List.append_assoc, List.append_nil, List.append_cancel_left_eq,
        List.replicate_append_replicate]
      congr 1; omega)

/-- The longest words absorb the staircases. -/
theorem long_mul_stair_mul_long (n s : ℕ) :
    S.long n s * S.stair n s * S.long n s = S.long n s := by
  have hA := hS.leftBlock n s
  have hB := hS.rightBlock n s
  have hxA : IsSpanOp a S.xA (S.wa 1) (S.wa 1) := hS.span_xA
  have hxB : IsSpanOp a S.xB (S.wb 1) (S.wb 1) := hS.span_xB
  have htA : IsSpanOp a S.tA (S.wa 2) (S.wa 2) := hS.span_tA
  have htB : IsSpanOp a S.tB (S.wb 2) (S.wb 2) := hS.span_tB
  have c1 : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesA [] (S.wb s) n) n) := hA.nilLong_comm le_rfl
  have c2 : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesB (S.wa n) [] s) s) := hB.nilLong_comm le_rfl
  have c3 : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilStair (S.dotsA [] (S.wb s) n) n) := (hA.isCut_nilStair le_rfl).comm
  have c4 : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilStair (S.dotsB (S.wa n) [] s) s) := (hB.isCut_nilStair le_rfl).comm
  have c5 : Commute (nilStair (S.dotsA [] (S.wb s) n) n)
      (nilLong (S.crossesB (S.wa n) [] s) s) :=
    semiconjBy_nilLong fun y hy => (semiconjBy_nilStair fun x hx =>
      (commute_blocks (S := S) hxA htB (x := x) (y := y) (by omega) (by omega)).symm).symm
  have c6 : Commute (nilLong (S.crossesA [] (S.wb s) n) n)
      (nilStair (S.dotsB (S.wa n) [] s) s) :=
    semiconjBy_nilStair fun y hy => (semiconjBy_nilLong fun x hx =>
      (commute_blocks (S := S) htA hxB (x := x) (y := y) (by omega) (by omega)).symm).symm
  have c7 : Commute (nilLong (S.crossesA [] (S.wb s) n) n)
      (nilLong (S.crossesB (S.wa n) [] s) s) :=
    semiconjBy_nilLong fun y hy => (semiconjBy_nilLong fun x hx =>
      (commute_blocks (S := S) htA htB (x := x) (y := y) (by omega) (by omega)).symm).symm
  have e1 : S.long n s * S.stair n s * S.long n s =
      P a [] (S.wa n ++ S.wb s) * (nilLong (S.crossesA [] (S.wb s) n) n *
        nilStair (S.dotsA [] (S.wb s) n) n * nilLong (S.crossesA [] (S.wb s) n) n) *
        (P a [] (S.wa n ++ S.wb s) * (nilLong (S.crossesB (S.wa n) [] s) s *
          nilStair (S.dotsB (S.wa n) [] s) s * nilLong (S.crossesB (S.wa n) [] s) s)) := by
    simp only [SwapData.long, SwapData.stair, mul_assoc]
    simp only [c5.symm.left_comm, c6.symm.left_comm, c7.symm.left_comm, c4.symm.left_comm,
      c3.symm.left_comm, c2.symm.left_comm, c1.symm.left_comm]
  rw [e1, hA.long_mul_stair_mul_long le_rfl, hB.long_mul_stair_mul_long le_rfl, SwapData.long,
    mul_assoc, c1.symm.left_comm, ← mul_assoc (P a _ _) (P a _ _), hA.idem]

/-- The idempotent of the divided powers is an idempotent. -/
theorem idem_mul_idem (n s : ℕ) : S.idem n s * S.idem n s = S.idem n s := by
  rw [SwapData.idem, ← mul_assoc, hS.long_mul_stair_mul_long]

/-- A rectangle back moves the longest word of the strands `la` to its other side. -/
theorem longA_mul_rect' (n s : ℕ) :
    SemiconjBy (S.rect' [] n s []) (nilLong (S.crossesA [] (S.wb s) n) n)
      (nilLong (S.crossesA (S.wb s) [] n) n) := by
  refine semiconjBy_nilLong fun p hp => ?_
  have e := hS.crossA_mul_rect' p (n - 2 - p) [] s []
  rw [show p + 2 + (n - 2 - p) = n by omega] at e
  simp only [List.append_nil] at e
  simpa [SemiconjBy, SwapData.crossesA] using e.symm

/-- A rectangle moves the longest word of the strands `la` to its other side. -/
theorem longA_mul_rect (n s : ℕ) :
    SemiconjBy (S.rect [] n s []) (nilLong (S.crossesA (S.wb s) [] n) n)
      (nilLong (S.crossesA [] (S.wb s) n) n) := by
  refine semiconjBy_nilLong fun p hp => ?_
  have e := hS.crossA_mul_rect p (n - 2 - p) [] s []
  rw [show p + 2 + (n - 2 - p) = n by omega] at e
  simp only [List.append_nil] at e
  simpa [SemiconjBy, SwapData.crossesA] using e.symm

/-- A rectangle moves the longest word of the strands `lb` to its other side. -/
theorem longB_mul_rect (n s : ℕ) :
    SemiconjBy (S.rect [] n s []) (nilLong (S.crossesB [] (S.wa n) s) s)
      (nilLong (S.crossesB (S.wa n) [] s) s) := by
  refine semiconjBy_nilLong fun p hp => ?_
  have e := hS.rect_mul_crossB n [] p (s - 2 - p) []
  rw [show p + 2 + (s - 2 - p) = s by omega] at e
  simpa [SemiconjBy, SwapData.crossesB] using e

end One

variable (hS : IsSwapData S sA sB) (hT : IsSwapData T tA tB) (hm : S.IsMirror T)

include hS hT hm

/-- The full crossing back of `S` is the full crossing of `T`. -/
theorem rect'_eq_mirror_rect : ∀ (s : ℕ) (ur : List (Letter I)) (n : ℕ) (v : List (Letter I)),
    S.rect' ur n s v = T.rect ur s n v := by
  have hrow : ∀ (n : ℕ) (ur v : List (Letter I)), S.rect' ur n 1 v = T.row ur n v := by
    intro n
    induction n with
    | zero =>
      intro ur v
      simp [SwapData.rect', SwapData.row, hm.la]
    | succ n ih =>
      intro ur v
      have e := P_mul_span hT.span_σ ur (T.wb n ++ v)
      have e' := span_mul_P hS.span_σ' ur (S.wa n ++ v)
      simp only [List.cons_append, List.nil_append] at e e'
      rw [SwapData.rect', ih, add_comm n 1, hT.row_add ur 1 n v]
      simp only [SwapData.row, SwapData.row', List.replicate_zero, List.nil_append,
        List.replicate_one, List.cons_append, hm.lb, hm.σ, hm.la] at e e' ⊢
      simp only [SwapData.wa, SwapData.wb, hm.lb] at e e' ⊢
      rw [e, e']
  intro s
  induction s with
  | zero =>
    intro ur n v
    simp only [SwapData.rect]
    induction n generalizing ur with
    | zero => simp [SwapData.rect']
    | succ n ih =>
      rw [SwapData.rect', ih]
      ext f : 1
      simp [SwapData.row', SwapData.wa, SwapData.wb, P, hm.lb, List.replicate_succ]
  | succ s ih =>
    intro ur n v
    rw [add_comm s 1, hS.rect'_add n ur 1 s v, ih, hrow, add_comm 1 s, SwapData.rect]
    simp [SwapData.wa, SwapData.wb, hm.la]

omit hT in
/-- The full crossing moves the longest words to its other side. -/
theorem long_mul_rect (n s : ℕ) :
    S.long n s * S.rect [] n s [] = S.rect [] n s [] * T.long s n := by
  have e1 := P_mul_span (hS.span_rect n s) [] ([] : List (Letter I))
  have e2 := span_mul_P (hS.span_rect n s) [] ([] : List (Letter I))
  simp only [List.append_nil] at e1 e2
  have cA : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesA [] (S.wb s) n) n) := (hS.leftBlock n s).nilLong_comm le_rfl
  have cB : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesB (S.wa n) [] s) s) := (hS.rightBlock n s).nilLong_comm le_rfl
  have hwa : T.wa s = S.wb s := by simp [SwapData.wa, SwapData.wb, hm.la]
  have hwb : T.wb n = S.wa n := by simp [SwapData.wa, SwapData.wb, hm.lb]
  have hA' : T.crossesA [] (T.wb n) s = S.crossesB [] (S.wa n) s := by
    funext r
    simp [SwapData.crossesA, SwapData.crossesB, SwapData.wa, SwapData.wb, hm.tA, hm.la, hm.lb]
  have hB' : T.crossesB (T.wa s) [] n = S.crossesA (S.wb s) [] n := by
    funext r
    simp [SwapData.crossesA, SwapData.crossesB, SwapData.wa, SwapData.wb, hm.tB, hm.la, hm.lb]
  rw [SwapData.long, SwapData.long, hA', hB', hwa, hwb]
  rw [← mul_assoc (S.rect [] n s []), e2, mul_assoc, mul_assoc, ← (hS.longB_mul_rect n s).eq,
    ← mul_assoc (nilLong _ n), ← (hS.longA_mul_rect n s).eq, ← mul_assoc, ← mul_assoc, e1,
    mul_assoc]
  congr 1
  exact semiconjBy_nilLong fun y hy => (semiconjBy_nilLong fun x hx =>
    exch_mul a hS.span_tB hS.span_tA (S.wb (s - 2 - y) ++ S.wa x)
      (ur := S.wb y ++ []) (r := S.wa (n - 2 - x) ++ [])
      (by simp [replicate_cons]; omega)
      (by simp [replicate_cons]; omega)
      (by simp [replicate_cons]; omega)
      (by simp [replicate_cons]; omega)).symm

omit hT in
/-- The idempotent of the source fixes a full crossing followed by the idempotent of the
target. -/
theorem idem_mul_rect_mul_idem (n s : ℕ) :
    S.idem n s * (S.rect [] n s [] * T.idem s n) = S.rect [] n s [] * T.idem s n := by
  rw [SwapData.idem, SwapData.idem, ← mul_assoc (S.rect _ _ _ _), ← hS.long_mul_rect hm,
    ← mul_assoc, ← mul_assoc, hS.long_mul_stair_mul_long]

/-- **The full crossings are inverse up to the sign** between the idempotents of the divided
powers. -/
theorem rect_idem_mul_rect_idem {D : ℤ}
    (hD : ∀ u r, S.deg (S.wa u ++ S.wb r) ≤ (D + 2 * u - 2 * r).toNat) {n s : ℕ}
    (hns : D + n ≤ s) :
    S.rect [] n s [] * T.idem s n * (T.rect [] s n [] * S.idem n s) =
      ((-1 : ℤ) ^ (n * s)) • S.idem n s := by
  have hr : T.rect [] s n [] = S.rect' [] n s [] := (hS.rect'_eq_mirror_rect hT hm s [] n []).symm
  have hmT : T.IsMirror S := ⟨hm.lb.symm, hm.la.symm, hm.σ'.symm, hm.σ.symm, hm.xB.symm,
    hm.xA.symm, hm.tB.symm, hm.tA.symm⟩
  -- both crossings move the longest words
  have e3 : S.rect [] n s [] * T.idem s n * (T.rect [] s n [] * S.idem n s) =
      S.long n s * S.rect [] n s [] * (S.rect' [] n s [] * S.stair n s) := by
    rw [SwapData.idem, SwapData.idem, ← mul_assoc (T.rect _ _ _ _), ← hT.long_mul_rect hmT,
      hS.long_mul_rect hm, hr]
    calc _ = S.rect [] n s [] * (T.long s n * T.stair s n * T.long s n) *
          (S.rect' [] n s [] * S.stair n s) := by simp only [mul_assoc]
      _ = _ := by rw [hT.long_mul_stair_mul_long]
  have hA := hS.leftBlock n s
  have hB := hS.rightBlock n s
  have cA : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesA [] (S.wb s) n) n) := hA.nilLong_comm le_rfl
  have cB : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesB (S.wa n) [] s) s) := hB.nilLong_comm le_rfl
  have cAB : Commute (nilLong (S.crossesA [] (S.wb s) n) n)
      (nilLong (S.crossesB (S.wa n) [] s) s) :=
    semiconjBy_nilLong fun y hy => (semiconjBy_nilLong fun x hx =>
      (commute_blocks (S := S) (TA := S.tA) (TB := S.tB) (dA := 2) (dB := 2) hS.span_tA hS.span_tB
        (x := x) (y := y) (by omega) (by omega)).symm).symm
  have cG : nilLong (S.crossesA [] (S.wb s) n) n *
      (S.rect [] n s [] * S.rect' [] n s []) =
      S.rect [] n s [] * S.rect' [] n s [] * nilLong (S.crossesA [] (S.wb s) n) n := by
    rw [← mul_assoc, ← (hS.longA_mul_rect n s).eq, mul_assoc, ← (hS.longA_mul_rect' n s).eq,
      mul_assoc]
  -- the longest word of either block is killed by the crossings of that block
  have key := hS.mul_rect_mul_rect'_mul hD s n [] hns
    (P a [] (S.wa n ++ S.wb s) * nilLong (S.crossesB (S.wa n) [] s) s)
    (P a [] (S.wa n ++ S.wb s) * nilLong (S.crossesA [] (S.wb s) n) n) ?_ ?_ ?_ ?_
  · have hP := span_mul_P (hS.span_rect' n s) [] ([] : List (Letter I))
    simp only [List.append_nil] at hP
    rw [e3, SwapData.long]
    calc _ = P a [] (S.wa n ++ S.wb s) * nilLong (S.crossesB (S.wa n) [] s) s *
          (nilLong (S.crossesA [] (S.wb s) n) n * (S.rect [] n s [] * S.rect' [] n s [])) *
            S.stair n s := by rw [cAB.eq]; simp only [mul_assoc]
      _ = P a [] (S.wa n ++ S.wb s) * nilLong (S.crossesB (S.wa n) [] s) s * S.rect [] n s [] *
          (S.rect' [] n s [] * (P a [] (S.wa n ++ S.wb s) *
            nilLong (S.crossesA [] (S.wb s) n) n)) * S.stair n s := by
            rw [cG, ← mul_assoc (S.rect' [] n s []), hP]
            simp only [mul_assoc]
      _ = _ := by
            rw [key, smul_mul_assoc, SwapData.idem, SwapData.long, cB.symm.mul_mul_mul_comm,
              hA.idem, cAB.eq]
  · have hw : (P a (S.wa n) (S.wb s) : Module.End k (UFam k α R a)) =
        P a [] (S.wa n ++ S.wb s) := by simp [P]
    rw [List.append_nil, hw, mul_assoc, ← cB.eq, ← mul_assoc, hA.idem]
  · rw [← mul_assoc, hA.idem]
  · intro p r hpr
    have e := hB.nilLong_mul_cross (a := p) (m := s) (by omega) le_rfl
    simpa [SwapData.crossesB, show s - 2 - p = r by omega, mul_assoc] using e
  · intro p r hpr
    have e := (hA.isCut_cross (a := p) (by omega)).mul (hA.isCut_nilLong (m := n) le_rfl)
    have h0 := e.eq IsCut.zero (hA.isNilHecke.cross_mul_nilLong (by omega) le_rfl)
    rw [mul_zero, ← mul_assoc, hA.cross_idem p (by omega), mul_assoc] at h0
    simpa [SwapData.crossesA, show n - 2 - p = r by omega] using h0

end IsSwapData

end FoamCat
