/-
The full crossings of two blocks and the cups between the blocks.
-/
import Canon.Lemmas.FoamCategories.Invariance.SwapPair

/-!
# The full crossings of two blocks and the cups

For data `S` with mirror `T`, let a cup of `S` followed by the crossing of its legs be `κ` times
the cup of `T` with `q + s` dots, plus terms with fewer dots, where `q` strands `la` stand left of
the cup and `s` strands `lb` right of it.  Then the cup of `S`, the full crossing and the
idempotent of the larger blocks are `κ (-1) ^ q sA' ^ s` times the full crossing of the smaller
blocks, the cup of `T` and this idempotent (`FoamCat.IsSwapData.cup_mul_rect_mul_idem`): the two
legs drag through the blocks, and all terms with fewer dots vanish.

## Main results

* `FoamCat.IsSwapData.cup_mul_rect_mul_idem`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))} {a : X}

namespace SwapData

variable (S T : SwapData k α R a)

/-- The relations between the cup of `T` and the crossing of `S`. -/
structure IsCupCompat : Prop where
  pitch : ∀ ur v, T.cup (S.la :: ur) v * S.σ ur (S.la :: v) =
    T.cup ur (S.la :: v) * S.tA (S.lb :: ur) v
  slide : ∀ ur v, T.cup ur v * S.xA (S.lb :: ur) v = T.cup ur v * S.xB ur (S.la :: v)

end SwapData

namespace IsSwapData

variable {S T : SwapData k α R a} {sA sB sA' sB' : k} (hS : IsSwapData S sA sB)

include hS

/-- The projection onto the word fixes the idempotent of the divided powers. -/
theorem P_mul_idem (n s : ℕ) : P a [] (S.wa n ++ S.wb s) * S.idem n s = S.idem n s := by
  rw [SwapData.idem, SwapData.long, ← mul_assoc, ← mul_assoc, (hS.leftBlock n s).idem]

/-- The crossings of the left block kill the idempotent of the divided powers. -/
theorem crossA_mul_idem {n s p r : ℕ} (hpr : p + 2 + r = n) :
    S.tA (S.wa p) (S.wa r ++ S.wb s) * S.idem n s = 0 := by
  have hA := hS.leftBlock n s
  have e := ((hA.isCut_cross (a := p) (by omega)).mul (hA.isCut_nilLong (m := n) le_rfl)).eq
    IsCut.zero (hA.isNilHecke.cross_mul_nilLong (by omega) le_rfl)
  rw [mul_zero, ← mul_assoc, hA.cross_idem p (by omega), mul_assoc] at e
  have e' : S.crossesA [] (S.wb s) n p * S.long n s = 0 := by
    rw [SwapData.long, ← mul_assoc (P a _ _), ← mul_assoc, e, zero_mul]
  rw [SwapData.idem, ← mul_assoc]
  simp only [SwapData.crossesA, List.append_nil, show n - 2 - p = r by omega] at e'
  rw [e', zero_mul]

/-- The crossings of the right block kill the idempotent of the divided powers. -/
theorem crossB_mul_idem {n s p r : ℕ} (hpr : p + 2 + r = s) :
    S.tB (S.wb p ++ S.wa n) (S.wb r) * S.idem n s = 0 := by
  have hA := hS.leftBlock n s
  have hB := hS.rightBlock n s
  have cAB : Commute (nilLong (S.crossesA [] (S.wb s) n) n)
      (nilLong (S.crossesB (S.wa n) [] s) s) :=
    semiconjBy_nilLong fun y hy => (semiconjBy_nilLong fun x hx =>
      (commute_blocks (S := S) (TA := S.tA) (TB := S.tB) (dA := 2) (dB := 2) hS.span_tA hS.span_tB
        (x := x) (y := y) (by omega) (by omega)).symm).symm
  have e := ((hB.isCut_cross (a := p) (by omega)).mul (hB.isCut_nilLong (m := s) le_rfl)).eq
    IsCut.zero (hB.isNilHecke.cross_mul_nilLong (by omega) le_rfl)
  rw [mul_zero, ← mul_assoc, hB.cross_idem p (by omega), mul_assoc] at e
  have e' : S.crossesB (S.wa n) [] s p * S.long n s = 0 := by
    rw [SwapData.long, cAB.eq, ← mul_assoc (P a _ _), ← mul_assoc, e, zero_mul]
  rw [SwapData.idem, ← mul_assoc]
  simp only [SwapData.crossesB, List.append_nil, show s - 2 - p = r by omega] at e'
  rw [e', zero_mul]

/-- A column starts with the strand nearest to the other block. -/
theorem rect_succ_one : ∀ (q : ℕ) (ur v : List (Letter I)),
    S.rect ur (q + 1) 1 v = S.σ (S.wa q ++ ur) v * S.rect ur q 1 (S.la :: v)
  | 0, ur, v => by
    have e₁ := P_mul_span hS.span_σ ur v
    have e₂ := span_mul_P hS.span_σ ur v
    have hw : (P a (S.la :: ur) (S.lb :: v) : Module.End k (UFam k α R a)) =
        P a ur (S.la :: S.lb :: v) := by simp [P]
    simp only [List.cons_append, List.nil_append] at e₁ e₂
    simp only [SwapData.rect, SwapData.row, List.replicate_zero, List.nil_append,
      List.replicate_one, List.cons_append, hw, e₁, e₂]
  | q + 1, ur, v => by
    have hr : ∀ m w, S.rect ur (m + 1) 1 w =
        S.rect (S.la :: ur) m 1 w * S.row ur 1 (S.wa m ++ w) := fun m w => rfl
    rw [hr, rect_succ_one q (S.la :: ur) v, hr, mul_assoc]
    simp [replicate_cons]

variable (hT : IsSwapData T sA' sB') (hm : S.IsMirror T) (hc : S.IsCupCompat T)

include hT hm hc

/-- The leg of a cup that crosses a block of strands `la` drags through it. -/
theorem cup_mul_col : ∀ (q : ℕ) (ur v : List (Letter I)),
    T.cup (S.wa q ++ ur) v * S.rect ur q 1 (S.la :: v) =
      T.cup ur (S.wa q ++ v) *
        nilCycUp (fun r => S.tA (S.wa r ++ S.lb :: ur) (S.wa (q - 1 - r) ++ v)) q
  | 0, ur, v => by
    have e := span_mul_P hT.span_cup ur v
    simp only [List.cons_append, List.nil_append, hm.la, hm.lb] at e
    simp [SwapData.rect, nilCycUp, e]
  | q + 1, ur, v => by
    have e := exch_mul a (hS.span_rect q 1) hS.span_tA [] (ur := ur) (r := v)
      (ur₁ := S.wa q ++ S.lb :: ur) (ur₂ := S.lb :: (S.wa q ++ ur))
      (v₁ := S.la :: S.la :: v) (v₂ := S.la :: S.la :: v)
      (by simp) (by simp) (by simp) (by simp)
    have ih := cup_mul_col q ur (S.la :: v)
    have hw : S.wa (q + 1) ++ ur = S.la :: (S.wa q ++ ur) := by
      simp [List.replicate_succ]
    rw [hS.rect_succ_one, ← mul_assoc, hw, hc.pitch, mul_assoc, ← e, ← mul_assoc, ih, mul_assoc,
      nilCycUp_succ]
    have hf : ∀ m, m ≤ q →
        nilCycUp (fun r => S.tA (S.wa r ++ S.lb :: ur) (S.wa (q - 1 - r) ++ S.la :: v)) m =
          nilCycUp (fun r => S.tA (S.wa r ++ S.lb :: ur) (S.wa (q + 1 - 1 - r) ++ v)) m := by
      intro m hm'
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [nilCycUp_succ, nilCycUp_succ, ihm (by omega), replicate_cons,
          show q - 1 - m + 1 = q + 1 - 1 - m by omega]
    rw [hf q le_rfl]
    simp [replicate_cons]

omit hc in
/-- A row, as a column of the mirrored data. -/
theorem row_eq_mirror_rect' (ur : List (Letter I)) (s : ℕ) (v : List (Letter I)) :
    S.row ur s v = T.rect' ur s 1 v := by
  have hmT : T.IsMirror S := ⟨hm.lb.symm, hm.la.symm, hm.σ'.symm, hm.σ.symm, hm.xB.symm,
    hm.xA.symm, hm.tB.symm, hm.tA.symm⟩
  have e := P_mul_span (hS.span_row s) ur v
  have hw : (P a (S.la :: ur) (S.wb s ++ v) : Module.End k (UFam k α R a)) =
      P a ur (S.la :: S.wb s ++ v) := by simp [P]
  rw [hT.rect'_eq_mirror_rect hS hmT, SwapData.rect, SwapData.rect]
  simp only [List.replicate_zero, List.nil_append, hw, e]

/-- **The full crossing and the cups**: a cup of `S` between the blocks followed by the full
crossing is a multiple of the full crossing followed by the cup of `T`, on the idempotent of the
larger blocks. -/
theorem cup_mul_rect_mul_idem (q s : ℕ) (κ : k) (B : ℕ → Module.End k (UFam k α R a))
    (hcurl : S.cup (S.wa q) (S.wb s) * S.σ (S.wa q) (S.wb s) =
      κ • (T.cup (S.wa q) (S.wb s) * S.xA (S.lb :: S.wa q) (S.wb s) ^ (q + s)) +
        ∑ m ∈ Finset.range (q + s),
          B m * (T.cup (S.wa q) (S.wb s) * S.xA (S.lb :: S.wa q) (S.wb s) ^ m)) :
    S.cup (S.wa q) (S.wb s) * (S.rect [] (q + 1) (s + 1) [] * T.idem (s + 1) (q + 1)) =
      (κ * (-1) ^ q * sA' ^ s) •
        (S.rect [] q s [] * (T.cup (T.wa s) (T.wb q) * T.idem (s + 1) (q + 1))) := by
  set N := T.idem (s + 1) (q + 1) with hN
  set M := T.cup [] (S.wa q ++ S.wb s) with hM
  set R₂ := S.rect [S.lb] (q + 1) s [] with hR₂
  have hwa : ∀ m, T.wa m = S.wb m := fun m => by simp [SwapData.wa, SwapData.wb, hm.la]
  have hwb : ∀ m, T.wb m = S.wa m := fun m => by simp [SwapData.wa, SwapData.wb, hm.lb]
  have hA := hS.blockA [S.lb] (S.wb s) (q + 1)
  -- dots and the crossings of the column
  have hterm : ∀ m, T.cup (S.wa q) (S.wb s) * S.xA (S.lb :: S.wa q) (S.wb s) ^ m *
      S.rect [] q 1 (S.la :: S.wb s) * (R₂ * N) =
      M * (nilCycUp (fun r => S.tA (S.wa r ++ [S.lb]) (S.wa (q + 1 - 2 - r) ++ S.wb s)) q *
        (S.xA (S.wa q ++ [S.lb]) (S.wb s) ^ m * (R₂ * N))) := by
    intro m
    have e : SemiconjBy (S.rect [] q 1 (S.la :: S.wb s)) (S.xA (S.wa q ++ [S.lb]) (S.wb s))
        (S.xA (S.lb :: S.wa q) (S.wb s)) :=
      exch_mul a (hS.span_rect q 1) hS.span_xA [] (by simp) (by simp) (by simp) (by simp)
    have e' := hS.cup_mul_col hT hm hc q [] (S.wb s)
    simp only [List.append_nil] at e'
    rw [mul_assoc (T.cup _ _), ← (e.pow_right m).eq, ← mul_assoc (T.cup _ _), e', ← hM]
    simp only [mul_assoc, show ∀ r, q + 1 - 2 - r = q - 1 - r from fun r => by omega]
  have hY : P a [S.lb] (S.wa (q + 1) ++ S.wb s) * (R₂ * N) = R₂ * N := by
    have e := P_mul_span (hS.span_rect (q + 1) s) (S.wb 1) ([] : List (Letter I))
    simp only [List.append_nil, List.replicate_one] at e
    rw [← mul_assoc, hR₂, e]
  have hkill : ∀ r, r < q →
      S.tA (S.wa r ++ [S.lb]) (S.wa (q + 1 - 2 - r) ++ S.wb s) * (R₂ * N) = 0 := by
    intro r hr
    have e := hS.crossA_mul_rect r (q - 1 - r) [S.lb] s []
    rw [show r + 2 + (q - 1 - r) = q + 1 by omega] at e
    have e₀ := hT.crossB_mul_idem (n := s + 1) (s := q + 1) (p := r) (r := q - 1 - r) (by omega)
    rw [hm.tB, hwa, hwb, hwb, ← hN] at e₀
    simp only [List.append_nil] at e
    rw [hR₂, show q + 1 - 2 - r = q - 1 - r by omega, ← mul_assoc, e,
      mul_assoc, ← List.replicate_one (a := S.lb), List.replicate_append_replicate, e₀, mul_zero]
  have hpass : ∀ r, 1 ≤ r → r ≤ q →
      M * S.xA (S.wa r ++ [S.lb]) (S.wa (q + 1 - 1 - r) ++ S.wb s) =
        S.xA (S.wa (r - 1)) (S.wa (q + 1 - 1 - r) ++ S.wb s) * M := by
    intro r h1 h2
    rw [hM]
    refine exch_mul a hT.span_cup hS.span_xA (S.wa (r - 1)) ?_ ?_ ?_ ?_ <;>
      simp [hm.la, hm.lb, replicate_cons, replicate_replicate] <;> omega
  -- the dots left on the first leg
  have hleg : ∀ c, M * (S.xA [S.lb] (S.wa q ++ S.wb s) ^ c * (R₂ * N)) =
      sA' ^ s • (S.rect [] q s [] * (T.cup (T.wa s) (T.wb q) *
        (nilCyc (fun r => T.crossesA [] (T.wb (q + 1)) (s + 1) (0 + r)) s *
          (T.dotsA [] (T.wb (q + 1)) (s + 1) 0 ^ c * N)))) := by
    intro c
    set v := S.wb s ++ S.wa q with hv
    have e₁ : SemiconjBy (S.rect [S.la, S.lb] q s []) (S.xA [S.lb] v)
        (S.xA [S.lb] (S.wa q ++ S.wb s)) := by
      have e := exch_mul a hS.span_xA (hS.span_rect q s) [] (ur := [S.lb]) (r := [])
        (ur₁ := [S.la, S.lb]) (ur₂ := [S.la, S.lb])
        (v₁ := S.wa q ++ S.wb s) (v₂ := v) (by simp) (by simp) (by simp) (by simp [hv])
      exact e.symm
    have e₂ : M * S.rect [S.la, S.lb] q s [] = S.rect [] q s [] * T.cup [] v :=
      exch_mul a hT.span_cup (hS.span_rect q s) [] (by simp) (by simp [hm.la, hm.lb])
        (by simp) (by simp [hv])
    have e₃ : T.cup [] v * S.xA [S.lb] v ^ c = T.cup [] v * S.xB [] (S.la :: v) ^ c := by
      have hxy : Commute (S.xB [] (S.la :: v)) (S.xA [S.lb] v) :=
        exch_mul a hS.span_xB hS.span_xA [] (by simp) (by simp) (by simp) (by simp)
      induction c with
      | zero => simp
      | succ c ihc =>
        rw [pow_succ, ← mul_assoc, ihc, mul_assoc, (hxy.pow_left c).eq, ← mul_assoc, hc.slide,
          mul_assoc, pow_succ']
    have e₄ : SemiconjBy (S.row [S.lb] s (S.wa q))
        (S.xB [] (S.wb s ++ S.la :: S.wa q)) (S.xB [] (S.la :: v)) := by
      have e := exch_mul a hS.span_xB (hS.span_row s) [] (ur := []) (r := S.wa q)
        (ur₁ := [S.lb]) (ur₂ := [S.lb]) (v₁ := S.la :: v) (v₂ := S.wb s ++ S.la :: S.wa q)
        (by simp [hv]) (by simp) (by simp) (by simp)
      exact e.symm
    have e₅ : T.cup [] v * S.row [S.lb] s (S.wa q) = sA' ^ s • (T.cup (T.wa s) (T.wb q) *
        nilCyc (fun r => T.crossesA [] (T.wb (q + 1)) (s + 1) (0 + r)) s) := by
      have e := hT.cup_mul_col' s [] (T.wb q)
      rw [← hS.row_eq_mirror_rect' hT hm, hm.la] at e
      simp only [hwa, hwb, List.append_nil] at e ⊢
      rw [e]
      congr 3
      funext r
      simp [SwapData.crossesA, SwapData.wa, SwapData.wb, hm.la, hm.lb, List.replicate_succ]
    have hR : R₂ = S.rect [S.la, S.lb] q s [] * S.row [S.lb] s (S.wa q) := by
      simp [hR₂, SwapData.rect]
    have hX : T.dotsA [] (T.wb (q + 1)) (s + 1) 0 = S.xB [] (S.wb s ++ S.la :: S.wa q) := by
      simp [SwapData.dotsA, SwapData.wa, SwapData.wb, hm.la, hm.lb, hm.xA, List.replicate_succ]
    rw [hR, hX]
    simp only [mul_assoc]
    rw [← mul_assoc (S.xA _ _ ^ c), ← (e₁.pow_right c).eq, mul_assoc, ← mul_assoc M, e₂,
      mul_assoc, ← mul_assoc (T.cup [] v), e₃, mul_assoc, ← mul_assoc (S.xB _ _ ^ c),
      ← (e₄.pow_right c).eq, mul_assoc, ← mul_assoc (T.cup [] v), e₅, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  have hT₀ : ∀ r, r < s → T.crossesA [] (T.wb (q + 1)) (s + 1) (0 + r) * N = 0 := fun r hr => by
    simpa [SwapData.crossesA, show s + 1 - 2 - r = s - 1 - r by omega] using
      hT.crossA_mul_idem (n := s + 1) (s := q + 1) (p := r) (r := s - 1 - r) (by omega)
  have hN₀ := hT.P_mul_idem (s + 1) (q + 1)
  have hK : ∀ c < s, M * (S.xA [S.lb] (S.wa q ++ S.wb s) ^ c * (R₂ * N)) = 0 := by
    intro c hc'
    rw [hleg, nilCyc_mul_dot_pow_mul_eq_zero (hT.leftBlock (s + 1) (q + 1)) 0 (by omega) hN₀
      hT₀ hc', mul_zero, mul_zero, smul_zero]
  have hval : ∀ m, m ≤ q + s → T.cup (S.wa q) (S.wb s) * S.xA (S.lb :: S.wa q) (S.wb s) ^ m *
      S.rect [] q 1 (S.la :: S.wb s) * (R₂ * N) =
      if m = q + s then ((-1 : k) ^ q * sA' ^ s) •
        (S.rect [] q s [] * (T.cup (T.wa s) (T.wb q) * N)) else 0 := by
    intro m hm'
    have key := mul_nilCycUp_mul_dot_pow_mul hA (q := q) (s := s) (by omega)
      (M := M) (X' := fun r => S.xA (S.wa (r - 1)) (S.wa (q + 1 - 1 - r) ++ S.wb s)) hpass hY
      hkill (fun c hc' => by simpa using hK c hc') hm'
    simp only [add_tsub_cancel_right, Nat.sub_self, tsub_zero, List.replicate_zero,
      List.nil_append] at key
    rw [hterm, key]
    split_ifs with h
    · rw [hleg, nilCyc_mul_dot_pow_mul_self (hT.leftBlock (s + 1) (q + 1)) 0 (by omega) hN₀ hT₀,
        ← Int.cast_smul_eq_zsmul k, smul_smul]
      norm_num [hN]
    · rfl
  have hsplit : S.rect [] (q + 1) (s + 1) [] =
      S.σ (S.wa q) (S.wb s) * S.rect [] q 1 (S.la :: S.wb s) * R₂ := by
    have e := hS.rect_succ_one q [] (S.wb s)
    simp only [List.append_nil] at e
    rw [add_comm s 1, hS.rect_add (q + 1) [] 1 s [], List.append_nil, e, hR₂]
    simp
  rw [hsplit]
  calc _ = S.cup (S.wa q) (S.wb s) * S.σ (S.wa q) (S.wb s) *
        S.rect [] q 1 (S.la :: S.wb s) * (R₂ * N) := by simp only [mul_assoc]
    _ = _ := by
      rw [hcurl]
      simp only [add_mul, Finset.sum_mul, smul_mul_assoc]
      rw [hval _ le_rfl, if_pos rfl, smul_smul, Finset.sum_eq_zero, add_zero, mul_assoc κ]
      intro m hm'
      have hlt := Finset.mem_range.1 hm'
      have e := hval m hlt.le
      rw [if_neg hlt.ne] at e
      simp only [mul_assoc] at e ⊢
      rw [e, mul_zero]

end IsSwapData

end FoamCat
