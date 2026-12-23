/-
The full crossing of two blocks of strands and back, between longest words.
-/
import Canon.Lemmas.FoamCategories.Invariance.SwapGrid

/-!
# The full crossing of two blocks and back

Let a block of `n` strands `la` stand left of a block of `s` strands `lb`, let `M` end at this word
and be killed by the crossings of the strands `lb`, and let `N` start at it and be killed by the
crossings of the strands `la`.  If the round trip of two single strands that stand left of `u`
strands `la` and `r` strands `lb` has at most `D + 2 u - 2 r` terms and `D + n ≤ s`, then the full
crossing and back between `M` and `N` is the sign `(-1) ^ (n s)`
(`FoamCat.IsSwapData.mul_rect_mul_rect'_mul`): in each correction term a cap is dragged through
the blocks, and there are too few dots on it for one of the two blocks.

## Main results

* `FoamCat.IsSwapData.mul_rect_mul_rect'_mul`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- Dots that a cap moves from one of its legs to the other. -/
theorem pow_mul_eq_pow_mul {A : Type*} [Monoid A] {x y c : A} (hxy : Commute x y)
    (h : x * c = y * c) (m : ℕ) : x ^ m * c = y ^ m * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, (hxy.pow_right m).eq, mul_assoc, h, ← mul_assoc,
      ← pow_succ]

/-- An element that passes through a power. -/
theorem mul_pow_eq_pow_mul {A : Type*} [Monoid A] {x y c : A} (h : c * x = y * c) (m : ℕ) :
    c * x ^ m = y ^ m * c :=
  (show SemiconjBy c x y from h).pow_right m

namespace IsSwapData

variable {a : X} {S : SwapData k α R a} {sA sB : k} (hS : IsSwapData S sA sB)

include hS

/-- A correction term whose cap has too few dots for the block of strands `lb` dies after an
element killed by the crossings of that block. -/
theorem mul_row_mul_dot_pow_mul_cap (ur : List (Letter I)) (j : ℕ) (v : List (Letter I))
    {M : Module.End k (UFam k α R a)} (hM : M * P a (S.la :: ur) (S.wb (j + 1) ++ v) = M)
    (hT : ∀ r, r < j → M * S.tB (S.wb r ++ (S.la :: ur)) (S.wb (j - 1 - r) ++ v) = 0)
    {f : ℕ} (hf : f < j) :
    M * (S.row ur j (S.lb :: v) *
      (S.xA (S.wb j ++ ur) (S.lb :: v) ^ f * S.cap (S.wb j ++ ur) v)) = 0 := by
  have hxy : Commute (S.xA (S.wb j ++ ur) (S.lb :: v)) (S.xB (S.la :: (S.wb j ++ ur)) v) :=
    exch_mul a hS.span_xA hS.span_xB [] (by simp) (by simp) (by simp) (by simp)
  have hrow : S.row ur j (S.lb :: v) * S.xB (S.la :: (S.wb j ++ ur)) v =
      S.xB (S.wb j ++ (S.la :: ur)) v * S.row ur j (S.lb :: v) := by
    have e := exch_mul a (hS.span_row j) hS.span_xB [] (ur := ur) (r := v)
      (ur₁ := S.la :: (S.wb j ++ ur)) (ur₂ := S.wb j ++ (S.la :: ur))
      (v₁ := S.lb :: v) (v₂ := S.lb :: v) (by simp) (by simp) (by simp) (by simp)
    exact e
  rw [pow_mul_eq_pow_mul hxy (hS.cap_dot _ _), ← mul_assoc (S.row ur j _),
    mul_pow_eq_pow_mul hrow, mul_assoc, hS.row_mul_cap, mul_smul_comm, mul_smul_comm,
    ← mul_assoc, ← mul_assoc]
  have key := mul_dot_pow_mul_nilCyc_eq_zero (hS.blockB (S.la :: ur) v (j + 1)) (q := j)
    (by omega) hM (fun r hr => by
      simpa only [show j + 1 - 2 - r = j - 1 - r by omega] using hT r hr) hf
  simp only [add_tsub_cancel_right, Nat.sub_self, List.replicate_zero, List.nil_append,
    show ∀ r, j + 1 - 2 - r = j - 1 - r from fun r => by omega] at key
  rw [key, zero_mul, smul_zero]

/-- A correction term whose cup has too few dots for the block of strands `la` dies before an
element killed by the crossings of that block. -/
theorem cup_mul_dot_pow_mul_col'_mul (ur : List (Letter I)) (m : ℕ) (v : List (Letter I))
    {N : Module.End k (UFam k α R a)} (hN : P a ur (S.wa (m + 1) ++ S.lb :: v) * N = N)
    (hT : ∀ r, r < m → S.tA (S.wa r ++ ur) (S.wa (m - 1 - r) ++ S.lb :: v) * N = 0)
    {f : ℕ} (hf : f < m) :
    S.cup ur (S.wa m ++ v) * (S.xA ur (S.lb :: (S.wa m ++ v)) ^ f *
      (S.rect' (S.la :: ur) m 1 v * N)) = 0 := by
  have hcol : S.rect' (S.la :: ur) m 1 v * S.xA ur (S.wa m ++ S.lb :: v) =
      S.xA ur (S.lb :: (S.wa m ++ v)) * S.rect' (S.la :: ur) m 1 v := by
    have e := exch_mul a hS.span_xA (hS.span_rect' m 1) [] (ur := ur) (r := v)
      (ur₁ := S.la :: ur) (ur₂ := S.la :: ur)
      (v₁ := S.lb :: (S.wa m ++ v)) (v₂ := S.wa m ++ (S.lb :: v))
      (by simp) (by simp) (by simp) (by simp)
    exact e.symm
  rw [← mul_assoc (S.xA ur _ ^ f), ← mul_pow_eq_pow_mul hcol, mul_assoc,
    ← mul_assoc (S.cup ur _), hS.cup_mul_col', smul_mul_assoc, mul_assoc]
  have key := nilCyc_mul_dot_pow_mul_eq_zero (hS.blockA ur (S.lb :: v) (m + 1)) 0 (q := m)
    (by omega) hN (fun r hr => by
      simpa only [zero_add, show m + 1 - 2 - r = m - 1 - r by omega] using hT r hr) hf
  simp only [zero_add, add_tsub_cancel_right, tsub_zero, List.replicate_zero, List.nil_append,
    show ∀ r, m + 1 - 2 - r = m - 1 - r from fun r => by omega] at key
  rw [key, mul_zero, smul_zero]

/-- The step of the induction along one row. -/
theorem mul_step_mul (ur : List (Letter I)) (u j l : ℕ) {D : ℤ}
    (hD : ∀ u r, S.deg (S.wa u ++ S.wb r) ≤ (D + 2 * u - 2 * r).toNat)
    (hDs : D + u < (j + 1 + l : ℕ))
    {M N : Module.End k (UFam k α R a)}
    (hMT : ∀ p r, p + 2 + r = j + 1 + l →
      M * S.tB (S.wb p ++ (S.wa (u + 1) ++ ur)) (S.wb r) = 0)
    (hNT : ∀ p r, p + r + 1 = u → S.tA (S.wa p ++ ur) (S.wa r ++ S.wb (j + 1 + l)) * N = 0) :
    M * S.rect (S.la :: ur) u (j + 1 + l) [] *
        (S.row ur (j + 1) (S.wb l ++ S.wa u) * S.row' ur (j + 1) (S.wb l ++ S.wa u) +
          S.row ur j (S.lb :: (S.wb l ++ S.wa u)) * S.row' ur j (S.lb :: (S.wb l ++ S.wa u))) *
      (S.rect' (S.la :: ur) u (j + 1 + l) [] * N) = 0 := by
  -- the strands beyond the corner are crossed on the left
  have hG : ∀ m, IsSpanOp a (fun ur v => S.row ur m v * S.row' ur m v) (S.la :: S.wb m)
      (S.la :: S.wb m) := fun m => (hS.span_row m).comp (hS.span_row' m)
  set v₀ := S.wb l ++ S.wa u with hv₀
  set v₁ := S.wa u ++ S.wb l with hv₁
  have hsum : ∀ v', S.row ur (j + 1) v' * S.row' ur (j + 1) v' +
      S.row ur j (S.lb :: v') * S.row' ur j (S.lb :: v') =
      ∑ f₁ ∈ Finset.range (S.deg v'), ∑ f₂ ∈ Finset.range (S.deg v' - f₁),
        (S.row ur j (S.lb :: v') *
          (S.xA (S.wb j ++ ur) (S.lb :: v') ^ f₁ * S.cap (S.wb j ++ ur) v')) *
        S.mid f₂ (S.wb j ++ ur) v' *
        ((S.cup (S.wb j ++ ur) v' *
          S.xA (S.wb j ++ ur) (S.lb :: v') ^ (S.deg v' - 1 - f₁ - f₂)) *
            S.row' ur j (S.lb :: v')) := by
    intro v'
    have e := hS.round_trip (S.wb j ++ ur) v'
    have eP : S.row ur j (S.lb :: v') * P a (S.wb j ++ ur) (S.la :: S.lb :: v') =
        S.row ur j (S.lb :: v') := by
      have e' := span_mul_P (hS.span_row j) ur (S.lb :: v')
      simpa [P] using e'
    calc _ = S.row ur j (S.lb :: v') * (S.σ (S.wb j ++ ur) v' * S.σ' (S.wb j ++ ur) v' +
          P a (S.wb j ++ ur) (S.la :: S.lb :: v')) * S.row' ur j (S.lb :: v') := by
          rw [mul_add, eP, add_mul, SwapData.row, SwapData.row']
          simp only [mul_assoc]
      _ = _ := by
          rw [e, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun f₂ _ => by simp only [mul_assoc]
  set S₁ := S.rect (S.la :: ur) u (j + 1) (S.wb l) with hS₁
  set S₁' := S.rect' (S.la :: ur) u (j + 1) (S.wb l) with hS₁'
  set rst := S.rect (S.wb (j + 1) ++ (S.la :: ur)) u l [] with hrst
  set rst' := S.rect' (S.wb (j + 1) ++ (S.la :: ur)) u l [] with hrst'
  have hr : S.rect (S.la :: ur) u (j + 1 + l) [] = S₁ * rst := by
    rw [hS₁, hrst, hS.rect_add u (S.la :: ur) (j + 1) l []]
    simp
  have hr' : S.rect' (S.la :: ur) u (j + 1 + l) [] = rst' * S₁' := by
    rw [hS₁', hrst', hS.rect'_add u (S.la :: ur) (j + 1) l []]
    simp
  have hmove : (S.row ur (j + 1) v₀ * S.row' ur (j + 1) v₀ +
      S.row ur j (S.lb :: v₀) * S.row' ur j (S.lb :: v₀)) * rst' =
      rst' * (S.row ur (j + 1) v₁ * S.row' ur (j + 1) v₁ +
        S.row ur j (S.lb :: v₁) * S.row' ur j (S.lb :: v₁)) := by
    have e₁ := exch_mul a (hG (j + 1)) (hS.span_rect' u l) [] (ur := ur) (r := [])
      (ur₁ := S.wb (j + 1) ++ (S.la :: ur)) (ur₂ := S.wb (j + 1) ++ (S.la :: ur))
      (v₁ := v₀) (v₂ := v₁) (by simp [hv₀]) (by simp) (by simp) (by simp [hv₁])
    have e₂ := exch_mul a (hG j) (hS.span_rect' u l) [S.lb] (ur := ur) (r := [])
      (ur₁ := S.wb (j + 1) ++ (S.la :: ur)) (ur₂ := S.wb (j + 1) ++ (S.la :: ur))
      (v₁ := S.lb :: v₀) (v₂ := S.lb :: v₁) (by simp [hv₀]) (by simp [List.replicate_succ])
      (by simp [List.replicate_succ]) (by simp [hv₁])
    rw [add_mul, mul_add, e₁, e₂]
  rw [hr, hr', ← mul_assoc M, mul_assoc (M * S₁ * rst), mul_assoc rst' S₁' N,
    ← mul_assoc (_ + _) rst', hmove]
  simp only [← mul_assoc]
  rw [hsum v₁]
  simp only [mul_assoc (M * S₁ * rst * rst'), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun f₁ hf₁ => Finset.sum_eq_zero fun f₂ hf₂ => ?_
  have h₁ := Finset.mem_range.1 hf₁
  have h₂ := Finset.mem_range.1 hf₂
  have hd : (S.deg v₁ : ℤ) ≤ max 0 (D + 2 * u - 2 * l) := by
    have := hD u l
    rw [← hv₁] at this
    omega
  rcases Nat.lt_or_ge f₁ j with hlt | hge
  · -- too few dots for the strands `lb`
    have key := hS.mul_row_mul_dot_pow_mul_cap ur j v₁ (M := M * S₁ * rst * rst') ?_ ?_ hlt
    · simp only [mul_assoc] at key ⊢
      simp only [← mul_assoc] at key ⊢
      rw [key]
      simp
    · have e := span_mul_P (hS.span_rect' u l) (S.wb (j + 1) ++ (S.la :: ur)) ([] : List (Letter I))
      have hw : P a (S.wb (j + 1) ++ (S.la :: ur)) (S.wa u ++ S.wb l ++ []) =
          (P a (S.la :: ur) (S.wb (j + 1) ++ v₁) : Module.End k (UFam k α R a)) := by
        simp [P, hv₁]
      rw [hw] at e
      rw [mul_assoc, hrst', e]
    · intro r hr
      have eY := exch_mul a hS.span_tB ((hS.span_rect u l).comp (hS.span_rect' u l))
        (S.wb (j - 1 - r)) (ur := S.wb r ++ (S.la :: ur)) (r := [])
        (ur₁ := S.wb (j + 1) ++ (S.la :: ur)) (ur₂ := S.wb (j + 1) ++ (S.la :: ur))
        (v₁ := S.wb (j - 1 - r) ++ v₁) (v₂ := S.wb (j - 1 - r) ++ v₁)
        (by simp [hv₁]) (by simp [replicate_cons, replicate_replicate]; omega)
        (by simp [replicate_cons, replicate_replicate]; omega) (by simp [hv₁])
      have eB := hS.rect_mul_crossB u (S.la :: ur) r (j - 1 - r) (S.wb l)
      rw [show r + 2 + (j - 1 - r) = j + 1 by omega, ← hS₁] at eB
      have eM : M * S.tB (S.wb r ++ (S.wa u ++ (S.la :: ur))) (S.wb (j - 1 - r) ++ S.wb l) = 0 := by
        have := hMT r (j - 1 - r + l) (by omega)
        simpa [replicate_cons, List.replicate_append_replicate] using this
      calc M * S₁ * rst * rst' * S.tB (S.wb r ++ S.la :: ur) (S.wb (j - 1 - r) ++ v₁)
          = M * S₁ * (rst * rst' * S.tB (S.wb r ++ S.la :: ur) (S.wb (j - 1 - r) ++ v₁)) := by
            simp only [mul_assoc]
        _ = M * (S₁ * S.tB (S.wb r ++ S.la :: ur) (S.wb (j - 1 - r) ++ v₁)) * (rst * rst') := by
            rw [hrst, hrst', ← eY]
            simp only [mul_assoc]
        _ = 0 := by
            rw [hv₁, eB, ← mul_assoc M, eM, zero_mul, zero_mul]
  · -- too few dots for the strands `la`
    have hlt : S.deg v₁ - 1 - f₁ - f₂ < u := by omega
    generalize S.deg v₁ - 1 - f₁ - f₂ = f₃ at hlt ⊢
    have e1 : S₁' = S.rect' (S.wb j ++ (S.la :: ur)) u 1 (S.wb l) *
        S.rect' (S.la :: ur) u j (S.lb :: S.wb l) := by
      rw [hS₁', hS.rect'_add u (S.la :: ur) j 1 (S.wb l)]
      simp
    have e2 := exch_mul a (hS.span_row' j) (hS.span_rect' u 1) [] (ur := ur) (r := S.wb l)
      (ur₁ := S.wb j ++ (S.la :: ur)) (ur₂ := S.la :: (S.wb j ++ ur))
      (v₁ := S.lb :: v₁) (v₂ := S.wa u ++ S.lb :: S.wb l)
      (by simp [hv₁]) (by simp) (by simp) (by simp)
    have e3 : S.rect' ur (u + 1) j (S.lb :: S.wb l) =
        S.row' ur j (S.wa u ++ S.lb :: S.wb l) * S.rect' (S.la :: ur) u j (S.lb :: S.wb l) := rfl
    have htail : S.row' ur j (S.lb :: v₁) * (S₁' * N) =
        S.rect' (S.la :: (S.wb j ++ ur)) u 1 (S.wb l) *
          (S.rect' ur (u + 1) j (S.lb :: S.wb l) * N) := by
      rw [e1, e3, mul_assoc (S.rect' (S.wb j ++ _) u 1 _), ← mul_assoc (S.row' ur j _), e2]
      simp only [mul_assoc]
    have key := hS.cup_mul_dot_pow_mul_col'_mul (S.wb j ++ ur) u (S.wb l)
      (N := S.rect' ur (u + 1) j (S.lb :: S.wb l) * N) ?_ ?_ hlt
    · simp only [mul_assoc]
      rw [← hv₁] at key
      rw [htail, key]
      simp
    · have e := P_mul_span (hS.span_rect' (u + 1) j) ur (S.lb :: S.wb l)
      have hw : (P a (S.wb j ++ ur) (S.wa (u + 1) ++ S.lb :: S.wb l) :
          Module.End k (UFam k α R a)) =
          P a ur (S.wb j ++ S.wa (u + 1) ++ S.lb :: S.wb l) := by
        simp [P]
      rw [← mul_assoc, hw, e]
    · intro r hr
      have eA := hS.crossA_mul_rect' r (u - 1 - r) ur j (S.lb :: S.wb l)
      rw [show r + 2 + (u - 1 - r) = u + 1 by omega] at eA
      have eN : S.tA (S.wa r ++ ur) (S.wa (u - 1 - r) ++ (S.wb j ++ S.lb :: S.wb l)) * N = 0 := by
        have := hNT r (u - 1 - r) (by omega)
        simpa [replicate_cons, cons_replicate, replicate_replicate, List.replicate_append_replicate,
          show j + (l + 1) = j + 1 + l by omega] using this
      rw [← mul_assoc, eA, mul_assoc, eN, mul_zero]

/-- **The full crossing and back**, between elements killed by the crossings of the two blocks, is
the sign. -/
theorem mul_rect_mul_rect'_mul {D : ℤ}
    (hD : ∀ u r, S.deg (S.wa u ++ S.wb r) ≤ (D + 2 * u - 2 * r).toNat) (s : ℕ) :
    ∀ (n : ℕ) (ur : List (Letter I)), D + n ≤ s → ∀ M N : Module.End k (UFam k α R a),
      M * P a (S.wa n ++ ur) (S.wb s) = M → P a ur (S.wa n ++ S.wb s) * N = N →
      (∀ p r, p + 2 + r = s → M * S.tB (S.wb p ++ (S.wa n ++ ur)) (S.wb r) = 0) →
      (∀ p r, p + 2 + r = n → S.tA (S.wa p ++ ur) (S.wa r ++ S.wb s) * N = 0) →
      M * S.rect ur n s [] * (S.rect' ur n s [] * N) = ((-1 : ℤ) ^ (n * s)) • (M * N)
  | 0, ur, _, M, N, hM, hN, _, _ => by
    simp only [SwapData.rect, SwapData.rect', List.append_nil, zero_mul, pow_zero, one_zsmul,
      List.replicate_zero, List.nil_append] at hM hN ⊢
    rw [hM, hN]
  | u + 1, ur, hn, M, N, hM, hN, hMT, hNT => by
    have inner : ∀ j l, j + l = s →
        M * S.rect (S.la :: ur) u s [] *
          (S.row ur j (S.wb l ++ S.wa u) * S.row' ur j (S.wb l ++ S.wa u)) *
            (S.rect' (S.la :: ur) u s [] * N) =
          ((-1 : ℤ) ^ j) • (M * S.rect (S.la :: ur) u s [] *
            (S.rect' (S.la :: ur) u s [] * N)) := by
      intro j
      induction j with
      | zero =>
        intro l hl
        obtain rfl : l = s := by omega
        have e := P_mul_span (hS.span_rect' u l) (S.la :: ur) ([] : List (Letter I))
        have hw : (P a ur (S.la :: (S.wb l ++ S.wa u)) : Module.End k (UFam k α R a)) =
            P a (S.la :: ur) (S.wb l ++ S.wa u ++ []) := by simp [P]
        simp only [SwapData.row, SwapData.row', pow_zero, one_zsmul]
        rw [hw, mul_assoc _ (_ * _) _, mul_assoc (P a _ _) (P a _ _), ← mul_assoc (P a _ _) _ N,
          e, ← mul_assoc (P a _ _) _ N, e]
      | succ j ih =>
        intro l hl
        subst hl
        have hl' : j + (l + 1) = j + 1 + l := by omega
        have e := hS.mul_step_mul ur u j l hD (by omega) (M := M) (N := N)
          (fun p r h' => hMT p r (by omega)) (fun p r h' => hNT p r (by omega))
        have hw : S.lb :: (S.wb l ++ S.wa u) = S.wb (l + 1) ++ S.wa u := cons_replicate l S.lb _
        have ih' := ih (l + 1) (by omega)
        rw [mul_add, add_mul, hw, ih'] at e
        rw [eq_neg_of_add_eq_zero_left e, pow_succ', neg_one_mul, neg_smul]
    have ih := mul_rect_mul_rect'_mul hD s u (S.la :: ur) (by omega) M N
      (by rwa [replicate_cons])
      (by
        have hw : (P a (S.la :: ur) (S.wa u ++ S.wb s) : Module.End k (UFam k α R a)) =
            P a ur (S.wa (u + 1) ++ S.wb s) := by simp [P, List.replicate_succ]
        rwa [hw])
      (fun p r h' => by rw [replicate_cons]; exact hMT p r h')
      (fun p r h' => by
        rw [replicate_cons, show p + 1 = p + 1 from rfl]
        exact hNT (p + 1) r (by omega))
    have e := inner s 0 (add_zero s)
    simp only [List.replicate_zero, List.nil_append] at e
    simp only [SwapData.rect, SwapData.rect', List.append_nil]
    calc _ = M * S.rect (S.la :: ur) u s [] * (S.row ur s (S.wa u) * S.row' ur s (S.wa u)) *
          (S.rect' (S.la :: ur) u s [] * N) := by simp only [mul_assoc]
      _ = _ := by
          rw [e, ih, smul_smul, ← pow_add]
          congr 2
          ring

end IsSwapData

end FoamCat
