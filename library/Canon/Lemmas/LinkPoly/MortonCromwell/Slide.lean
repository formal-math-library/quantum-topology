import Canon.Lemmas.Braid.CableGen
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.LinkPoly.MortonCromwell.Words

/-!
# Removing three strands and sliding the twist

A word on four strands of writhe `1`, followed by a negative crossing with a fifth strand, has
writhe `0`.  The cable of three strands of the longer word is Markov equivalent to the cable of
the word with an inverse full twist in the first cable.

## Main results

* `LinkPoly.MortonCromwell.markovEquiv_cableFifteen`

Route: three destabilisations leave the inverse full twist in the last cable; a twist passes
through a crossing of cables into the other place, so conjugation moves it to the place
`routeGroup w` of its cable, and round the knot to the first.
-/

namespace LinkPoly.MortonCromwell

open Braid Braid.BraidGroup ArtinFamily

/-- The cable of the word on five strands that consists of a word on four strands and a negative
crossing of the last two strands. -/
def cableFifteen (w : List (Fin (4 - 1) × Bool)) : List (Fin (15 - 1) × Bool) :=
  (((cableTwelve cableLetters cableLettersInv w).map (liftLetter (N := 12))).map
    (liftLetter (N := 13))).map (liftLetter (N := 14)) ++ shiftWord 9 (by omega) cableLettersInv

/-- The cable in which the cable `g` ends after the crossings of a word. -/
def routeGroup (w : List (Fin (4 - 1) × Bool)) (g : ℕ) : ℕ :=
  w.foldl (fun g x => Equiv.swap x.1.val (x.1.val + 1) g) g

/-- The braid of a word is the product of its letters. -/
theorem mk_eq_prod (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk w) =
      (w.map fun x => if x.2 then σNat n x.1.val else (σNat n x.1.val)⁻¹).prod := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ih, List.singleton_append,
      List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h, map_inv, mk_of, σNat_val]
      rfl
    · have h : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h, mk_of, σNat_val]
      rfl

section Group

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- The two orders of the nine crossings of two cables of three strands. -/
theorem cableGen_three (h : Rel s M) {k : ℕ} (hk : 3 * k + 5 ≤ M) :
    s (3 * k + 2) * s (3 * k + 3) * s (3 * k + 4) * s (3 * k + 1) * s (3 * k + 2) *
        s (3 * k + 3) * s (3 * k) * s (3 * k + 1) * s (3 * k + 2) = cableGen s 3 k := by
  set u := shift (3 * k) s with hu
  have hr : Rel u 5 := (h.shifted (3 * k)).mono (by omega)
  have c : ∀ i j, i + 2 ≤ j → j < 5 → ∀ x, u j * (u i * x) =
      u i * (u j * x) := fun i j hij hj x => by
    rw [← mul_assoc, ← mul_assoc, hr.comm i j hij hj]
  show u 2 * u 3 * u 4 * u 1 * u 2 * u 3 * u 0 * u 1 * u 2 = _
  rw [cableGen_def, ← hu]
  simp only [blockProd, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, descProd_succ, descProd_zero,
    shift_apply, mul_one, mul_assoc]
  simp only [c 0 2 le_rfl (by omega), c 0 3 (by omega) (by omega), c 0 4 (by omega) (by omega),
    c 1 3 le_rfl (by omega), c 1 4 (by omega) (by omega), c 2 4 le_rfl (by omega)]

/-- An inverse full twist in one of two cables passes through their crossing. -/
theorem semiconjBy_twist {t u : ℕ} {C : G} (h0 : SemiconjBy C (s t) (s u))
    (h1 : SemiconjBy C (s (t + 1)) (s (u + 1))) :
    SemiconjBy C ((s t * s (t + 1)) ^ 3)⁻¹ ((s u * s (u + 1)) ^ 3)⁻¹ :=
  ((h0.mul_right h1).pow_right 3).inv_right

/-- An inverse full twist passes through the crossing of two neighbouring cables of three strands
into the place of the other cable. -/
theorem semiconjBy_twist_cableGen (h : Rel s M) {k g : ℕ} (hk : 3 * k + 5 ≤ M)
    (hg : 3 * g + 2 ≤ M) :
    SemiconjBy (cableGen s 3 k)
      ((s (3 * Equiv.swap k (k + 1) g) * s (3 * Equiv.swap k (k + 1) g + 1)) ^ 3)⁻¹
      ((s (3 * g) * s (3 * g + 1)) ^ 3)⁻¹ := by
  have hM : 3 * (k + 2) ≤ M + 1 := by omega
  have hr : ∀ i, i + 1 < 3 → SemiconjBy (cableGen s 3 k) (s (3 * k + i)) (s (3 * k + 3 + i)) :=
    fun i hi => (h.mul_cableGen hi hM).symm
  have hl : ∀ i, i + 1 < 3 → SemiconjBy (cableGen s 3 k) (s (3 * k + 3 + i)) (s (3 * k + i)) :=
    fun i hi => (h.mul_cableGen' hi hM).symm
  rcases Nat.lt_trichotomy g k with hg' | rfl | hg'
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact semiconjBy_twist (h.commute_cableGen_of_lt (by omega) hM).symm
      (h.commute_cableGen_of_lt (by omega) hM).symm
  · rw [Equiv.swap_apply_left]
    exact semiconjBy_twist (hl 0 (by omega)) (hl 1 (by omega))
  · rcases Nat.lt_or_ge (k + 1) g with hg'' | hg''
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact semiconjBy_twist (h.commute_cableGen_of_le (by omega) (by omega)).symm
        (h.commute_cableGen_of_le (by omega) (by omega)).symm
    · obtain rfl : g = k + 1 := by omega
      rw [Equiv.swap_apply_right]
      exact semiconjBy_twist (hr 0 (by omega)) (hr 1 (by omega))

end Group

/-- The inverse full twist in the cable `g` passes through the cable of a word. -/
theorem semiconjBy_twist_cableTwelve (w : List (Fin (4 - 1) × Bool)) {g : ℕ} (hg : g < 4) :
    routeGroup w g < 4 ∧
      SemiconjBy (mk 12 (FreeGroup.mk (cableTwelve cableLetters cableLettersInv w)))
        ((σNat 12 (3 * routeGroup w g) * σNat 12 (3 * routeGroup w g + 1)) ^ 3)⁻¹
        ((σNat 12 (3 * g) * σNat 12 (3 * g + 1)) ^ 3)⁻¹ := by
  induction w generalizing g with
  | nil =>
    refine ⟨hg, ?_⟩
    rw [mk_eq_prod]
    exact SemiconjBy.one_left _
  | cons x w ih =>
    obtain ⟨⟨k, hk⟩, b⟩ := x
    have hlt : Equiv.swap k (k + 1) g < 4 := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    obtain ⟨h1, h2⟩ := ih hlt
    refine ⟨h1, ?_⟩
    show SemiconjBy (mk 12 (FreeGroup.mk (shiftWord (3 * k) (by omega) (bif b then cableLetters
      else cableLettersInv) ++ cableTwelve cableLetters cableLettersInv w))) _ _
    rw [← FreeGroup.mul_mk, map_mul, mk_eq_prod 12 (shiftWord _ _ _)]
    refine SemiconjBy.mul_left ?_ h2
    cases b
    · have hs := semiconjBy_twist_cableGen (σNat_rel 12) (k := k)
        (g := Equiv.swap k (k + 1) g) (by omega) (by omega)
      rw [Equiv.swap_apply_self] at hs
      rw [← cableGen_three (σNat_rel 12) (k := k) (by omega)] at hs
      refine Eq.mpr ?_ hs.inv_symm_left
      congr 1
      simp (disch := omega) [cableLettersInv, shiftWord, mul_assoc, σNat_of_lt]
    · have hs := semiconjBy_twist_cableGen (σNat_rel 12) (k := k) (g := g) (by omega) (by omega)
      rw [← cableGen_three (σNat_rel 12) (k := k) (by omega)] at hs
      refine Eq.mpr ?_ hs
      congr 1
      simp (disch := omega) [cableLetters, shiftWord, mul_assoc, σNat_of_lt]

/-- A braid that passes a factor on from one place to another is Markov equivalent, followed by
the factor in one place, to itself followed by the factor in the other. -/
theorem markovEquiv_mul_of_semiconjBy {n : ℕ} {x a b : BraidGroup n} (h : SemiconjBy x a b) :
    MarkovEquiv ⟨n, x * b⟩ ⟨n, x * a⟩ := by
  have := MarkovEquiv.of_move (MarkovMove.mul_comm x b)
  rwa [← h.eq] at this

/-- One destabilisation in the middle of a product. -/
theorem markovEquiv_incl_mul {n : ℕ} (hn : 0 < n) (a b : BraidGroup n) :
    MarkovEquiv ⟨n + 1, inclSucc n a * (σNat (n + 1) (n - 1))⁻¹ * inclSucc n b⟩
      ⟨n, a * b⟩ := by
  have h1 := MarkovEquiv.of_move (MarkovMove.mul_comm
    (inclSucc n a * (σNat (n + 1) (n - 1))⁻¹) (inclSucc n b))
  rw [← mul_assoc, ← map_mul] at h1
  have hs : IsStabilisation ⟨n, b * a⟩
      ⟨n + 1, inclSucc n (b * a) * (σNat (n + 1) (n - 1))⁻¹⟩ := by
    refine ⟨⟨n - 1, show n - 1 < n by omega⟩, show n - 1 + 1 = n by omega, Or.inr ?_⟩
    rw [σNat_of_lt (show n - 1 < n + 1 - 1 by omega)]
  exact h1.trans ((MarkovEquiv.of_move (.of_isStabilisation_rev hs)).trans
    (MarkovEquiv.of_move (MarkovMove.mul_comm b a)))

/-- The cable of the longer word is Markov equivalent to the cable of the word with the inverse
full twist in the last cable. -/
theorem markovEquiv_cableFifteen_last (w : List (Fin (4 - 1) × Bool)) :
    MarkovEquiv ⟨15, mk 15 (FreeGroup.mk (cableFifteen w))⟩
      ⟨12, mk 12 (FreeGroup.mk (cableTwelve cableLetters cableLettersInv w)) *
        ((σNat 12 (3 * 3) * σNat 12 (3 * 3 + 1)) ^ 3)⁻¹⟩ := by
  have hr : ∀ n, 15 ≥ n → Rel (fun i => (σNat n (9 + i))⁻¹) (n - 1 - 9) := fun n _ =>
    ⟨fun i j hij hj => by
      rw [← mul_inv_rev, ← mul_inv_rev,
        (σNat_rel n).comm (9 + i) (9 + j) (by omega) (by omega)],
    fun i hi => by
      simp only [← mul_inv_rev, ← mul_assoc]
      rw [show 9 + (i + 1) = 9 + i + 1 by omega,
        (σNat_rel n).braid (9 + i) (by omega)]⟩
  set X := mk 12 (FreeGroup.mk (cableTwelve cableLetters cableLettersInv w))
  -- the generators of the last cables, inverted
  set a : ℕ → BraidGroup 15 := fun i => (σNat 15 (9 + i))⁻¹ with ha
  set b : ℕ → BraidGroup 14 := fun i => (σNat 14 (9 + i))⁻¹ with hb
  set c : ℕ → BraidGroup 13 := fun i => (σNat 13 (9 + i))⁻¹ with hc
  set t : ℕ → BraidGroup 12 := fun i => (σNat 12 (9 + i))⁻¹ with ht
  have ab : ∀ i, i < 4 → inclSucc 14 (b i) = a i := fun i hi => by
    rw [hb, map_inv, inclSucc_σNat (by omega)]
  have bc : ∀ i, i < 3 → inclSucc 13 (c i) = b i := fun i hi => by
    rw [hc, map_inv, inclSucc_σNat (by omega)]
  have ct : ∀ i, i < 2 → inclSucc 12 (t i) = c i := fun i hi => by
    rw [ht, map_inv, inclSucc_σNat (by omega)]
  have e : mk 15 (FreeGroup.mk (cableFifteen w)) =
      inclSucc 14 (inclSucc 13 (inclSucc 12 X)) *
        (a 2 * a 1 * a 0 * a 3 * a 2 * a 1 * a 4 * a 3 * a 2) := by
    rw [cableFifteen, ← FreeGroup.mul_mk, map_mul, mk_map_liftLetter, mk_map_liftLetter,
      mk_map_liftLetter]
    congr 1
  have h1 := markovEquiv_incl_mul (n := 14) (by omega)
    (inclSucc 13 (inclSucc 12 X) * (b 2 * b 1 * b 0 * b 3 * b 2 * b 1)) (b 3 * b 2)
  have hB := hr 14 (by omega)
  have e2 : b 2 * b 1 * b 0 * b 3 * b 2 * b 1 * (b 3 * b 2) =
      b 2 * b 1 * b 0 * b 2 * b 3 * (b 2 * b 1 * b 2) := by
    have p : b 1 * b 3 = b 3 * b 1 := hB.comm 1 3 le_rfl (by omega)
    have q : b 2 * b 3 * b 2 = b 3 * b 2 * b 3 := hB.braid 2 (by omega)
    calc _ = b 2 * b 1 * b 0 * b 3 * b 2 * (b 1 * b 3) * b 2 := by simp only [mul_assoc]
      _ = b 2 * b 1 * b 0 * (b 3 * b 2 * b 3) * b 1 * b 2 := by rw [p]; simp only [mul_assoc]
      _ = _ := by rw [← q]; simp only [mul_assoc]
  have h2 := markovEquiv_incl_mul (n := 13) (by omega)
    (inclSucc 12 X * (c 2 * c 1 * c 0 * c 2)) (c 2 * c 1 * c 2)
  have hC := hr 13 (by omega)
  have e3 : c 2 * c 1 * c 0 * c 2 * (c 2 * c 1 * c 2) =
      c 0 * c 1 * c 2 * (c 1 * c 0 * c 1 * c 1) := by
    have p : c 0 * c 2 = c 2 * c 0 := hC.comm 0 2 le_rfl (by omega)
    have q : c 1 * c 2 * c 1 = c 2 * c 1 * c 2 := hC.braid 1 (by omega)
    have q' : c 0 * c 1 * c 0 = c 1 * c 0 * c 1 := hC.braid 0 (by omega)
    calc _ = c 2 * c 1 * c 0 * c 2 * (c 1 * c 2 * c 1) := by rw [q]
      _ = c 2 * c 1 * c 0 * (c 2 * c 1 * c 2) * c 1 := by simp only [mul_assoc]
      _ = c 2 * (c 1 * c 0 * c 1) * c 2 * c 1 * c 1 := by rw [← q]; simp only [mul_assoc]
      _ = (c 2 * c 0) * c 1 * (c 0 * c 2) * c 1 * c 1 := by rw [← q']; simp only [mul_assoc]
      _ = (c 0 * c 2) * c 1 * (c 2 * c 0) * c 1 * c 1 := by rw [p]
      _ = c 0 * (c 2 * c 1 * c 2) * c 0 * c 1 * c 1 := by simp only [mul_assoc]
      _ = _ := by rw [← q]; simp only [mul_assoc]
  have h3 := markovEquiv_incl_mul (n := 12) (by omega)
    (X * (t 0 * t 1)) (t 1 * t 0 * t 1 * t 1)
  have hT := hr 12 (by omega)
  have e4 : X * (t 0 * t 1) * (t 1 * t 0 * t 1 * t 1) =
      X * ((σNat 12 (3 * 3) * σNat 12 (3 * 3 + 1)) ^ 3)⁻¹ := by
    have q : t 0 * t 1 * t 0 = t 1 * t 0 * t 1 := hT.braid 0 (by omega)
    rw [mul_assoc]
    congr 1
    calc _ = t 0 * t 1 * (t 1 * t 0 * t 1) * t 1 := by simp only [mul_assoc]
      _ = t 0 * t 1 * (t 0 * t 1 * t 0) * t 1 := by rw [q]
      _ = (t 0 * t 1 * t 0) * (t 1 * t 0 * t 1) := by simp only [mul_assoc]
      _ = (t 1 * t 0 * t 1) * (t 0 * t 1 * t 0) := by rw [q]
      _ = _ := by simp only [ht, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
  simp only [map_mul, ab, bc, ct, Nat.reduceLT, mul_assoc] at h1 h2 h3
  simp only [mul_assoc] at e2 e3
  rw [e]
  simp only [mul_assoc]
  refine MarkovEquiv.trans h1 ?_
  rw [e2]
  refine MarkovEquiv.trans h2 ?_
  rw [e3]
  refine MarkovEquiv.trans h3 ?_
  rw [← mul_assoc X, ← e4]
  simp only [mul_assoc]
  exact MarkovEquiv.refl _

/-- **The cable of the longer word is Markov equivalent to the cable with the twist in the first
cable**, when the last cable comes to the first place. -/
theorem markovEquiv_cableFifteen (w : List (Fin (4 - 1) × Bool))
    {j : ℕ} (hj : (routeGroup w)^[j] 3 = 0) :
    MarkovEquiv ⟨15, mk 15 (FreeGroup.mk (cableFifteen w))⟩
      ⟨12, mk 12 (FreeGroup.mk (threeCable w))⟩ := by
  have key : ∀ i, (routeGroup w)^[i] 3 < 4 ∧ MarkovEquiv
      ⟨15, mk 15 (FreeGroup.mk (cableFifteen w))⟩
      ⟨12, mk 12 (FreeGroup.mk (cableTwelve cableLetters cableLettersInv w)) *
        ((σNat 12 (3 * (routeGroup w)^[i] 3) *
          σNat 12 (3 * (routeGroup w)^[i] 3 + 1)) ^ 3)⁻¹⟩ := by
    intro i
    induction i with
    | zero => exact ⟨by norm_num, markovEquiv_cableFifteen_last w⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := semiconjBy_twist_cableTwelve w ih.1
      exact ⟨h1, ih.2.trans (markovEquiv_mul_of_semiconjBy h2)⟩
  have h := (key j).2
  rw [hj] at h
  convert h using 2
  rw [threeCable, ← FreeGroup.mul_mk, map_mul]
  congr 1

end LinkPoly.MortonCromwell
