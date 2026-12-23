import Canon.Lemmas.GroupTheory.FreeGroup.SyllableWord
import Canon.Lemmas.GroupTheory.FreeGroup.RankTwoInner
import Mathlib.Tactic.LinearCombination

/-!
# Gaps in the words of the orbit of `x ^ A * y ^ B`

Up to conjugation and the signs of the letters every automorphism of the free group on `x`, `y`
is a product of the two substitutions `x ↦ x * y` and `y ↦ y * x`, so the images of
`x ^ A * y ^ B` fall into four forms that these two keep.  Their gaps, the exponents of `y`
between consecutive `x`-letters, are thus restricted: a gap between opposite signs is `±1`; if
both signs occur, the gaps between equal signs, times the sign, take two adjacent values; if one
sign occurs, the gaps lie in an interval of length two or all but one are equal.

In the same way the images of the commutator of `x ^ n` and `y` have two blocks of equal signs,
each ending in the gap `±1` with one signed value, or have just two syllables.

## Main statements

* `FreeGroup.gapShape_of_isConj`.
* `FreeGroup.exists_isRotated_signs_of_isConj`.
* `FreeGroup.exists_isRotated_of_isConj_commutator`.
-/

namespace FreeGroup

open List Knot.GenusOneFibred

/-- The gaps lie in an interval of length two, or all but one are equal. -/
def IsSpread (c : List ℤ) : Prop :=
  (∀ a ∈ c, ∀ b ∈ c, a ≤ b + 2) ∨ ∃ (n : ℕ) (a b : ℤ), c.Perm (b :: replicate n a)

/-- The restrictions on the gaps of a word in the orbit of `x ^ A * y ^ B`. -/
structure GapShape (s : List (Bool × ℤ)) : Prop where
  /-- A gap between opposite signs is `±1`. -/
  opposite : ∀ q ∈ s.cyclicPairs, q.1.1 ≠ q.2.1 → q.1.2.natAbs = 1
  /-- With both signs, the signed gaps between equal signs take two adjacent values. -/
  window : (∃ p ∈ s, p.1 = true) → (∃ p ∈ s, p.1 = false) →
    ∃ k, ∀ q ∈ s.cyclicPairs, q.1.1 = q.2.1 →
      (bif q.1.1 then q.1.2 else -q.1.2) = k ∨ (bif q.1.1 then q.1.2 else -q.1.2) = k + 1
  /-- With one sign, the gaps are spread. -/
  spread : (∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1) → IsSpread (s.map Prod.snd)

/-- A translate of spread gaps is spread. -/
theorem IsSpread.map_add {c : List ℤ} (h : IsSpread c) (t : ℤ) : IsSpread (c.map (· + t)) := by
  rcases h with h | ⟨n, a, b, h⟩
  · left
    simp only [mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    linarith [h a ha b hb]
  · exact .inr ⟨n, a + t, b + t, by simpa using h.map (· + t)⟩

/-- The negatives of spread gaps are spread. -/
theorem IsSpread.map_neg {c : List ℤ} (h : IsSpread c) : IsSpread (c.map (- ·)) := by
  rcases h with h | ⟨n, a, b, h⟩
  · left
    simp only [mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    linarith [h b hb a ha]
  · exact .inr ⟨n, -a, -b, by simpa using h.map (- ·)⟩

/-- Spread gaps stay spread under a permutation. -/
theorem IsSpread.of_perm {c c' : List ℤ} (h : IsSpread c) (hp : c'.Perm c) : IsSpread c' := by
  rcases h with h | ⟨n, a, b, h⟩
  · exact .inl fun a ha b hb => h a (hp.mem_iff.1 ha) b (hp.mem_iff.1 hb)
  · exact .inr ⟨n, a, b, hp.trans h⟩

private def posSyllables (c : List ℤ) : List (Bool × ℤ) := c.map (Prod.mk true)

private def negSyllables (h : List ℤ) : List (Bool × ℤ) := h.map fun g => (false, -g)

private def mixedSyllables (p h : List ℤ) : List (Bool × ℤ) :=
  posSyllables p ++ (true, -1) :: (negSyllables h ++ [(false, -1)])

private def spreadPos (c : List ℤ) : List ℤ := c.flatMap fun g => replicate g.toNat 1 ++ [0]

private def spreadNeg (c : List ℤ) : List ℤ := c.flatMap fun g => 0 :: replicate g.toNat 1

/-- The four forms of the images of `x ^ A * y ^ B` under the two substitutions. -/
private inductive IsTwistImage : FreeGroup (Fin 2) → Prop
  | zpow (n : ℤ) : IsTwistImage (of 1 ^ n)
  | pos (c : List ℤ) (hne : c ≠ []) (hs : IsSpread c) (h : ∀ g ∈ c, 0 ≤ g) :
      IsTwistImage (syllableProd (posSyllables c))
  | neg (c : List ℤ) (hne : c ≠ []) (hs : IsSpread c) (h : ∀ g ∈ c, 0 ≤ g) :
      IsTwistImage (syllableProd (negSyllables c))
  | posEnd (p : List ℤ) (j : ℤ) (hj : 1 ≤ j) (hs : IsSpread (p ++ [-j])) (h : ∀ g ∈ p, 0 ≤ g) :
      IsTwistImage (syllableProd (posSyllables (p ++ [-j])))
  | mixed (p h : List ℤ) (k : ℤ) (hk : 0 ≤ k) (hpk : ∀ g ∈ p ++ h, g = k ∨ g = k + 1) :
      IsTwistImage (syllableProd (mixedSyllables p h))

/-! ### The two substitutions -/

/-- The substitution `x ↦ x * y`. -/
private def twistX : MulAut (FreeGroup (Fin 2)) := exchange * twistA * exchange

private theorem twistX_of :
    twistX (of 0) = of 0 * of 1 ∧ twistX (of 1) = of 1 := by
  decide

private theorem twistA_of :
    twistA (of 0) = of 0 ∧ twistA (of 1) = of 1 * of 0 := by
  decide

private theorem syllableVal_true (g : ℤ) : syllableVal (true, g) = of 0 * of 1 ^ g := rfl

private theorem syllableVal_false (g : ℤ) : syllableVal (false, g) = (of 0)⁻¹ * of 1 ^ g := rfl

private theorem twistX_pos (c : List ℤ) :
    twistX (syllableProd (posSyllables c)) = syllableProd (posSyllables (c.map (· + 1))) := by
  induction c with
  | nil => simp [posSyllables]
  | cons g c ih =>
    simp only [posSyllables, map_cons, syllableProd_cons, syllableVal_true, _root_.map_mul,
      _root_.map_zpow, twistX_of.1, twistX_of.2] at ih ⊢
    rw [ih]
    group

private theorem twistX_neg (c : List ℤ) :
    twistX (syllableProd (negSyllables c)) =
      (of 1)⁻¹ * syllableProd (negSyllables (c.map (· + 1))) * of 1 := by
  induction c with
  | nil => simp [negSyllables]
  | cons g c ih =>
    simp only [negSyllables, map_cons, syllableProd_cons, syllableVal_false, _root_.map_mul,
      _root_.map_inv, _root_.map_zpow, twistX_of.1, twistX_of.2] at ih ⊢
    rw [ih]
    group

private theorem prod_posSyllables_ones (n : ℕ) :
    syllableProd (posSyllables (replicate n 1)) = (of 0 * of 1) ^ n := by
  simp [posSyllables, syllableProd, syllableVal_true]

private theorem prod_negSyllables_ones (n : ℕ) :
    syllableProd (negSyllables (replicate n 1)) = ((of 0)⁻¹ * (of 1)⁻¹) ^ n := by
  simp [negSyllables, syllableProd, syllableVal_false]

private theorem twistA_syllableVal_true {g : ℤ} (hg : 0 ≤ g) :
    twistA (syllableVal (true, g)) =
      syllableProd (posSyllables (replicate g.toNat 1 ++ [0])) := by
  lift g to ℕ using hg
  rw [syllableVal_true, _root_.map_mul, _root_.map_zpow, twistA_of.1, twistA_of.2, zpow_natCast,
    posSyllables, map_append, syllableProd_append, ← posSyllables, prod_posSyllables_ones]
  simp only [Int.toNat_natCast, map_cons, map_nil, syllableProd_cons, syllableProd_nil,
    syllableVal_true, zpow_zero, mul_one]
  exact ((show SemiconjBy (of 0 : FreeGroup (Fin 2)) (of 1 * of 0) (of 0 * of 1) from
    (mul_assoc _ _ _).symm).pow_right g).eq

private theorem twistA_syllableVal_false {g : ℤ} (hg : 0 ≤ g) :
    twistA (syllableVal (false, -g)) =
      syllableProd (negSyllables (0 :: replicate g.toNat 1)) := by
  lift g to ℕ using hg
  rw [syllableVal_false, _root_.map_mul, _root_.map_inv, _root_.map_zpow, twistA_of.1,
    twistA_of.2, zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev, negSyllables, map_cons,
    syllableProd_cons, ← negSyllables, prod_negSyllables_ones]
  simp [syllableVal_false]

private theorem twistA_pos {c : List ℤ} (h : ∀ g ∈ c, 0 ≤ g) :
    twistA (syllableProd (posSyllables c)) = syllableProd (posSyllables (spreadPos c)) := by
  induction c with
  | nil => simp [posSyllables, spreadPos]
  | cons g c ih =>
    rw [forall_mem_cons] at h
    simp only [posSyllables, map_cons, syllableProd_cons, _root_.map_mul] at ih ⊢
    rw [ih h.2, twistA_syllableVal_true h.1, ← syllableProd_append]
    simp [posSyllables, spreadPos]

private theorem twistA_neg {c : List ℤ} (h : ∀ g ∈ c, 0 ≤ g) :
    twistA (syllableProd (negSyllables c)) = syllableProd (negSyllables (spreadNeg c)) := by
  induction c with
  | nil => simp [negSyllables, spreadNeg]
  | cons g c ih =>
    rw [forall_mem_cons] at h
    simp only [negSyllables, map_cons, syllableProd_cons, _root_.map_mul] at ih ⊢
    rw [ih h.2, twistA_syllableVal_false h.1, ← syllableProd_append]
    simp [negSyllables, spreadNeg]

private theorem mem_spreadPos {c : List ℤ} {g : ℤ} (h : g ∈ spreadPos c) : g = 0 ∨ g = 1 := by
  simp only [spreadPos, mem_flatMap, mem_append, mem_replicate, mem_singleton] at h
  obtain ⟨_, -, ⟨-, rfl⟩ | rfl⟩ := h <;> simp

private theorem mem_spreadNeg {c : List ℤ} {g : ℤ} (h : g ∈ spreadNeg c) : g = 0 ∨ g = 1 := by
  simp only [spreadNeg, mem_flatMap, mem_cons, mem_replicate] at h
  obtain ⟨_, -, rfl | ⟨-, rfl⟩⟩ := h <;> simp

private theorem exists_spreadPos_eq {c : List ℤ} (hc : c ≠ []) :
    ∃ d, spreadPos c = d ++ [0] ∧ ∀ g ∈ d, g = 0 ∨ g = 1 := by
  obtain ⟨b, g, rfl⟩ := (eq_nil_or_concat' c).resolve_left hc
  have h : spreadPos (b ++ [g]) = (spreadPos b ++ replicate g.toNat 1) ++ [0] := by
    simp [spreadPos]
  refine ⟨_, h, fun e he => mem_spreadPos (c := b ++ [g]) ?_⟩
  rw [h]
  exact mem_append_left _ he

private theorem isConj_mul_comm (a b : FreeGroup (Fin 2)) : IsConj (a * b) (b * a) :=
  isConj_iff.2 ⟨b, by group⟩

/-- Each substitution moves each form to one of the forms, up to conjugation. -/
private theorem IsTwistImage.exists_isConj_twistX {g : FreeGroup (Fin 2)} (hg : IsTwistImage g) :
    ∃ g', IsTwistImage g' ∧ IsConj (twistX g) g' := by
  cases hg with
  | zpow n => exact ⟨_, .zpow n, by rw [_root_.map_zpow, twistX_of.2]⟩
  | pos c hne hs h =>
    refine ⟨_, .pos (c.map (· + 1)) (by simpa) (hs.map_add 1) ?_, by rw [twistX_pos]⟩
    simpa using fun g hg => by linarith [h g hg]
  | neg c hne hs h =>
    refine ⟨_, .neg (c.map (· + 1)) (by simpa) (hs.map_add 1) ?_, ?_⟩
    · simpa using fun g hg => by linarith [h g hg]
    · rw [twistX_neg]
      exact isConj_iff.2 ⟨of 1, by group⟩
  | posEnd p j hj hs h =>
    have hs' := hs.map_add 1
    rw [map_append, map_singleton] at hs'
    rcases eq_or_lt_of_le hj with rfl | hj'
    · refine ⟨_, .pos ((p ++ [-1]).map (· + 1)) (by simp) (hs.map_add 1) ?_, by rw [twistX_pos]⟩
      simp only [forall_mem_map, forall_mem_append, forall_mem_singleton]
      exact ⟨fun g hg => by linarith [h g hg], by norm_num⟩
    · refine ⟨_, .posEnd (p.map (· + 1)) (j - 1) (by linarith) ?_ ?_, ?_⟩
      · simpa [show -(j - 1) = -j + 1 by ring] using hs'
      · simp only [forall_mem_map]
        exact fun g hg => by linarith [h g hg]
      · rw [twistX_pos, map_append, map_singleton, show -j + 1 = -(j - 1) by ring]
  | mixed p h k hk hpk =>
    refine ⟨_, .mixed (p.map (· + 1)) (h.map (· + 1)) (k + 1) (by linarith) ?_, ?_⟩
    · rw [← map_append]
      simpa only [forall_mem_map, add_left_inj] using hpk
    · simp only [mixedSyllables, syllableProd_append, syllableProd_cons, syllableProd_nil, mul_one,
        _root_.map_mul, twistX_pos, twistX_neg, syllableVal_true, syllableVal_false,
        _root_.map_inv, _root_.map_zpow, twistX_of.1, twistX_of.2]
      rw [isConj_iff]
      exact ⟨1, by group⟩

private theorem exists_isConj_of_zero_one {d : List ℤ} (hd : ∀ g ∈ d, g = 0 ∨ g = 1) :
    ∃ g', IsTwistImage g' ∧
      IsConj ((of 1)⁻¹ * syllableProd (negSyllables d) * ((of 0)⁻¹ * (of 1)⁻¹)) g' := by
  refine ⟨_, .neg (d ++ [2]) (by simp) (.inl fun a ha b hb => ?_) fun a ha => ?_, ?_⟩
  · simp only [mem_append, mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl <;>
      (try rcases hd a ha with rfl | rfl) <;> (try rcases hd b hb with rfl | rfl) <;> norm_num
  · simp only [mem_append, mem_singleton] at ha
    rcases ha with ha | rfl
    · rcases hd a ha with rfl | rfl <;> norm_num
    · norm_num
  · simp only [negSyllables, map_append, map_cons, map_nil, syllableProd_append, syllableProd_cons,
      syllableProd_nil, mul_one, syllableVal_false]
    exact isConj_iff.2 ⟨of 1, by group⟩

private theorem IsTwistImage.exists_isConj_twistA {g : FreeGroup (Fin 2)} (hg : IsTwistImage g) :
    ∃ g', IsTwistImage g' ∧ IsConj (twistA g) g' := by
  have hz : ∀ {c : List ℤ}, (∀ g ∈ c, g = 0 ∨ g = 1) → IsSpread c ∧ ∀ g ∈ c, 0 ≤ g :=
    fun hc => ⟨.inl fun a ha b hb => by
      rcases hc a ha with rfl | rfl <;> rcases hc b hb with rfl | rfl <;> norm_num,
      fun a ha => by rcases hc a ha with rfl | rfl <;> norm_num⟩
  cases hg with
  | zpow n =>
    rw [_root_.map_zpow, twistA_of.2]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rcases m.eq_zero_or_pos with rfl | hm
      · exact ⟨_, .zpow 0, by simp⟩
      obtain ⟨hs, hn⟩ := hz (c := replicate m 1) fun g hg => .inr (eq_of_mem_replicate hg)
      refine ⟨_, .pos _ (by simp; omega) hs hn, ?_⟩
      rw [prod_posSyllables_ones, zpow_natCast]
      exact (isConj_mul_comm _ _).pow m
    · rcases m.eq_zero_or_pos with rfl | hm
      · exact ⟨_, .zpow 0, by simp⟩
      obtain ⟨hs, hn⟩ := hz (c := replicate m 1) fun g hg => .inr (eq_of_mem_replicate hg)
      refine ⟨_, .neg _ (by simp; omega) hs hn, ?_⟩
      rw [prod_negSyllables_ones, zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev]
  | pos c hne hs h =>
    obtain ⟨d, hd, -⟩ := exists_spreadPos_eq hne
    obtain ⟨hs', hn⟩ := hz (c := spreadPos c) fun g => mem_spreadPos
    exact ⟨_, .pos _ (by simp [hd]) hs' hn, by rw [twistA_pos h]⟩
  | neg c hne hs h =>
    obtain ⟨hs', hn⟩ := hz (c := spreadNeg c) fun g => mem_spreadNeg
    refine ⟨_, .neg _ ?_ hs' hn, by rw [twistA_neg h]⟩
    cases c <;> simp_all [spreadNeg]
  | posEnd p j hj hs h =>
    lift j to ℕ using (by linarith)
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : twistA (syllableProd (posSyllables (p ++ [-((j + 1 : ℕ) : ℤ)]))) =
        syllableProd (posSyllables (spreadPos p)) *
          (of 0 * ((of 0)⁻¹ * (of 1)⁻¹) ^ (j + 1)) := by
      simp only [posSyllables, map_append, map_cons, map_nil, syllableProd_append,
        syllableProd_cons, syllableProd_nil, mul_one, _root_.map_mul]
      rw [← posSyllables, ← posSyllables, twistA_pos h, syllableVal_true, _root_.map_mul,
        _root_.map_zpow, twistA_of.1, twistA_of.2, zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev]
    rw [e]
    rcases eq_or_ne p [] with rfl | hp
    · rcases j with - | i
      · refine ⟨_, .zpow (-1), ?_⟩
        simpa [posSyllables, spreadPos] using IsConj.refl ((of 1 : FreeGroup (Fin 2))⁻¹)
      · obtain ⟨g', hg', hc⟩ := exists_isConj_of_zero_one (d := replicate i 1)
          fun g hg => .inr (eq_of_mem_replicate hg)
        refine ⟨g', hg', ?_⟩
        rw [prod_negSyllables_ones] at hc
        rw [pow_succ _ (i + 1), pow_succ' _ i]
        simpa [posSyllables, spreadPos, mul_assoc] using hc
    · obtain ⟨d, hd, hd01⟩ := exists_spreadPos_eq hp
      rcases j with - | i
      · refine ⟨_, .posEnd d 1 le_rfl (.inl fun a ha b hb => ?_)
          (fun g hg => by rcases hd01 g hg with rfl | rfl <;> norm_num), ?_⟩
        · simp only [mem_append, mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl <;>
            (try rcases hd01 a ha with rfl | rfl) <;> (try rcases hd01 b hb with rfl | rfl) <;>
            norm_num
        · rw [hd, isConj_iff]
          simp only [posSyllables, map_append, map_cons, map_nil, syllableProd_append,
            syllableProd_cons, syllableProd_nil, syllableVal_true]
          exact ⟨1, by group⟩
      · refine ⟨_, .mixed d (replicate i 1) 0 le_rfl ?_, ?_⟩
        · simp only [mem_append]
          rintro g (hg | hg)
          · simpa using hd01 g hg
          · simp [eq_of_mem_replicate hg]
        · rw [hd, isConj_iff]
          refine ⟨1, ?_⟩
          simp only [mixedSyllables, posSyllables, map_append, map_cons, map_nil,
            syllableProd_append, syllableProd_cons, syllableProd_nil, prod_negSyllables_ones,
            syllableVal_true, syllableVal_false]
          rw [pow_succ _ (i + 1), pow_succ' ((of 0)⁻¹ * (of 1)⁻¹ : FreeGroup (Fin 2)) i]
          generalize ((of 0)⁻¹ * (of 1)⁻¹ : FreeGroup (Fin 2)) ^ i = Q
          group
  | mixed p h k hk hpk =>
    have hpos : ∀ g ∈ p ++ h, 0 ≤ g := fun g hg => by rcases hpk g hg with rfl | rfl <;> linarith
    have hd' : ∀ g ∈ spreadNeg h ++ [0], g = 0 ∨ g = 1 := by
      simp only [mem_append, mem_singleton]
      rintro g (hg | rfl)
      · exact mem_spreadNeg hg
      · exact .inl rfl
    have e : twistA (syllableProd (mixedSyllables p h)) =
        syllableProd (posSyllables (spreadPos p)) * ((of 1)⁻¹ *
          syllableProd (negSyllables (spreadNeg h ++ [0])) * ((of 0)⁻¹ * (of 1)⁻¹)) := by
      simp only [mixedSyllables, syllableProd_append, syllableProd_cons, syllableProd_nil, mul_one,
        _root_.map_mul, twistA_pos fun g hg => hpos g (mem_append_left _ hg),
        twistA_neg fun g hg => hpos g (mem_append_right _ hg), syllableVal_true, syllableVal_false,
        _root_.map_inv, _root_.map_zpow, twistA_of.1, twistA_of.2]
      rw [show negSyllables (spreadNeg h ++ [0]) =
        negSyllables (spreadNeg h) ++ [(false, 0)] by simp [negSyllables],
        syllableProd_append, syllableProd_cons, syllableProd_nil, syllableVal_false]
      group
    rw [e]
    rcases eq_or_ne p [] with rfl | hp
    · obtain ⟨g', hg', hc⟩ := exists_isConj_of_zero_one hd'
      exact ⟨g', hg', by simpa [posSyllables, spreadPos, mul_assoc] using hc⟩
    · obtain ⟨d, hd, hd01⟩ := exists_spreadPos_eq hp
      refine ⟨_, .mixed d (spreadNeg h ++ [0]) 0 le_rfl ?_, ?_⟩
      · simp only [mem_append] at hd' ⊢
        rintro g (hg | hg)
        · simpa using hd01 g hg
        · simpa using hd' g hg
      · rw [hd, isConj_iff]
        refine ⟨1, ?_⟩
        simp only [mixedSyllables, posSyllables, map_append, map_cons, map_nil,
          syllableProd_append, syllableProd_cons, syllableProd_nil, syllableVal_true,
          syllableVal_false]
        group

/-! ### Every automorphism -/

/-- The exponent sum of the letter `i`. -/
private noncomputable def expSum (i : Fin 2) (g : FreeGroup (Fin 2)) : ℤ := (abelianMap g).toAdd i

private theorem expSum_map (φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (g : FreeGroup (Fin 2))
    (i : Fin 2) :
    expSum i (φ g) =
      expSum i (φ (of 0)) * expSum 0 g + expSum i (φ (of 1)) * expSum 1 g := by
  induction g using FreeGroup.induction_on with
  | C1 => simp [expSum]
  | of j => fin_cases j <;> simp [expSum, abelianMap]
  | inv_of j h => simp only [expSum, _root_.map_inv, toAdd_inv, Pi.neg_apply] at h ⊢; rw [h]; ring
  | mul u v hu hv =>
    simp only [expSum, _root_.map_mul, toAdd_mul, Pi.add_apply] at hu hv ⊢
    rw [hu, hv]
    ring

private theorem exists_positive_aut {P : FreeGroup (Fin 2) → Prop}
    (hX : ∀ g, P g → ∃ g', P g' ∧ IsConj (twistX g) g')
    (hA : ∀ g, P g → ∃ g', P g' ∧ IsConj (twistA g) g') :
    ∀ a b c d : ℕ, a * d = b * c + 1 → ∃ ψ : MulAut (FreeGroup (Fin 2)),
      (expSum 0 (ψ (of 0)) = a ∧ expSum 0 (ψ (of 1)) = b ∧
        expSum 1 (ψ (of 0)) = c ∧ expSum 1 (ψ (of 1)) = d) ∧
      ∀ g, P g → ∃ g', P g' ∧ IsConj (ψ g) g' := by
  intro a b c d
  induction hn : a + b + c + d using Nat.strong_induction_on generalizing a b c d with
  | _ n ih =>
    intro h
    have htr : ∀ (τ ψ : MulAut (FreeGroup (Fin 2))),
        (∀ g, P g → ∃ g', P g' ∧ IsConj (τ g) g') → (∀ g, P g → ∃ g', P g' ∧ IsConj (ψ g) g') →
        ∀ g, P g → ∃ g', P g' ∧ IsConj ((τ * ψ) g) g' := by
      intro τ ψ hτ hψ g hg
      obtain ⟨g', hg', hc⟩ := hψ g hg
      obtain ⟨g'', hg'', hc'⟩ := hτ g' hg'
      exact ⟨g'', hg'', (τ.toMonoidHom.map_isConj hc).trans hc'⟩
    rcases (show (a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b) ∨ (c < a ∧ b < d) ∨ (d < b ∧ a < c) by omega)
      with ⟨hac, hbd⟩ | ⟨hca, hdb⟩ | ⟨hca, hbd⟩ | ⟨hdb, hac⟩
    · obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le hac
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hbd
      have hab : 0 < a + b := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp at h
        · omega
      obtain ⟨ψ, ⟨ha, hb, hc, hd⟩, hψ⟩ := ih _ (by omega) a b c' d' rfl (by nlinarith)
      refine ⟨twistX * ψ, ?_, htr _ _ hX hψ⟩
      have hx : ∀ i g, expSum i (twistX g) = _ := fun i g => expSum_map twistX.toMonoidHom g i
      simp only [MulAut.mul_apply, hx, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        twistX_of.1, twistX_of.2, ha, hb, hc, hd]
      simp [expSum, abelianMap]
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hca
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hdb
      have hcd : 0 < c + d := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp at h
          · omega
        · omega
      obtain ⟨ψ, ⟨ha, hb, hc, hd⟩, hψ⟩ := ih _ (by omega) a' b' c d rfl (by nlinarith)
      refine ⟨twistA * ψ, ?_, htr _ _ hA hψ⟩
      have hx : ∀ i g, expSum i (twistA g) = _ := fun i g => expSum_map twistA.toMonoidHom g i
      simp only [MulAut.mul_apply, hx, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        twistA_of.1, twistA_of.2, ha, hb, hc, hd]
      simp [expSum, abelianMap]
      omega
    · have : b = 0 ∧ c = 0 := by constructor <;> nlinarith
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨rfl, rfl⟩ : a = 1 ∧ d = 1 := by simpa using h
      exact ⟨1, by simp [expSum, abelianMap], fun g hg => ⟨g, hg, IsConj.refl _⟩⟩
    · exfalso
      nlinarith

/-- The automorphism that inverts the letters outside `ε`. -/
private def signFlip (ε : Fin 2 → Bool) : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift fun i => mk [(i, ε i)]) (lift fun i => mk [(i, ε i)])
    (FreeGroup.ext_hom _ _ fun i => by
      cases h : ε i <;> simp [h] <;> rfl)
    (FreeGroup.ext_hom _ _ fun i => by
      cases h : ε i <;> simp [h] <;> rfl)

private theorem signFlip_of (ε : Fin 2 → Bool) (i : Fin 2) :
    signFlip ε (of i) = of i ^ (bif ε i then 1 else -1 : ℤ) := by
  show lift (fun i => mk [(i, ε i)]) (of i) = _
  rw [lift_apply_of]
  cases ε i
  · simp; rfl
  · simp; rfl

private theorem expSum_signFlip (ε : Fin 2 → Bool) (g : FreeGroup (Fin 2)) (i : Fin 2) :
    expSum i (signFlip ε g) = (bif ε i then 1 else -1) * expSum i g := by
  rw [show signFlip ε g = (signFlip ε).toMonoidHom g from rfl, expSum_map]
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, signFlip_of]
  fin_cases i <;> simp [expSum, abelianMap]

/-- The syllables of the image under a change of signs. -/
private def flipSyllable (ε : Fin 2 → Bool) (p : Bool × ℤ) : Bool × ℤ :=
  (bif ε 0 then p.1 else !p.1, bif ε 1 then p.2 else -p.2)

private theorem signFlip_syllableProd (ε : Fin 2 → Bool) (s : List (Bool × ℤ)) :
    signFlip ε (syllableProd s) = syllableProd (s.map (flipSyllable ε)) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [map_cons, syllableProd_cons, syllableProd_cons, _root_.map_mul, ih]
    congr 1
    obtain ⟨e, g⟩ := p
    cases e <;> cases h0 : ε 0 <;> cases h1 : ε 1 <;>
      simp [flipSyllable, h0, h1, syllableVal_true, syllableVal_false, signFlip_of]

private theorem expSum_of (i j : Fin 2) :
    expSum i (of j) = if i = j then 1 else 0 := by
  simp [expSum, abelianMap, Pi.single_apply]

private theorem expSum_of_zpow (i j : Fin 2) (n : ℤ) :
    expSum i (of j ^ n) = if i = j then n else 0 := by
  simp [expSum, abelianMap, Pi.single_apply]

/-- The determinant of the exponent sums of an automorphism is a unit. -/
private theorem det_expSum (φ : MulAut (FreeGroup (Fin 2))) :
    expSum 0 (φ (of 0)) * expSum 1 (φ (of 1)) - expSum 0 (φ (of 1)) * expSum 1 (φ (of 0)) = 1 ∨
      expSum 0 (φ (of 0)) * expSum 1 (φ (of 1)) -
        expSum 0 (φ (of 1)) * expSum 1 (φ (of 0)) = -1 := by
  have e : ∀ i j, (if i = j then 1 else 0) =
      expSum i (φ (of 0)) * expSum 0 (φ⁻¹ (of j)) +
        expSum i (φ (of 1)) * expSum 1 (φ⁻¹ (of j)) := fun i j => by
    rw [← expSum_of]
    have := expSum_map φ.toMonoidHom (φ⁻¹ (of j)) i
    simpa using this
  have h00 := e 0 0
  have h01 := e 0 1
  have h10 := e 1 0
  have h11 := e 1 1
  simp only [↓reduceIte, one_ne_zero, zero_ne_one] at h00 h01 h10 h11
  refine Int.eq_one_or_neg_one_of_mul_eq_one (v := expSum 0 (φ⁻¹ (of 0)) *
    expSum 1 (φ⁻¹ (of 1)) - expSum 0 (φ⁻¹ (of 1)) * expSum 1 (φ⁻¹ (of 0))) ?_
  linear_combination
    -(expSum 1 (φ (of 0)) * expSum 0 (φ⁻¹ (of 1)) +
        expSum 1 (φ (of 1)) * expSum 1 (φ⁻¹ (of 1))) * h00 - h11 +
      (expSum 1 (φ (of 0)) * expSum 0 (φ⁻¹ (of 0)) +
        expSum 1 (φ (of 1)) * expSum 1 (φ⁻¹ (of 0))) * h01

/-- The value of a sign. -/
private def sgn (b : Bool) : ℤ := bif b then 1 else -1

private theorem exists_sgn {a c : ℤ} (h : 0 ≤ a * c) :
    ∃ δ, a = sgn δ * a.natAbs ∧ c = sgn δ * c.natAbs := by
  rcases mul_nonneg_iff.1 h with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · exact ⟨true, by simp only [sgn, cond_true]; omega, by simp only [sgn, cond_true]; omega⟩
  · exact ⟨false, by simp only [sgn, cond_false]; omega, by simp only [sgn, cond_false]; omega⟩

/-- Signs on either side make the exponent sums nonnegative, with the first one prescribed. -/
private theorem exists_signs {a b c d A : ℤ} (h : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ∃ ε δ : Fin 2 → Bool, 0 ≤ sgn (δ 0) * A ∧
      a = sgn (ε 0) * sgn (δ 0) * a.natAbs ∧ b = sgn (ε 0) * sgn (δ 1) * b.natAbs ∧
      c = sgn (ε 1) * sgn (δ 0) * c.natAbs ∧ d = sgn (ε 1) * sgn (δ 1) * d.natAbs := by
  have hpos : 0 ≤ a * c * (b * d) := by
    rw [show a * c * (b * d) = a * d * (b * c) by ring]
    rcases le_or_gt 0 (a * d * (b * c)) with h' | h'
    · exact h'
    · rcases mul_neg_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨r, h0, h1⟩ : ∃ r, 0 ≤ a * (sgn r * c) ∧ 0 ≤ b * (sgn r * d) := by
    by_cases hr : 0 ≤ a * c ∧ 0 ≤ b * d
    · exact ⟨true, by simpa [sgn] using hr.1, by simpa [sgn] using hr.2⟩
    · refine ⟨false, ?_, ?_⟩ <;> simp only [sgn, cond_false] <;>
        rcases not_and_or.1 hr with h' | h' <;> nlinarith
  obtain ⟨δ₀, ha, hc⟩ := exists_sgn h0
  obtain ⟨δ₁, hb, hd⟩ := exists_sgn h1
  have hr : sgn r * sgn r = 1 ∧ (sgn r).natAbs = 1 := by cases r <;> simp [sgn]
  rw [Int.natAbs_mul, hr.2, one_mul] at hc hd
  have hc' : c = sgn r * sgn δ₀ * c.natAbs := by linear_combination sgn r * hc - c * hr.1
  have hd' : d = sgn r * sgn δ₁ * d.natAbs := by linear_combination sgn r * hd - d * hr.1
  have hn : ∀ x, sgn (!x) = -sgn x := fun x => by cases x <;> rfl
  by_cases hA : 0 ≤ sgn δ₀ * A
  · refine ⟨![true, r], ![δ₀, δ₁], hA, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sgn, cond_true, one_mul]
    exact ⟨ha, hb, hc', hd'⟩
  · refine ⟨![false, !r], ![!δ₀, !δ₁], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, hn]
      linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hn, neg_mul_neg,
        show sgn false = -1 from rfl]
      exact ⟨by linear_combination ha, by linear_combination hb, hc', hd'⟩

private theorem exists_base {A : ℤ} (hA : 0 ≤ A) (B : ℤ) :
    ∃ g, IsTwistImage g ∧ of 0 ^ A * of 1 ^ B = g := by
  lift A to ℕ using hA
  rcases A with - | n
  · exact ⟨_, .zpow B, by simp⟩
  have hp : syllableProd (posSyllables (replicate n 0 ++ [B])) =
      of 0 ^ ((n + 1 : ℕ) : ℤ) * of 1 ^ B := by
    rw [zpow_natCast, pow_succ]
    simp [posSyllables, syllableProd, syllableVal_true, mul_assoc]
  have hs : IsSpread (replicate n 0 ++ [B]) := .inr ⟨n, 0, B, perm_append_singleton B _⟩
  rcases le_or_gt 0 B with hB | hB
  · refine ⟨_, .pos _ (by simp) hs ?_, hp.symm⟩
    simp only [forall_mem_append, forall_mem_singleton]
    exact ⟨fun g hg => (eq_of_mem_replicate hg).ge, hB⟩
  · refine ⟨_, .posEnd (replicate n 0) (-B) (by omega) (by rwa [neg_neg])
      (fun g hg => (eq_of_mem_replicate hg).ge), ?_⟩
    rw [neg_neg, hp]

/-- An automorphism with a positive matrix up to signs is, up to conjugation, a product of the
substitutions between two changes of signs, the second one prescribed at the first letter. -/
private theorem exists_decomposition {P : FreeGroup (Fin 2) → Prop}
    (hX : ∀ g, P g → ∃ g', P g' ∧ IsConj (twistX g) g')
    (hA : ∀ g, P g → ∃ g', P g' ∧ IsConj (twistA g) g') :
    ∀ (φ : MulAut (FreeGroup (Fin 2))) (A : ℤ),
      (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs =
        (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs + 1 →
      ∃ (ε δ : Fin 2 → Bool) (ψ : MulAut (FreeGroup (Fin 2))) (u : FreeGroup (Fin 2)),
        0 ≤ sgn (δ 0) * A ∧ (∀ g, φ g = u * signFlip ε (ψ (signFlip δ g)) * u⁻¹) ∧
        ∀ g, P g → ∃ g', P g' ∧ IsConj (ψ g) g' := by
  intro φ A hN
  obtain ⟨ε, δ, hA', ha, hb, hc, hd⟩ := exists_signs (A := A) (det_expSum φ)
  obtain ⟨ψ, ⟨pa, pb, pc, pd⟩, hψ⟩ := exists_positive_aut hX hA _ _ _ _ hN
  set χ : MulAut (FreeGroup (Fin 2)) := signFlip ε * (ψ * signFlip δ) with hχ
  have hχof : ∀ j i, expSum i (χ (of j)) =
      sgn (ε i) * (expSum i (ψ (of j)) * sgn (δ j)) := fun j i => by
    rw [hχ, MulAut.mul_apply, MulAut.mul_apply, expSum_signFlip, signFlip_of,
      show ψ (of j ^ (bif δ j then 1 else -1 : ℤ)) =
        ψ.toMonoidHom (of j ^ (bif δ j then 1 else -1 : ℤ)) from rfl, expSum_map]
    fin_cases j <;> simp [expSum_of_zpow, sgn]
  have hM : ∀ i, expSum i (φ (of 0)) = expSum i (χ (of 0)) ∧
      expSum i (φ (of 1)) = expSum i (χ (of 1)) := by
    intro i
    rw [hχof, hχof]
    fin_cases i
    · simp only [Fin.zero_eta, pa, pb]
      exact ⟨by linear_combination ha, by linear_combination hb⟩
    · simp only [Fin.mk_one, pc, pd]
      exact ⟨by linear_combination hc, by linear_combination hd⟩
  obtain ⟨u, hu⟩ := exists_eq_conj_of_abelianMap_eq (φ * χ⁻¹) fun g => by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    show expSum i ((φ * χ⁻¹) g) = expSum i g
    rw [MulAut.mul_apply, show φ (χ⁻¹ g) = φ.toMonoidHom (χ⁻¹ g) from rfl, expSum_map]
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, (hM i).1, (hM i).2]
    simpa using (expSum_map χ.toMonoidHom (χ⁻¹ g) i).symm
  have hφ : ∀ g, φ g = u * χ g * u⁻¹ := fun g => by simpa using hu (χ g)
  exact ⟨ε, δ, ψ, u, hA', hφ, hψ⟩

private theorem exists_isTwistImage (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ) :
    ∃ ε g, IsTwistImage g ∧ IsConj (φ (of 0 ^ A * of 1 ^ B)) (signFlip ε g) := by
  suffices H : ∀ (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ),
      (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs =
        (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs + 1 →
      ∃ ε g, IsTwistImage g ∧ IsConj (φ (of 0 ^ A * of 1 ^ B)) (signFlip ε g) by
    rcases (show (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs =
          (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs + 1 ∨
        (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs =
          (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs + 1 by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul]
      have := det_expSum φ
      omega) with h | h
    · exact H φ A B h
    · have hex : exchange (of 0) = of 1 ∧ exchange (of 1) = of 0 := by decide
      obtain ⟨ε, g, hg, hc⟩ := H (φ * exchange) B A (by
        rw [MulAut.mul_apply, MulAut.mul_apply, hex.1, hex.2]
        exact h)
      refine ⟨ε, g, hg, IsConj.trans ?_ hc⟩
      rw [MulAut.mul_apply, _root_.map_mul exchange, _root_.map_zpow exchange,
        _root_.map_zpow exchange, hex.1, hex.2]
      exact φ.toMonoidHom.map_isConj (isConj_mul_comm _ _)
  intro φ A B hN
  obtain ⟨ε, δ, ψ, u, hA, hφ, hψ⟩ := exists_decomposition
    (P := IsTwistImage) (fun _ hg => hg.exists_isConj_twistX) (fun _ hg => hg.exists_isConj_twistA)
    φ A hN
  obtain ⟨g₀, hg₀, he⟩ := exists_base hA (sgn (δ 1) * B)
  obtain ⟨g, hg, hgc⟩ := hψ g₀ hg₀
  refine ⟨ε, g, hg, ?_⟩
  refine IsConj.trans (isConj_iff.2 ⟨u⁻¹, ?_⟩) ((signFlip ε).toMonoidHom.map_isConj hgc)
  rw [hφ, _root_.map_mul (signFlip δ), _root_.map_zpow (signFlip δ), _root_.map_zpow (signFlip δ),
    signFlip_of, signFlip_of, ← zpow_mul, ← zpow_mul, ← he]
  simp [mul_assoc, sgn]

/-! ### The shape of the forms -/

private theorem gapShape_const (b : Bool) {s : List (Bool × ℤ)} (hs : ∀ p ∈ s, p.1 = b)
    (h : IsSpread (s.map Prod.snd)) : GapShape s ∧ IsTight s := by
  have he : ∀ q ∈ s.cyclicPairs, q.1.1 = q.2.1 := fun q hq => by
    rw [hs _ (mem_of_mem_cyclicPairs hq).1, hs _ (mem_of_mem_cyclicPairs hq).2]
  refine ⟨⟨fun q hq hne => absurd (he q hq) hne, ?_, fun _ => h⟩, fun q hq _ => he q hq⟩
  rintro ⟨p, hp, hpt⟩ ⟨p', hp', hpf⟩
  rw [hs p hp] at hpt
  rw [hs p' hp', hpt] at hpf
  exact absurd hpf (by simp)

private theorem cyclicPairs_eq {α : Type*} {l : List α} {a : α} (h : l.head? = some a) :
    l.cyclicPairs = l.succPairs a := by
  obtain ⟨t, rfl⟩ := head?_eq_some_iff.1 h
  rfl

private theorem fst_of_mem_posSyllables {p : List ℤ} {q : Bool × ℤ} (h : q ∈ posSyllables p) :
    q.1 = true ∧ q.2 ∈ p := by
  obtain ⟨g, hg, rfl⟩ := mem_map.1 h
  exact ⟨rfl, hg⟩

private theorem fst_of_mem_negSyllables {p : List ℤ} {q : Bool × ℤ} (h : q ∈ negSyllables p) :
    q.1 = false ∧ -q.2 ∈ p := by
  obtain ⟨g, hg, rfl⟩ := mem_map.1 h
  exact ⟨rfl, by simpa using hg⟩

/-- In a mixed form each gap after a change of sign is `-1`. -/
private theorem mem_cyclicPairs_mixedSyllables {p h : List ℤ} {q : (Bool × ℤ) × Bool × ℤ}
    (hq : q ∈ (mixedSyllables p h).cyclicPairs) :
    q.1.1 ≠ q.2.1 ∧ q.1.2 = -1 ∨
      q.1.1 = q.2.1 ∧ (bif q.1.1 then q.1.2 else -q.1.2) ∈ p ++ h := by
  obtain ⟨r, hr, hr1⟩ : ∃ r, (mixedSyllables p h).head? = some r ∧ r.1 = true := by
    cases p <;> simp [mixedSyllables, posSyllables]
  rw [cyclicPairs_eq hr, mixedSyllables, succPairs_append, mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨h1, h2⟩ := mem_of_mem_succPairs hq
    obtain ⟨e1, g1⟩ := fst_of_mem_posSyllables h1
    have e2 : q.2.1 = true := by
      rcases mem_append.1 h2 with h2 | h2
      · exact (fst_of_mem_posSyllables h2).1
      · rw [mem_singleton.1 h2]
    exact .inr ⟨e1.trans e2.symm, by simp [e1, g1]⟩
  · have hend : ∀ {l : List (Bool × ℤ)}, (∀ x ∈ l, x.1 = false ∧ -x.2 ∈ p ++ h) →
        q ∈ (l ++ [(false, -1)]).succPairs r →
        q.1.1 ≠ q.2.1 ∧ q.1.2 = -1 ∨
          q.1.1 = q.2.1 ∧ (bif q.1.1 then q.1.2 else -q.1.2) ∈ p ++ h := by
      intro l hl hq
      rw [succPairs_append, mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨h1, h2⟩ := mem_of_mem_succPairs hq
        obtain ⟨e1, g1⟩ := hl _ h1
        have e2 : q.2.1 = false := by
          rcases mem_append.1 h2 with h2 | h2
          · exact (hl _ h2).1
          · rw [mem_singleton.1 h2]
        exact .inr ⟨e1.trans e2.symm, by simpa [e1] using g1⟩
      · obtain rfl : q = ((false, -1), r) := by simpa [succPairs] using hq
        exact .inl ⟨by simp [hr1], rfl⟩
    have hneg : ∀ x ∈ negSyllables h, x.1 = false ∧ -x.2 ∈ p ++ h := fun x hx =>
      ⟨(fst_of_mem_negSyllables hx).1, mem_append_right _ (fst_of_mem_negSyllables hx).2⟩
    obtain ⟨t, u, htu, hu⟩ : ∃ t u, negSyllables h ++ [(false, -1)] = t :: u ∧ t.1 = false := by
      cases h <;> simp [negSyllables]
    rw [htu, succPairs, ← htu] at hq
    rcases mem_cons.1 hq with rfl | hq
    · exact .inl ⟨by simp [hu], rfl⟩
    · exact hend hneg hq

private theorem IsTwistImage.exists_syllables {g : FreeGroup (Fin 2)} (hg : IsTwistImage g) :
    (∃ n : ℤ, g = of 1 ^ n) ∨ ∃ t, g = syllableProd t ∧ GapShape t ∧ IsTight t := by
  have hc : ∀ c : List ℤ, IsSpread c →
      GapShape (posSyllables c) ∧ IsTight (posSyllables c) := fun c hc =>
    gapShape_const true (fun _ h => (fst_of_mem_posSyllables h).1)
      (by simpa [posSyllables, Function.comp_def] using hc)
  cases hg with
  | zpow n => exact .inl ⟨n, rfl⟩
  | pos c hne hs h => exact .inr ⟨_, rfl, hc c hs⟩
  | posEnd p j hj hs h => exact .inr ⟨_, rfl, hc _ hs⟩
  | neg c hne hs h =>
    exact .inr ⟨_, rfl, gapShape_const false (fun _ h => (fst_of_mem_negSyllables h).1)
      (by simpa [negSyllables, Function.comp_def] using hs.map_neg)⟩
  | mixed p h k hk hpk =>
    refine .inr ⟨_, rfl, ⟨fun q hq hne => ?_, fun _ _ => ⟨k, fun q hq he => ?_⟩, fun hall => ?_⟩,
      fun q hq h0 => ?_⟩
    · rcases mem_cyclicPairs_mixedSyllables hq with ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [h1]; rfl
      · exact absurd h1 hne
    · rcases mem_cyclicPairs_mixedSyllables hq with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact absurd he h1
      · exact hpk _ h1
    · exact absurd (hall (true, -1) (by simp [mixedSyllables]) (false, -1)
        (by simp [mixedSyllables])) (by simp)
    · rcases mem_cyclicPairs_mixedSyllables hq with ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [h1] at h0; exact absurd h0 (by norm_num)
      · exact h1

/-- A change of signs keeps syllables tight. -/
theorem IsTight.map_flip {s : List (Bool × ℤ)} (hs : IsTight s) (ε : Fin 2 → Bool) :
    IsTight (s.map fun p => (bif ε 0 then p.1 else !p.1, bif ε 1 then p.2 else -p.2)) := by
  intro q hq h0
  rw [cyclicPairs_map, mem_map] at hq
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
  have h0' : a.2 = 0 := by cases h1 : ε 1 <;> simpa [h1] using h0
  simp [show a.1 = b.1 from hs _ hab h0']

/-- A change of signs keeps the shape of the gaps. -/
theorem GapShape.map_flip {s : List (Bool × ℤ)} (h : GapShape s) (ε : Fin 2 → Bool) :
    GapShape (s.map fun p => (bif ε 0 then p.1 else !p.1, bif ε 1 then p.2 else -p.2)) := by
  constructor
  · intro q hq hne
    rw [cyclicPairs_map, mem_map] at hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
    have := h.opposite _ hab fun e => hne (by simp [show a.1 = b.1 from e])
    cases h1 : ε 1 <;> simpa [h1] using this
  · intro ht hf
    obtain ⟨⟨pt, hpt⟩, pf, hpf⟩ : (∃ p ∈ s, p.1 = true) ∧ ∃ p ∈ s, p.1 = false := by
      cases h0 : ε 0 <;> simp_all
    obtain ⟨k, hk⟩ := h.window ⟨pt, hpt⟩ ⟨pf, hpf⟩
    refine ⟨bif ε 0 == ε 1 then k else -(k + 1), fun q hq he => ?_⟩
    rw [cyclicPairs_map, mem_map] at hq
    obtain ⟨⟨⟨a, g⟩, b⟩, hab, rfl⟩ := hq
    have hab' : a = b.1 := by cases h0 : ε 0 <;> simpa [h0] using he
    have := hk _ hab hab'
    cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases a <;> simp_all <;> omega
  · intro hall
    have hs : ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1 := fun p hp p' hp' => by
      have := hall _ (mem_map_of_mem hp) _ (mem_map_of_mem hp')
      cases h0 : ε 0 <;> simpa [h0] using this
    cases h1 : ε 1
    · simpa [h1, Function.comp_def] using (h.spread hs).map_neg
    · simpa [h1, Function.comp_def] using h.spread hs

/-- A rotation keeps the shape of the gaps. -/
theorem GapShape.of_isRotated {s t : List (Bool × ℤ)} (h : GapShape t) (hr : t.IsRotated s) :
    GapShape s := by
  have hp := cyclicPairs_perm_of_isRotated hr
  have hm : ∀ p, p ∈ s ↔ p ∈ t := fun p => hr.perm.mem_iff.symm
  refine ⟨fun q hq => h.opposite q (hp.mem_iff.1 hq), ?_, fun hall => ?_⟩
  · rintro ⟨p, hp1, hp2⟩ ⟨p', hp1', hp2'⟩
    obtain ⟨k, hk⟩ := h.window ⟨p, (hm p).1 hp1, hp2⟩ ⟨p', (hm p').1 hp1', hp2'⟩
    exact ⟨k, fun q hq => hk q (hp.mem_iff.1 hq)⟩
  · exact (h.spread fun p hp p' hp' => hall p ((hm p).2 hp) p' ((hm p').2 hp')).of_perm
      (hr.perm.symm.map _)

/-- **The gaps of the orbit of `x ^ A * y ^ B`**: if tight syllables are conjugate to the image of
`x ^ A * y ^ B` under an automorphism, a gap between opposite signs is `±1`, with both signs the
signed gaps between equal signs take two adjacent values, and with one sign the gaps lie in an
interval of length two or all but one are equal. -/
theorem gapShape_of_isConj (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ) {s : List (Bool × ℤ)}
    (hs : IsTight s) (h : IsConj (syllableProd s) (φ (of 0 ^ A * of 1 ^ B))) : GapShape s := by
  obtain ⟨ε, g, hg, hc⟩ := exists_isTwistImage φ A B
  have hsg := h.trans hc
  rcases hg.exists_syllables with ⟨n, rfl⟩ | ⟨t, rfl, ht, htt⟩
  · rw [_root_.map_zpow, signFlip_of, ← zpow_mul] at hsg
    rw [eq_nil_of_isConj_zpow hs hsg]
    refine ⟨fun q hq => ?_, fun ⟨p, hp, _⟩ => ?_, fun _ => .inl fun a ha => ?_⟩
    · simp [cyclicPairs] at hq
    · simp at hp
    · simp at ha
  · rw [signFlip_syllableProd] at hsg
    exact (ht.map_flip ε).of_isRotated
      (isRotated_of_isConj_syllableProd hs (htt.map_flip ε) hsg).symm

private theorem IsTwistImage.exists_signs {g : FreeGroup (Fin 2)} (hg : IsTwistImage g) :
    (∃ n : ℤ, g = of 1 ^ n) ∨ ∃ t a b, g = syllableProd t ∧ IsTight t ∧
      t.map Prod.fst = replicate a true ++ replicate b false := by
  have hpos : ∀ c : List ℤ, (posSyllables c).map Prod.fst = replicate c.length true := fun c => by
    simp [posSyllables, Function.comp_def, List.map_const']
  have hneg : ∀ c : List ℤ, (negSyllables c).map Prod.fst = replicate c.length false := fun c => by
    simp [negSyllables, Function.comp_def, List.map_const']
  have hc : ∀ c : List ℤ, IsTight (posSyllables c) ∧
      (posSyllables c).map Prod.fst = replicate c.length true ++ replicate 0 false := fun c =>
    ⟨fun q hq _ => by
      rw [(fst_of_mem_posSyllables (mem_of_mem_cyclicPairs hq).1).1,
        (fst_of_mem_posSyllables (mem_of_mem_cyclicPairs hq).2).1], by simp [hpos]⟩
  cases hg with
  | zpow n => exact .inl ⟨n, rfl⟩
  | pos c hne hs h => exact .inr ⟨_, _, _, rfl, hc c⟩
  | posEnd p j hj hs h => exact .inr ⟨_, _, _, rfl, hc _⟩
  | neg c hne hs h =>
    refine .inr ⟨_, 0, c.length, rfl, fun q hq _ => ?_, by simp [hneg]⟩
    rw [(fst_of_mem_negSyllables (mem_of_mem_cyclicPairs hq).1).1,
      (fst_of_mem_negSyllables (mem_of_mem_cyclicPairs hq).2).1]
  | mixed p h k hk hpk =>
    refine .inr ⟨_, p.length + 1, h.length + 1, rfl, fun q hq h0 => ?_, ?_⟩
    · rcases mem_cyclicPairs_mixedSyllables hq with ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [h1] at h0; exact absurd h0 (by norm_num)
      · exact h1
    · simp [mixedSyllables, hpos, hneg, replicate_succ', append_assoc]

/-- **The signs of the orbit of `x ^ A * y ^ B`** form, cyclically, at most two blocks. -/
theorem exists_isRotated_signs_of_isConj (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ A * of 1 ^ B))) :
    ∃ a b, (s.map Prod.fst).IsRotated (replicate a true ++ replicate b false) := by
  obtain ⟨ε, g, hg, hc⟩ := exists_isTwistImage φ A B
  have hsg := h.trans hc
  rcases hg.exists_signs with ⟨n, rfl⟩ | ⟨t, a, b, rfl, htt, ht⟩
  · rw [_root_.map_zpow, signFlip_of, ← zpow_mul] at hsg
    exact ⟨0, 0, by simp [eq_nil_of_isConj_zpow hs hsg]⟩
  rw [signFlip_syllableProd] at hsg
  have hr := (isRotated_of_isConj_syllableProd hs (htt.map_flip ε) hsg).map Prod.fst
  replace hr : (s.map Prod.fst).IsRotated
      ((t.map Prod.fst).map fun e => bif ε 0 then e else !e) := by
    simpa [map_map, Function.comp_def] using hr
  rw [ht] at hr
  cases h0 : ε 0
  · exact ⟨b, a, hr.trans (by simpa [h0] using isRotated_append)⟩
  · exact ⟨a, b, by simpa [h0] using hr⟩

/-! ### The orbit of the commutator of `x ^ n` and `y` -/

/-- Two blocks of equal signs, each ending in the signed gap `τ`. -/
private def blockSyllables (p h : List ℤ) (τ : ℤ) : List (Bool × ℤ) :=
  posSyllables (p ++ [τ]) ++ negSyllables (h ++ [τ])

/-- The two forms of the images of the commutator under the two substitutions. -/
private inductive IsCommutatorImage : FreeGroup (Fin 2) → Prop
  | pair (a : ℕ) (ha : 0 < a) : IsCommutatorImage (syllableProd [(true, ↑a), (false, -↑a)])
  | blocks (p h : List ℤ) (k : ℤ) (hk : 0 ≤ k) (hpk : ∀ g ∈ p ++ h, g = k ∨ g = k + 1) :
      IsCommutatorImage (syllableProd (blockSyllables p h 1))

private theorem IsCommutatorImage.exists_isConj_twistX {g : FreeGroup (Fin 2)}
    (hg : IsCommutatorImage g) : ∃ g', IsCommutatorImage g' ∧ IsConj (twistX g) g' := by
  cases hg with
  | pair a ha =>
    refine ⟨_, .pair a ha, ?_⟩
    simp only [syllableProd_cons, syllableProd_nil, syllableVal_true, syllableVal_false, mul_one,
      _root_.map_mul, _root_.map_inv, _root_.map_zpow, twistX_of.1, twistX_of.2]
    exact isConj_iff.2 ⟨1, by group⟩
  | blocks p h k hk hpk =>
    refine ⟨_, .blocks (p.map (· + 1)) (h.map (· + 1)) (k + 1) (by linarith) ?_, ?_⟩
    · rw [← map_append]
      simpa only [forall_mem_map, add_left_inj] using hpk
    · have e1 : ∀ c : List ℤ, syllableProd (posSyllables (c ++ [1])) =
          syllableProd (posSyllables c) * (of 0 * of 1) := fun c => by
        simp [posSyllables, syllableVal_true]
      have e2 : ∀ c : List ℤ, syllableProd (negSyllables (c ++ [1])) =
          syllableProd (negSyllables c) * ((of 0)⁻¹ * (of 1)⁻¹) := fun c => by
        simp [negSyllables, syllableVal_false]
      simp only [blockSyllables, syllableProd_append, e1, e2, _root_.map_mul, _root_.map_inv,
        twistX_pos, twistX_neg, twistX_of.1, twistX_of.2]
      exact isConj_iff.2 ⟨1, by group⟩

private theorem IsCommutatorImage.exists_isConj_twistA {g : FreeGroup (Fin 2)}
    (hg : IsCommutatorImage g) : ∃ g', IsCommutatorImage g' ∧ IsConj (twistA g) g' := by
  have e1 : ∀ c : List ℤ, syllableProd (posSyllables (c ++ [1])) =
      syllableProd (posSyllables c) * (of 0 * of 1) := fun c => by
    simp [posSyllables, syllableVal_true]
  have e2 : ∀ c : List ℤ, syllableProd (negSyllables (c ++ [1])) =
      syllableProd (negSyllables c) * ((of 0)⁻¹ * (of 1)⁻¹) := fun c => by
    simp [negSyllables, syllableVal_false]
  cases hg with
  | pair a ha =>
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    refine ⟨_, .blocks (replicate m 1) (replicate m 1) 0 le_rfl fun g hg => ?_, ?_⟩
    · simp only [mem_append, mem_replicate] at hg
      rcases hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact Or.inr rfl
    · rw [syllableProd_cons, syllableProd_cons, syllableProd_nil, mul_one, _root_.map_mul,
        twistA_syllableVal_true (by positivity), twistA_syllableVal_false (by positivity),
        blockSyllables, syllableProd_append, e1, e2, prod_posSyllables_ones,
        prod_negSyllables_ones, Int.toNat_natCast, ← pow_succ, ← pow_succ]
      simp only [posSyllables, negSyllables, map_append, map_cons, map_nil, syllableProd_append,
        syllableProd_cons, syllableProd_nil, syllableVal_true, syllableVal_false, neg_zero,
        zpow_zero, mul_one, ← prod_posSyllables_ones, ← prod_negSyllables_ones]
      exact isConj_iff.2 ⟨1, by group⟩
  | blocks p h k hk hpk =>
    have hpos : ∀ g ∈ p ++ h, 0 ≤ g := fun g hg => by rcases hpk g hg with rfl | rfl <;> linarith
    obtain ⟨h', hh', e3⟩ : ∃ h', (∀ g ∈ h', g = 0 ∨ g = 1) ∧
        of 0 * syllableProd (negSyllables (spreadNeg h)) * (of 0)⁻¹ =
          syllableProd (negSyllables h') := by
      rcases h with - | ⟨g, t⟩
      · exact ⟨[], by simp, by simp [negSyllables, spreadNeg]⟩
      refine ⟨replicate g.toNat 1 ++ spreadNeg t ++ [0], fun e he => ?_, ?_⟩
      · simp only [mem_append, mem_replicate, mem_singleton] at he
        rcases he with (⟨-, rfl⟩ | he) | rfl
        · exact .inr rfl
        · exact mem_spreadNeg he
        · exact .inl rfl
      · rw [show spreadNeg (g :: t) = 0 :: (replicate g.toNat 1 ++ spreadNeg t) by
          simp [spreadNeg]]
        simp [negSyllables, syllableVal_false, mul_assoc]
    refine ⟨_, .blocks (spreadPos p) h' 0 le_rfl ?_, ?_⟩
    · simp only [mem_append]
      rintro g (hg | hg)
      · simpa using mem_spreadPos hg
      · simpa using hh' g hg
    · simp only [blockSyllables, syllableProd_append, e1, e2, _root_.map_mul, _root_.map_inv,
        twistA_pos fun g hg => hpos g (mem_append_left _ hg),
        twistA_neg fun g hg => hpos g (mem_append_right _ hg), twistA_of.1, twistA_of.2, ← e3]
      exact isConj_iff.2 ⟨1, by group⟩

private theorem inv_syllableProd_pos (p : List ℤ) :
    (syllableProd (posSyllables p) * of 0)⁻¹ =
      syllableProd (negSyllables p.reverse) * (of 0)⁻¹ := by
  induction p with
  | nil => simp [posSyllables, negSyllables]
  | cons g p ih =>
    simp only [posSyllables, map_cons, syllableProd_cons, mul_assoc, mul_inv_rev] at ih ⊢
    rw [← mul_assoc, ih]
    simp [negSyllables, syllableVal_true, syllableVal_false, mul_assoc]

private theorem inv_syllableProd_neg (p : List ℤ) :
    (syllableProd (negSyllables p) * (of 0)⁻¹)⁻¹ =
      syllableProd (posSyllables p.reverse) * of 0 := by
  rw [inv_eq_iff_eq_inv, inv_syllableProd_pos, reverse_reverse]

private theorem isConj_inv_pair (a : ℤ) :
    IsConj (syllableProd [(true, a), (false, -a)])⁻¹ (syllableProd [(true, -a), (false, a)]) := by
  simp only [syllableProd_cons, syllableProd_nil, syllableVal_true, syllableVal_false, mul_one]
  exact isConj_iff.2 ⟨of 1 ^ (-a), by group⟩

private theorem isConj_inv_blocks (p h : List ℤ) (τ : ℤ) :
    IsConj (syllableProd (blockSyllables p h τ))⁻¹
      (syllableProd (blockSyllables h.reverse p.reverse (-τ))) := by
  have e1 : ∀ (c : List ℤ) σ, syllableProd (posSyllables (c ++ [σ])) =
      syllableProd (posSyllables c) * of 0 * of 1 ^ σ := fun c σ => by
    simp [posSyllables, syllableVal_true, mul_assoc]
  have e2 : ∀ (c : List ℤ) σ, syllableProd (negSyllables (c ++ [σ])) =
      syllableProd (negSyllables c) * (of 0)⁻¹ * of 1 ^ (-σ) := fun c σ => by
    simp [negSyllables, syllableVal_false, mul_assoc]
  rw [blockSyllables, blockSyllables, syllableProd_append, syllableProd_append, e1, e1, e2, e2,
    mul_inv_rev, mul_inv_rev (syllableProd (negSyllables h) * (of 0)⁻¹),
    mul_inv_rev (syllableProd (posSyllables p) * of 0), inv_syllableProd_pos, inv_syllableProd_neg]
  exact isConj_iff.2 ⟨of 1 ^ (-τ), by group⟩

/-- The tight two-block forms. -/
private theorem IsCommutatorImage.exists_syllables {g : FreeGroup (Fin 2)}
    (hg : IsCommutatorImage g) (ε : Fin 2 → Bool) (inv : Bool) :
    ∃ t, IsConj (signFlip ε (bif inv then g⁻¹ else g)) (syllableProd t) ∧ IsTight t ∧
      ((∃ (p h : List ℤ) (k τ : ℤ), (τ = 1 ∨ τ = -1) ∧ (∀ g ∈ p ++ h, g = k ∨ g = k + 1) ∧
          t.IsRotated (blockSyllables p h τ)) ∨
        ∃ a, t.IsRotated [(true, a), (false, -a)]) := by
  have htight : ∀ (p h : List ℤ) (τ : ℤ), τ ≠ 0 → IsTight (blockSyllables p h τ) := by
    intro p h τ hτ q hq h0
    obtain ⟨r, hr, hr1⟩ : ∃ r, (blockSyllables p h τ).head? = some r ∧ r.1 = true := by
      cases p <;> simp [blockSyllables, posSyllables]
    obtain ⟨r', t, ht, hr'⟩ : ∃ r' t, negSyllables (h ++ [τ]) = r' :: t ∧ r'.1 = false := by
      cases h <;> simp [negSyllables]
    rw [cyclicPairs_eq hr, blockSyllables, ht, succPairs_append, ← ht, mem_append] at hq
    rcases hq with hq | hq
    · rw [show posSyllables (p ++ [τ]) = posSyllables p ++ [(true, τ)] by simp [posSyllables],
        succPairs_append, mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨h1, h2⟩ := mem_of_mem_succPairs hq
        rw [(fst_of_mem_posSyllables h1).1]
        rcases mem_append.1 h2 with h2 | h2
        · rw [(fst_of_mem_posSyllables h2).1]
        · rw [mem_singleton.1 h2]
      · obtain rfl : q = ((true, τ), r') := by simpa [succPairs] using hq
        exact absurd h0 hτ
    · rw [show negSyllables (h ++ [τ]) = negSyllables h ++ [(false, -τ)] by simp [negSyllables],
        succPairs_append, mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨h1, h2⟩ := mem_of_mem_succPairs hq
        rw [(fst_of_mem_negSyllables h1).1]
        rcases mem_append.1 h2 with h2 | h2
        · rw [(fst_of_mem_negSyllables h2).1]
        · rw [mem_singleton.1 h2]
      · obtain rfl : q = ((false, -τ), r) := by simpa [succPairs] using hq
        exact absurd (neg_eq_zero.1 h0) hτ
  have hpair : ∀ a : ℤ, a ≠ 0 → IsTight [(true, a), (false, -a)] := by
    intro a ha q hq h0
    simp [cyclicPairs, succPairs] at hq
    rcases hq with rfl | rfl <;> simp [ha] at h0
  suffices H : ∃ t, IsConj (bif inv then g⁻¹ else g) (syllableProd t) ∧ IsTight t ∧
      ((∃ (p h : List ℤ) (k τ : ℤ), (τ = 1 ∨ τ = -1) ∧ (∀ g ∈ p ++ h, g = k ∨ g = k + 1) ∧
          t = blockSyllables p h τ) ∨ ∃ a, t = [(true, a), (false, -a)]) by
    obtain ⟨t, hc, ht, hform⟩ := H
    refine ⟨t.map (flipSyllable ε), ?_, ht.map_flip ε, ?_⟩
    · rw [← signFlip_syllableProd]
      exact (signFlip ε).toMonoidHom.map_isConj hc
    rcases hform with ⟨p, h, k, τ, hτ, hk, rfl⟩ | ⟨a, rfl⟩
    · refine .inl ?_
      have hneg : ∀ g : ℤ, g ∈ p.map (- ·) ++ h.map (- ·) → g = -(k + 1) ∨ g = -(k + 1) + 1 := by
        rw [← map_append]
        simp only [forall_mem_map]
        intro g hg
        rcases hk g hg with rfl | rfl <;> [right; left] <;> ring
      have hmap : ∀ c : List ℤ, (posSyllables c).map (flipSyllable ε) =
          (if ε 0 then posSyllables else negSyllables)
            (c.map fun g => bif ε 0 == ε 1 then g else -g) ∧
          (negSyllables c).map (flipSyllable ε) =
            (if ε 0 then negSyllables else posSyllables)
              (c.map fun g => bif ε 0 == ε 1 then g else -g) := fun c => by
        cases h0 : ε 0 <;> cases h1 : ε 1 <;>
          simp [flipSyllable, h0, h1, posSyllables, negSyllables, Function.comp_def]
      rw [blockSyllables, map_append, (hmap _).1, (hmap _).2]
      cases h0 : ε 0 <;> cases h1 : ε 1
      · refine ⟨h, p, k, τ, hτ, fun g hg => hk g (perm_append_comm.mem_iff.1 hg), ?_⟩
        simp only [Bool.false_eq_true, ite_false, BEq.rfl, cond_true, map_id']
        exact isRotated_append
      · refine ⟨h.map (- ·), p.map (- ·), -(k + 1), -τ, by omega,
          fun g hg => hneg g (perm_append_comm.mem_iff.1 hg), ?_⟩
        simp only [Bool.false_eq_true, ite_false, show (false == true) = false from rfl, cond_false,
          map_append, map_cons, map_nil]
        exact isRotated_append
      · refine ⟨p.map (- ·), h.map (- ·), -(k + 1), -τ, by omega, hneg, ?_⟩
        simp only [ite_true, show (true == false) = false from rfl, cond_false, map_append,
          map_cons, map_nil]
        exact IsRotated.refl _
      · refine ⟨p, h, k, τ, hτ, hk, ?_⟩
        simp only [ite_true, BEq.rfl, cond_true, map_id']
        exact IsRotated.refl _
    · refine .inr ?_
      cases h0 : ε 0 <;> cases h1 : ε 1
      · exact ⟨a, 1, by simp [flipSyllable, h0, h1]⟩
      · exact ⟨-a, 1, by simp [flipSyllable, h0, h1]⟩
      · exact ⟨-a, 0, by simp [flipSyllable, h0, h1]⟩
      · exact ⟨a, 0, by simp [flipSyllable, h0, h1]⟩
  cases hg with
  | pair a ha =>
    cases inv
    · exact ⟨_, IsConj.refl _, hpair a (by omega), .inr ⟨a, rfl⟩⟩
    · refine ⟨_, isConj_inv_pair a, ?_, .inr ⟨-a, by simp⟩⟩
      simpa using hpair (-a) (by omega)
  | blocks p h k hk hpk =>
    cases inv
    · exact ⟨_, IsConj.refl _, htight p h 1 one_ne_zero, .inl ⟨p, h, k, 1, .inl rfl, hpk, rfl⟩⟩
    · refine ⟨_, isConj_inv_blocks p h 1, htight _ _ _ (by norm_num),
        .inl ⟨h.reverse, p.reverse, k, -1, .inr rfl, fun g hg => hpk g ?_, rfl⟩⟩
      simp only [mem_append, mem_reverse] at hg ⊢
      exact hg.symm

/-- **The syllables of the orbit of the commutator of `x ^ n` and `y`**: if tight syllables are
conjugate to an image of it under an automorphism, then, cyclically, a block of sign `+` is
followed by one of sign `-`, the signed gaps inside the blocks take two adjacent values and each
block ends in the signed gap `τ = ±1`, or there are just the two syllables `(+, a)`, `(-, -a)`. -/
theorem exists_isRotated_of_isConj_commutator (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ}
    (hn : n ≠ 0) {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) :
    (∃ (p q : List ℤ) (k τ : ℤ), (τ = 1 ∨ τ = -1) ∧ (∀ g ∈ p ++ q, g = k ∨ g = k + 1) ∧
        s.IsRotated ((p ++ [τ]).map (fun g => (true, g)) ++
          (q ++ [τ]).map (fun g => (false, -g)))) ∨
      ∃ a, s.IsRotated [(true, a), (false, -a)] := by
  set K : FreeGroup (Fin 2) → Prop := fun w =>
    ∃ (c : FreeGroup (Fin 2)) (e : Bool), IsCommutatorImage c ∧ IsConj w (bif e then c⁻¹ else c)
  have hK : ∀ (w : FreeGroup (Fin 2)) (e : Bool), K w → K (bif e then w⁻¹ else w) := by
    rintro w e ⟨c, e', hc, hw⟩
    cases e
    · exact ⟨c, e', hc, hw⟩
    refine ⟨c, !e', hc, ?_⟩
    obtain ⟨u, hu⟩ := isConj_iff.1 hw
    refine isConj_iff.2 ⟨u, ?_⟩
    have hu' := congrArg (·⁻¹) hu
    cases e' <;> simpa [mul_assoc] using hu'
  -- the two signs of a commutator give the commutator or its inverse
  have hflip : ∀ (u v : FreeGroup (Fin 2)) (m : ℕ) (d d' : Bool),
      ∃ e : Bool, IsConj
        ((u ^ sgn d) ^ (m : ℤ) * v ^ sgn d' * ((u ^ sgn d) ^ (m : ℤ))⁻¹ * (v ^ sgn d')⁻¹)
        (bif e then (u ^ (m : ℤ) * v * (u ^ (m : ℤ))⁻¹ * v⁻¹)⁻¹
          else u ^ (m : ℤ) * v * (u ^ (m : ℤ))⁻¹ * v⁻¹) := by
    intro u v m d d'
    cases d <;> cases d' <;>
      [refine ⟨false, ?_⟩; refine ⟨true, ?_⟩; refine ⟨true, ?_⟩; refine ⟨false, ?_⟩] <;>
      simp only [sgn, cond_true, cond_false, zpow_one, zpow_neg, inv_zpow, inv_inv]
    · exact isConj_iff.2 ⟨v * u ^ (m : ℤ), by group⟩
    · exact isConj_iff.2 ⟨u ^ (m : ℤ), by group⟩
    · exact isConj_iff.2 ⟨v, by group⟩
    · exact IsConj.refl _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n.natAbs = m + 1 :=
    ⟨n.natAbs - 1, by have := Int.natAbs_pos.2 hn; omega⟩
  -- the commutator and the one with the letters exchanged
  set u := (of 0 : FreeGroup (Fin 2)) ^ ((m + 1 : ℕ) : ℤ) with hu
  set c₀ : FreeGroup (Fin 2) := u * of 1 * u⁻¹ * (of 1)⁻¹ with hc₀
  set v := (of 1 : FreeGroup (Fin 2)) ^ ((m + 1 : ℕ) : ℤ) with hv
  set c₁ : FreeGroup (Fin 2) := v * of 0 * v⁻¹ * (of 0)⁻¹ with hc₁
  have hb₀ : K c₀ := by
    refine ⟨_, false, .blocks (replicate m 0) (replicate m 0) 0 le_rfl fun g hg => ?_, ?_⟩
    · simp only [mem_append, mem_replicate] at hg
      rcases hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact Or.inl rfl
    · have e1 : syllableProd (posSyllables (replicate m 0 ++ [1])) = of 0 ^ (m + 1) * of 1 := by
        simp [posSyllables, syllableProd, syllableVal_true, pow_succ, mul_assoc]
      have e2 : syllableProd (negSyllables (replicate m 0 ++ [1])) =
          (of 0 ^ (m + 1))⁻¹ * (of 1)⁻¹ := by
        simp [negSyllables, syllableProd, syllableVal_false, ← inv_pow, pow_succ, mul_assoc]
        rw [← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ']
      rw [cond_false, hc₀, hu, zpow_natCast, blockSyllables, syllableProd_append, e1, e2]
      simp only [mul_assoc]
      exact IsConj.refl _
  have hb₁ : K c₁ := by
    refine ⟨_, true, .pair (m + 1) (by omega), ?_⟩
    simp only [cond_true, hc₁, hv, syllableProd_cons, syllableProd_nil, syllableVal_true,
      syllableVal_false]
    exact isConj_iff.2 ⟨1, by group⟩
  -- every image
  have main : ∀ (φ : MulAut (FreeGroup (Fin 2))),
      (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs =
        (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs + 1 →
      ∀ c, c = c₀ ∨ c = c₁ → ∃ ε g, K g ∧ IsConj (φ c) (signFlip ε g) := by
    intro φ hN c hc
    obtain ⟨ε, δ, ψ, w, -, hφ, hψ⟩ := exists_decomposition (P := IsCommutatorImage)
      (fun _ hg => hg.exists_isConj_twistX) (fun _ hg => hg.exists_isConj_twistA) φ 0 hN
    obtain ⟨hcK, e, he⟩ : K c ∧ ∃ e : Bool,
        IsConj (signFlip δ c) (bif e then c⁻¹ else c) := by
      rcases hc with rfl | rfl
      · refine ⟨hb₀, ?_⟩
        simpa [hc₀, hu, signFlip_of, sgn] using hflip (of 0) (of 1) (m + 1) (δ 0) (δ 1)
      · refine ⟨hb₁, ?_⟩
        simpa [hc₁, hv, signFlip_of, sgn] using hflip (of 1) (of 0) (m + 1) (δ 1) (δ 0)
    obtain ⟨g, e', hg, hge⟩ := hK c e hcK
    obtain ⟨g', hg', hgg⟩ := hψ g hg
    have hg'' : IsConj (ψ (bif e' then g⁻¹ else g)) (bif e' then g'⁻¹ else g') := by
      cases e'
      · exact hgg
      obtain ⟨z, hz⟩ := isConj_iff.1 hgg
      exact isConj_iff.2 ⟨z, by simp [← hz, mul_assoc]⟩
    refine ⟨ε, bif e' then g'⁻¹ else g', ⟨g', e', hg', IsConj.refl _⟩, ?_⟩
    exact (isConj_iff.2 ⟨w⁻¹, by rw [hφ]; simp [mul_assoc]⟩).trans
      ((signFlip ε).toMonoidHom.map_isConj ((ψ.toMonoidHom.map_isConj (he.trans hge)).trans hg''))
  obtain ⟨e, he⟩ : ∃ e : Bool, IsConj (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)
      (bif e then c₀⁻¹ else c₀) := by
    obtain ⟨e, he⟩ := hflip (of 0) (of 1) (m + 1) (decide (0 ≤ n)) true
    refine ⟨e, ?_⟩
    rw [← zpow_mul, show sgn (decide (0 ≤ n)) * ((m + 1 : ℕ) : ℤ) = n by
      rcases le_or_gt 0 n with h' | h' <;>
        simp only [h', decide_true, not_le.2, decide_false, sgn, cond_true, cond_false] <;>
        omega] at he
    simpa [sgn, hc₀, hu] using he
  obtain ⟨ε, g, hg, hc⟩ : ∃ ε g, K g ∧ IsConj (φ c₀) (signFlip ε g) := by
    rcases (show (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs =
          (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs + 1 ∨
        (expSum 0 (φ (of 1))).natAbs * (expSum 1 (φ (of 0))).natAbs =
          (expSum 0 (φ (of 0))).natAbs * (expSum 1 (φ (of 1))).natAbs + 1 by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul]
      have := det_expSum φ
      omega) with h' | h'
    · exact main φ h' c₀ (.inl rfl)
    · have hex : exchange (of 0) = of 1 ∧ exchange (of 1) = of 0 := by decide
      obtain ⟨ε, g, hg, hc⟩ := main (φ * exchange) (by
        rw [MulAut.mul_apply, MulAut.mul_apply, hex.1, hex.2]
        exact h') c₁ (.inr rfl)
      refine ⟨ε, g, hg, ?_⟩
      rwa [MulAut.mul_apply, show exchange c₁ = c₀ by
        simp [hc₀, hc₁, hu, hv, hex.1, hex.2]] at hc
  obtain ⟨g₂, e₂, hg₂, hge⟩ : K (bif e then g⁻¹ else g) := hK g e hg
  obtain ⟨t, hct, ht, hform⟩ := hg₂.exists_syllables ε e₂
  have hconj : IsConj (syllableProd s) (syllableProd t) := by
    refine h.trans ((φ.toMonoidHom.map_isConj he).trans (IsConj.trans ?_
      (((signFlip ε).toMonoidHom.map_isConj hge).trans hct)))
    cases e
    · exact hc
    obtain ⟨z, hz⟩ := isConj_iff.1 hc
    exact isConj_iff.2 ⟨z, by simp [← hz, mul_assoc]⟩
  have hrot := isRotated_of_isConj_syllableProd hs ht hconj
  rcases hform with ⟨p, q, k, τ, hτ, hk, hr⟩ | ⟨a, hr⟩
  · exact .inl ⟨p, q, k, τ, hτ, hk, hrot.trans hr⟩
  · exact .inr ⟨a, hrot.trans hr⟩

end FreeGroup
