/-
The entries of the braiding of symmetric powers in the state sum of the figure-eight knot.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightSum
import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding

/-!
# Diagonal entries of the braiding at a corner monomial

Let `x` have `n - a` boxes of the colour `0` and `a` boxes of a last colour `L`.  The entries of
the expansion of the braiding along the colours `1, …, L` are then single products, so the
diagonal entry at `(x, y)` is a power of `v` times `[y L, a]` and a `q`-Pochhammer product in
`n - y 0`.  The inverse braiding does not lower the path weight of its first output, and its entry
from `(b, top)` to `(top, b)` is a power of `v`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.symBraid_diag_corner`;
* `Homfly.SymColour.symBraidInv_apply_eq_zero`, `Homfly.SymColour.symBraidInv_apply_swap_top`.
-/

noncomputable section

open Finset MelvinMorton QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] {v : Kˣ}

/-- The product of two binomials of a choice in two steps. -/
theorem symBinom_mul_symBinom (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {p c s : ℕ} (hs : s ≤ c)
    (hc : c ≤ p) :
    symBinom v p s * symBinom v (p - s) (c - s) = symBinom v p c * symBinom v c s := by
  have hne : ∀ m : ℕ, qFact v (m : ℤ) ≠ 0 := fun m => by
    simpa using qFact_ne_zero v hv one_ne_zero (Nat.cast_nonneg m)
  have h := hne s
  have h1 := hne c
  have h2 := hne (p - s)
  have h3 := hne (c - s)
  simp only [symBinom_eq, ← Nat.cast_sub hs, ← Nat.cast_sub hc, ← Nat.cast_sub (hs.trans hc),
    ← Nat.cast_sub (show c - s ≤ p - s by omega), show p - s - (c - s) = p - c by omega,
    qFactInv_of_nonneg v (Nat.cast_nonneg _)]
  field_simp

/-- The binomial at the diagonal. -/
theorem symBinom_self (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (t : ℕ) : symBinom v t t = 1 := by
  rw [symBinom_eq_gaussBinom v hv, gaussBinom_self]
  simp

/-- The first output of the braiding keeps the colours of the second input. -/
theorem symBraid_apply_eq_zero_of_colour {i : ℕ} {b : ℕ →₀ ℕ} (hb : ∀ c, i < c → b c = 0)
    (a : ℕ →₀ ℕ) {p q : ℕ →₀ ℕ} {c : ℕ} (hc : i < c) (hp : p c ≠ 0) :
    symBraid v a b (p, q) = 0 := by
  suffices H : symBraid v a b ∈ Finsupp.supported K K
      {r : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | ∀ c, i < c → r.1 c = 0} by
    exact (Finsupp.mem_supported' K _).1 H _ fun h => hp (h c hc)
  clear hc hp
  induction h : pathWeight b using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    rw [symBraid]
    split_ifs with hb0
    · exact Finsupp.single_mem_supported K _ hb
    have hne := apply_lastStep_succ_ne_zero hb0
    set j := lastStep b
    have hj : j < i := by
      by_contra hji
      exact hne (hb _ (by omega))
    have hb' : ∀ c, i < c → raiseMono j b c = 0 := fun c hc => by
      have := hb c hc
      rw [raiseMono_apply]
      split_ifs <;> omega
    have hlt : pathWeight (raiseMono j b) < d := h ▸ pathWeight_raiseMono_lt hne
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_
      (Submodule.smul_mem _ _ (ih _ hlt hb' _ rfl)))
    rw [← Finsupp.sum_single (symBraid v a (raiseMono j b)), Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hr' : ∀ c, i < c → r.1 c = 0 := ih _ hlt hb' a rfl hr
    rw [lowerPair_single]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _ ?_))
      (Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _ hr'))
    intro c hc
    have := hr' c hc
    show lowerMono j r.1 c = 0
    rw [lowerMono_apply]
    split_ifs <;> omega

/-- Lowering does not decrease the path weight. -/
theorem pathWeight_lt_lowerMono {i : ℕ} {a : ℕ →₀ ℕ} (h : a i ≠ 0) :
    pathWeight a < pathWeight (lowerMono i a) := by
  have := pathWeight_raiseMono_lt (i := i) (a := lowerMono i a)
    (by rw [lowerMono_apply]; split_ifs <;> omega)
  rwa [raiseMono_lowerMono h] at this

/-- The inverse braiding does not lower the path weight of the first output. -/
theorem symBraidInv_apply_eq_zero (b a : ℕ →₀ ℕ) {p q : ℕ →₀ ℕ}
    (hp : pathWeight p < pathWeight a) : symBraidInv v b a (p, q) = 0 := by
  suffices H : symBraidInv v b a ∈ Finsupp.supported K K
      {r : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | pathWeight a ≤ pathWeight r.1} by
    exact (Finsupp.mem_supported' K _).1 H _ (not_le.2 hp)
  clear hp
  induction h : pathWeight b using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    rw [symBraidInv]
    split_ifs with hb0
    · exact Finsupp.single_mem_supported K _ (le_refl (pathWeight a))
    have hne := apply_lastStep_succ_ne_zero hb0
    set j := lastStep b
    have hlt : pathWeight (raiseMono j b) < d := h ▸ pathWeight_raiseMono_lt hne
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · rw [← Finsupp.sum_single (symBraidInv v (raiseMono j b) a), Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun r hr => ?_
      have hr' : pathWeight a ≤ pathWeight r.1 := ih _ hlt _ a rfl hr
      rw [lowerPair_single]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _
        (Finsupp.single_mem_supported K _ hr'))
      rcases eq_or_ne (r.1 j) 0 with h0 | h0
      · simp [h0, qInt_zero]
      · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _
          (hr'.trans (pathWeight_lt_lowerMono h0).le))
    · rcases eq_or_ne (a j) 0 with h0 | h0
      · simp [h0, qInt_zero]
      · exact Submodule.smul_mem _ _ (Finsupp.supported_mono
          (fun r hr => (pathWeight_lt_lowerMono h0).le.trans hr) (ih _ hlt _ _ rfl))

/-- The entry of the inverse braiding from `(b, top)` to `(top, b)`. -/
theorem symBraidInv_apply_swap_top (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) (b : ℕ →₀ ℕ) :
    symBraidInv v b (Finsupp.single 0 n) (Finsupp.single 0 n, b) =
      ((v ^ (-((n : ℤ) * b 0)) : Kˣ) : K) := by
  induction h : pathWeight b using Nat.strong_induction_on generalizing b with
  | _ d ih =>
    rw [symBraidInv]
    split_ifs with hb0
    · simp
    have hne := apply_lastStep_succ_ne_zero hb0
    set j := lastStep b
    set t := Finsupp.single 0 n with ht
    have hlt : pathWeight (raiseMono j b) < d := h ▸ pathWeight_raiseMono_lt hne
    have hI1 : qInt v (1 : ℤ) = 1 := by
      have := qInt_ne_zero_of_zpow hv one_ne_zero
      rw [qInt, zpow_one, zpow_neg_one] at this ⊢
      exact div_self (div_ne_zero_iff.1 this).1
    have hzero : qInt v (t j) * symBraidInv v (raiseMono j b) (lowerMono j t) (t, b) = 0 := by
      rcases eq_or_ne (t j) 0 with h0 | h0
      · simp [h0, qInt_zero]
      · rw [symBraidInv_apply_eq_zero _ _ (pathWeight_lt_lowerMono h0), mul_zero]
    have hlow : lowerPair v j (symBraidInv v (raiseMono j b) t) (t, b) =
        qInt v (raiseMono j b j) * symBraidInv v (raiseMono j b) t (t, raiseMono j b) := by
      have h1 : lowerPair v j (symBraidInv v (raiseMono j b) t) =
          divLower v j 1 (symBraidInv v (raiseMono j b) t) := by
        simp [divLower, hI1]
      have htj : t (j + 1) = 0 := by simp [ht]
      rw [h1, divLower_apply hv, sum_range_succ, sum_range_one, if_pos ⟨Nat.zero_le _, by omega⟩,
        if_neg (by omega), add_zero]
      have hu : unmoveMono j 0 t = t := by simp [unmoveMono]
      have hb1 := qInt_sub_mul_symBinom hv (raiseMono j b j) 0
      simp only [symBinom_zero_right hv, one_mul, Nat.cast_zero, zero_add, hI1, Nat.sub_zero]
        at hb1
      rw [Nat.sub_zero, hu, show unmoveMono j 1 b = raiseMono j b from rfl, hb1,
        symBinom_zero_right hv]
      simp
    rw [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      hzero, sub_zero, hlow, ih _ hlt _ rfl]
    have hq := qInt_ne_zero_of_zpow hv (m := (raiseMono j b j : ℤ))
      (by rw [raiseMono_apply_self]; omega)
    have hexp : rootDegree j t + -((n : ℤ) * raiseMono j b 0) = -((n : ℤ) * b 0) := by
      rw [rootDegree, raiseMono_apply, ht, Finsupp.single_apply, Finsupp.single_apply]
      rcases eq_or_ne j 0 with hj | hj
      · rw [hj]
        simp
        ring
      · simp [Ne.symm hj]
    rw [← hexp, zpow_add, Units.val_mul]
    field_simp

/-- The corner monomial, with `n - a` boxes of the colour `0` and `a` of the colour `L`. -/
def corner (n a L : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 0 (n - a) + Finsupp.single L a

/-- The entries of the corner monomial. -/
theorem corner_apply (n a L c : ℕ) :
    corner n a L c = (if c = 0 then n - a else 0) + if c = L then a else 0 := by
  simp only [corner, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- **The entries along the colours.** -/
theorem symBraid_apply_corner (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {n a L : ℕ} (ha : a ≤ n)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ L) (z : ℕ →₀ ℕ) (hz : ∀ c, i < c → z c = 0)
    (hn : ∑ c ∈ range (i + 1), z c = n) (hza : a ≤ z i) :
    symBraid v (corner n a L) z (corner n a i, z - Finsupp.single i a + Finsupp.single L a) =
      ((v ^ ((n : ℤ) * n - 2 * n * a + (if i = L then (a : ℤ) * a else 0) + a * z i) : Kˣ) : K) *
        (symBinom v (z i) a * gammaProd (sqInv v) (n - z 0 - a) (z 0)) := by
  induction i, h1 using Nat.le_induction generalizing z with
  | base =>
    rw [sum_range_succ, sum_range_one] at hn
    have hzm : z = moveMono 0 (z 1) (Finsupp.single 0 n) := by
      ext c
      rw [moveMono_apply, Finsupp.single_apply, zero_add]
      have := hz c
      split_ifs <;> subst_vars <;> omega
    set b := z 1 with hb
    set x := corner n a L with hx
    have hx0 : x 0 = n - a := by
      rw [hx, corner_apply, if_pos rfl, if_neg (by omega), add_zero]
    have hexp := DFunLike.congr_fun (symBraid_expansion hv (i := 0) (b := Finsupp.single 0 n)
      (fun c hc => by simp [hc.ne']) (r := b) (by simp; omega) x)
      (corner n a 1, z - Finsupp.single 1 a + Finsupp.single L a)
    rw [← hzm, Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.finsetSum_apply] at hexp
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hza
    let E : ℤ := (n : ℤ) * n - 2 * n * a + (if 1 = L then (a : ℤ) * a else 0) + a * b
    have hterm : ∀ s ∈ range (b + 1),
        ((((-1) ^ s * ((v ^ ((s : ℤ) * ((b : ℤ) - 1 - n)) : Kˣ) : K)) * symBinom v (x 0) s) •
          divLower v 0 (b - s) (symBraid v (moveMono 0 s x) (Finsupp.single 0 n)))
            (corner n a 1, z - Finsupp.single 1 a + Finsupp.single L a) =
        symBinom v n b * symBinom v b a * ((v ^ E : Kˣ) : K) *
          ((-1) ^ s * symBinom v k s *
            ((v ^ ((s : ℤ) * ((a : ℤ) + b - 1 - 2 * n)) : Kˣ) : K)) := by
      intro s hs
      have hs' : s ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hs)
      rw [Finsupp.smul_apply, smul_eq_mul, divLower_apply hv,
        symBraid, if_pos Finsupp.support_single_subset]
      by_cases hsk : s ≤ k
      swap
      · rw [symBinom_eq_zero (n := k) (by omega), mul_zero, zero_mul, mul_zero,
          sum_eq_zero, mul_zero]
        intro j hj
        have hj' : j < a := by have := mem_range.1 hj; omega
        split_ifs with hg
        · rw [Finsupp.single_apply, if_neg, mul_zero]
          intro h
          have := DFunLike.congr_fun (congrArg Prod.fst h) 1
          simp [unmoveMono_apply, corner_apply] at this
          omega
        · rfl
      have hQ : unmoveMono 0 (b - s - a) (z - Finsupp.single 1 a + Finsupp.single L a) =
          moveMono 0 s x := by
        ext c
        have := hz c
        simp only [unmoveMono_apply, moveMono_apply, hx, corner_apply, Finsupp.add_apply,
          Finsupp.tsub_apply, Finsupp.single_apply, zero_add]
        split_ifs <;> subst_vars <;> omega
      have hP : unmoveMono 0 a (corner n a 1) = Finsupp.single 0 n := by
        ext c
        simp only [unmoveMono_apply, corner_apply, Finsupp.single_apply]
        split_ifs <;> subst_vars <;> omega
      rw [sum_eq_single a]
      rotate_left
      · intro j _ hja
        split_ifs with hg
        · rw [Finsupp.single_apply, if_neg, mul_zero]
          intro h
          have := DFunLike.congr_fun (congrArg Prod.fst h) 1
          have hg1 : j ≤ a := le_of_le_of_eq hg.1 (by simp [corner_apply])
          simp [unmoveMono_apply, corner_apply] at this
          omega
        · rfl
      · intro h
        simp only [mem_range] at h
        omega
      rw [if_pos ⟨le_of_eq (by simp [corner_apply]), by
        simp [Finsupp.single_apply]; split_ifs <;> omega⟩, hP, hQ]
      simp only [Finsupp.single_eq_same]
      rw [moveMono_apply, if_pos rfl, hx0]
      have hdeg : rootDegree 0 (moveMono 0 s x) =
          (n : ℤ) - a - 2 * s - if 1 = L then (a : ℤ) else 0 := by
        have e0 : moveMono 0 s x 0 = n - a - s := by rw [moveMono_apply, if_pos rfl, hx0]
        have e1 : moveMono 0 s x (0 + 1) = s + if 1 = L then a else 0 := by
          rw [moveMono_apply, if_neg (by omega), if_pos rfl, hx, corner_apply,
            if_neg (by omega), zero_add, Nat.add_comm]
        rw [rootDegree, e0, e1, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub ha,
          apply_ite Nat.cast, Nat.cast_zero]
        ring
      have t1 := symBinom_mul_symBinom hv (p := n - a) (c := k) (s := s) hsk (by omega)
      have t2 := symBinom_mul_symBinom hv (p := n) (c := b) (s := a) hza (by omega)
      rw [show b - a = k by omega] at t2
      rw [show b - s - a = k - s by omega, hdeg]
      calc _ = (-1) ^ s * (symBinom v n a * (symBinom v (n - a) s *
            symBinom v (n - a - s) (k - s))) *
            (((v ^ ((s : ℤ) * ((b : ℤ) - 1 - n)) : Kˣ) : K) *
            ((v ^ ((a : ℤ) * (((b - s : ℕ) : ℤ) - a -
              ((n : ℤ) - a - 2 * s - if 1 = L then (a : ℤ) else 0))) : Kˣ) : K) *
            ((v ^ (((n - a - s : ℕ) : ℤ) * n) : Kˣ) : K)) := by ring
        _ = _ := by
          rw [t1, ← mul_assoc (symBinom v n a), t2, ← Units.val_mul, ← zpow_add, ← Units.val_mul,
            ← zpow_add, show (s : ℤ) * ((b : ℤ) - 1 - n) + (a : ℤ) * (((b - s : ℕ) : ℤ) - a -
              ((n : ℤ) - a - 2 * s - if 1 = L then (a : ℤ) else 0)) +
              ((n - a - s : ℕ) : ℤ) * n = E + (s : ℤ) * ((a : ℤ) + b - 1 - 2 * n) by
              rw [Nat.cast_sub hs', Nat.cast_sub (by omega), Nat.cast_sub ha]
              simp only [E]
              split_ifs <;> ring,
            zpow_add, Units.val_mul]
          ring
    rw [sum_congr rfl hterm, ← mul_sum] at hexp
    have hsum : ∑ s ∈ range (b + 1), (-1) ^ s * symBinom v k s *
        ((v ^ ((s : ℤ) * ((a : ℤ) + b - 1 - 2 * n)) : Kˣ) : K) =
        gammaProd (sqInv v) k (n - b) := by
      rw [← qPoch_pow_succ, qPoch_eq_sum]
      refine (sum_subset (fun s hs => mem_range.2 (by have := mem_range.1 hs; omega))
        fun s _ hs => ?_).symm.trans (sum_congr rfl fun s hs => ?_)
      · rw [symBinom_eq_zero (by simpa using hs), mul_zero, zero_mul]
      · have hch := ColoredJones.cast_choose_two_mul_two s
        have hk' : (b : ℤ) = a + k := by omega
        have hpw : ((v ^ ((s : ℤ) * ((k : ℤ) - s)) : Kˣ) : K) *
            ((v ^ ((s : ℤ) * ((a : ℤ) + b - 1 - 2 * n)) : Kˣ) : K) =
            sqInv v ^ s.choose 2 * (sqInv v ^ (n - b + 1)) ^ s := by
          rw [← pow_mul, ← pow_add, sqInv, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            ← zpow_add, ← zpow_natCast (v ^ (-2 : ℤ)), ← zpow_mul]
          congr 2
          push_cast [Nat.cast_sub (show b ≤ n by omega)]
          linear_combination hch - (s : ℤ) * hk'
        rw [symBinom_eq_gaussBinom v hv]
        linear_combination (gaussBinom (sqInv v) k s * (-1) ^ s) * hpw
    rw [hsum] at hexp
    refine mul_left_cancel₀ (symBinom_ne_zero hv (show b ≤ n by omega)) (hexp.trans ?_)
    rw [show n - z 0 - a = k by omega, show z 0 = n - b by omega]
    simp only [E]
    ring
  | succ i h1 ih =>
    set r := z (i + 1) with hr
    set z₀ := unmoveMono i r z with hz₀
    have hzm : z = moveMono i r z₀ := by
      ext c
      simp only [hz₀, moveMono_apply, unmoveMono_apply]
      split_ifs <;> subst_vars <;> omega
    have hz₀i : z₀ i = z i + r := by simp [hz₀, unmoveMono_apply]
    have hz₀c : ∀ c, i < c → z₀ c = 0 := fun c hc => by
      have := hz c
      simp only [hz₀, unmoveMono_apply]
      split_ifs <;> subst_vars <;> omega
    have hz₀0 : z₀ 0 = z 0 := by
      simp only [hz₀, unmoveMono_apply]
      rw [if_neg (show ¬ 0 = i by omega), if_neg (show ¬ 0 = i + 1 by omega)]
    have hn₀ : ∑ c ∈ range (i + 1), z₀ c = n := by
      rw [sum_range_succ, hz₀i, sum_congr rfl (fun c hc => ?_)]
      · rw [← hn, sum_range_succ, sum_range_succ]
        ring
      · have := mem_range.1 hc
        simp only [hz₀, unmoveMono_apply]
        split_ifs <;> omega
    have hih := ih (by omega) z₀ hz₀c hn₀ (by omega)
    set x := corner n a L with hx
    have hxi : x i = 0 := by
      rw [hx, corner_apply, if_neg (by omega), if_neg (by omega)]
    have hexp := DFunLike.congr_fun (symBraid_expansion hv hz₀c (r := r) (by omega) x)
      (corner n a (i + 1), z - Finsupp.single (i + 1) a + Finsupp.single L a)
    rw [← hzm, Finsupp.smul_apply, smul_eq_mul, sum_eq_single 0 (fun s _ hs => by
      rw [hxi, symBinom_eq_zero (Nat.pos_of_ne_zero hs), mul_zero, zero_smul]) (by simp),
      hxi, symBinom_zero_right hv, moveMono_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, zpow_zero,
      Units.val_one, pow_zero, one_mul, one_mul, one_smul, divLower_apply hv] at hexp
    have hP : unmoveMono i a (corner n a (i + 1)) = corner n a i := by
      ext c
      simp only [unmoveMono_apply, corner_apply]
      split_ifs <;> subst_vars <;> omega
    have hQ : unmoveMono i (r - a) (z - Finsupp.single (i + 1) a + Finsupp.single L a) =
        z₀ - Finsupp.single i a + Finsupp.single L a := by
      ext c
      simp only [hz₀, unmoveMono_apply, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    rw [sum_eq_single a] at hexp
    rotate_left
    · intro j _ hja
      split_ifs with hg
      · have hg1 : j ≤ a := by
          refine le_of_le_of_eq hg.1 ?_
          simp [corner_apply]
        rw [symBraid_apply_eq_zero_of_colour hz₀c x (Nat.lt_succ_self i), mul_zero]
        simp [unmoveMono_apply, corner_apply]
        omega
      · rfl
    · intro h
      simp only [mem_range] at h
      omega
    rw [if_pos ⟨le_of_eq (by simp [corner_apply]), by
      simp [Finsupp.single_apply]; split_ifs <;> omega⟩, hP, hQ, hih,
      show corner n a i i = a by simp [corner_apply]; omega, symBinom_self hv] at hexp
    have hqi : (z₀ - Finsupp.single i a + Finsupp.single L a) i = z₀ i - a := by
      simp [Finsupp.single_apply]
      omega
    have hdeg : rootDegree i (z₀ - Finsupp.single i a + Finsupp.single L a) =
        (z₀ i : ℤ) - a - if i + 1 = L then (a : ℤ) else 0 := by
      have := hz₀c (i + 1) (Nat.lt_succ_self i)
      simp only [rootDegree, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have t := symBinom_mul_symBinom hv (p := z₀ i) (c := r) (s := a) hza (by omega)
    rw [hqi, hdeg, if_neg (show i ≠ L by omega), hz₀0] at hexp
    refine mul_left_cancel₀ (symBinom_ne_zero hv (show r ≤ z₀ i by omega)) (hexp.trans ?_)
    calc _ = (symBinom v (z₀ i) a * symBinom v (z₀ i - a) (r - a)) *
          (((v ^ ((a : ℤ) * ((r : ℤ) - a - ((z₀ i : ℤ) - a -
            if i + 1 = L then (a : ℤ) else 0))) : Kˣ) : K) *
          ((v ^ ((n : ℤ) * n - 2 * n * a + 0 + a * z₀ i) : Kˣ) : K)) *
          gammaProd (sqInv v) (n - z 0 - a) (z 0) := by ring
      _ = _ := by
        rw [t, ← Units.val_mul, ← zpow_add]
        rw [show (a : ℤ) * ((r : ℤ) - a - ((z₀ i : ℤ) - a - if i + 1 = L then (a : ℤ) else 0)) +
            ((n : ℤ) * n - 2 * n * a + 0 + a * z₀ i) =
            (n : ℤ) * n - 2 * n * a + (if i + 1 = L then (a : ℤ) * a else 0) + a * r by
          split_ifs <;> ring]
        ring

/-- **The diagonal entries at a corner monomial.** -/
theorem symBraid_diag_corner (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {n a L : ℕ} (hL : 1 ≤ L)
    (ha : a ≤ n) (y : ℕ →₀ ℕ) (hy : ∀ c, L < c → y c = 0) (hn : ∑ c ∈ range (L + 1), y c = n) :
    symBraid v (corner n a L) y (corner n a L, y) =
      ((v ^ ((n : ℤ) * n - 2 * n * a + a * a + a * y L) : Kˣ) : K) *
        (symBinom v (y L) a * gammaProd (sqInv v) (n - y 0 - a) (y 0)) := by
  rcases le_or_gt a (y L) with h | h
  · have hq : y - Finsupp.single L a + Finsupp.single L a = y := by
      ext c
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have := symBraid_apply_corner hv ha hL (le_refl L) y hy hn h
    rwa [hq, if_pos rfl] at this
  · rw [symBinom_eq_zero h, zero_mul, mul_zero]
    obtain ⟨i, rfl⟩ : ∃ i, L = i + 1 := ⟨L - 1, by omega⟩
    set r := y (i + 1) with hr
    set z := unmoveMono i r y with hz
    have hzm : y = moveMono i r z := by
      ext c
      simp only [hz, moveMono_apply, unmoveMono_apply]
      split_ifs <;> subst_vars <;> omega
    have hzc : ∀ c, i < c → z c = 0 := fun c hc => by
      have := hy c
      simp only [hz, unmoveMono_apply]
      split_ifs <;> subst_vars <;> omega
    have hzi : r ≤ z i := by simp [hz, unmoveMono_apply]
    have hexp := DFunLike.congr_fun (symBraid_expansion hv hzc hzi (corner n a (i + 1)))
      (corner n a (i + 1), y)
    rw [← hzm, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply] at hexp
    refine (mul_eq_zero.1 (hexp.trans (sum_eq_zero fun s _ => ?_))).resolve_left
      (symBinom_ne_zero hv hzi)
    rw [Finsupp.smul_apply, smul_eq_mul, divLower_apply hv, sum_eq_zero, mul_zero]
    intro j hj
    split_ifs with hg
    · rw [symBraid_apply_eq_zero_of_colour hzc _ (Nat.lt_succ_self i), mul_zero]
      simp [unmoveMono_apply, corner_apply]
      have := mem_range.1 hj
      omega
    · rfl

end Homfly.SymColour

end
