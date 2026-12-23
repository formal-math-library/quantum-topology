/-
The rotation of a box of a standard λ-lattice by half a turn is a power of the rotation by two
strings.
-/
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.SmallIndexSubfactors.Duality.Click

/-!
# Half a turn

The rotation `SmallIndexSubfactors.rotation L k` of a standard λ-lattice turns a box with `k`
strings at the bottom and `k` at the top by half a turn. The rotation of Jones and Ocneanu turns it
by two strings. For even `k` the first is the power `k / 2` of the second.

## Main definitions and results

* `Published2.Links.HalfTurn.turn L n`: the formula of Jones and Ocneanu in a λ-lattice.
* `Published2.Links.HalfTurn.iterate_turn`: half a turn.
-/

namespace Published2.Links.HalfTurn

open SmallIndexSubfactors LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : LambdaLattice 𝔄)

/-- The rotation by two strings: `d² • E (v * E' (x * v))`, where `v` is the descending product of
the first `n` Jones projections, each times `d`, and `E` and `E'` are the expectations onto
`A 0 n` and `A 1 (n + 1)`. -/
noncomputable def turn (n : ℕ) (x : 𝔄) : 𝔄 :=
  (L.modulus : ℂ) ^ 2 • L.cond 0 n (((L.modulus : ℂ) ^ n • star (L.asc 0 n)) *
    L.cond 1 (n + 1) (x * ((L.modulus : ℂ) ^ n • star (L.asc 0 n))))

/-- The square of the modulus is not zero. -/
theorem modulus_sq_ne_zero : (L.modulus : ℂ) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')

/-- The rotation by two strings keeps the level. -/
theorem turn_mem (n : ℕ) (x : 𝔄) : turn L n x ∈ L.alg 0 n :=
  (L.alg 0 n).smul_mem (L.cond_mem _ _ _) _

/-- The powers of the rotation by two strings keep the level. -/
theorem iterate_turn_mem {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 n) (m : ℕ) :
    (turn L n)^[m] x ∈ L.alg 0 n :=
  Set.MapsTo.iterate (s := (L.alg 0 n : Set 𝔄)) (fun y _ => turn_mem L n y) m hx

/-- The click of the shifted row is `d²` times the expectation of the product with the ascending
word. -/
theorem click_one_shift {n : ℕ} {a : 𝔄} (ha : a ∈ L.alg 0 n) :
    click L 1 n (L.shift a) = (L.modulus : ℂ) ^ 2 • L.cond 1 (n + 1) (L.asc 0 n * a) := by
  have h1 : click L 1 n (L.shift a) ∈ L.alg 1 (n + 1) := by
    have := click_mem (L := L) 1 n (L.shift a)
    rwa [Nat.add_comm] at this
  refine L.eq_of_tr_mul_eq h1 ((L.alg 1 (n + 1)).smul_mem (L.cond_mem _ _ _) _) fun x hx => ?_
  have ha' : a ∈ L.alg 0 (0 + n) := (Nat.zero_add n).symm ▸ ha
  rw [tr_click_shift_mul ha hx, tr_click_mul x ha', smul_mul_assoc, map_smul, smul_eq_mul,
    L.tr_cond_mul _ _ _ _ hx, mul_assoc x, L.tr_mul_comm x]

/-- The rotation by two strings the other way round, through the click. -/
theorem star_turn_star (n : ℕ) (a : 𝔄) :
    star (turn L n (star a)) =
      ((L.modulus : ℂ) ^ 2) ^ n • click L 0 n (L.cond 1 (n + 1) (L.asc 0 n * a)) := by
  have hd : ∀ j : ℕ, star ((L.modulus : ℂ) ^ j) = (L.modulus : ℂ) ^ j := fun j => by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [turn, star_smul, hd, ← L.cond_star, star_mul, ← L.cond_star, star_mul, star_star, star_smul,
    star_star, hd, click_apply, Nat.zero_add]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_smul]
  congr 1
  ring

/-- Two clicks, the first in the shifted row, are the rotation by two strings the other way round,
up to a power of `d`. -/
theorem click_click_shift {n : ℕ} (hn : 1 ≤ n) {a : 𝔄} (ha : a ∈ L.alg 0 n) :
    click L 0 n (click L 1 n (L.shift a)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (n - 1) • star (turn L n (star a)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [click_one_shift L ha, map_smul, star_turn_star, smul_smul, Nat.add_sub_cancel, pow_succ _ m,
    ← mul_assoc, ← mul_pow, inv_pow, inv_mul_cancel₀ (modulus_sq_ne_zero L), one_pow, one_mul]

/-- Lengthening an ascending word and turning back. -/
theorem asc_mul_star_asc_eq (i s t : ℕ) :
    L.asc i (s + (t + 1)) * star (L.asc (i + s) (t + 1)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ t • L.asc i (s + 1) := by
  rw [asc_add, mul_assoc, L.asc_mul_star_asc, mul_smul_comm]
  rfl

/-- The click of an element, followed by a descending word. -/
theorem click_mul_star_asc {i k : ℕ} (hi : i < k) {z : 𝔄} (hz : z ∈ L.alg (i + 1) (i + k + 1)) :
    click L i k z * star (L.asc (2 * i) (k - i)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (k - i - 1) • (z * L.asc i (i + 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = i + (t + 1) := ⟨k - i - 1, by omega⟩
  have he : L.e (i + (i + (t + 1))) * star (L.asc (i + i) (t + 1)) =
      star (L.asc (i + i) (t + 1)) := by
    have h := congrArg star (L.asc_mul_e (i + i) t)
    rwa [star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq,
      show i + i + t + 1 = i + (i + (t + 1)) by omega] at h
  rw [show i + (t + 1) - i = t + 1 by omega, Nat.add_sub_cancel, two_mul, ← he, ← mul_assoc,
    click_mul_e (by omega) hz, mul_assoc, asc_mul_star_asc_eq, mul_smul_comm]

/-- The clicks of the rows `i - 1, …, 0`, one after the other. -/
noncomputable def clicks (k : ℕ) : ℕ → 𝔄 → 𝔄
  | 0, z => z
  | i + 1, z => clicks k i (click L i k z)

/-- The clicks of an element of `A i (i + k)` lie in `A 0 k`. -/
theorem clicks_mem (k : ℕ) : ∀ (i : ℕ) {z : 𝔄}, z ∈ L.alg i (i + k) → clicks L k i z ∈ L.alg 0 k
  | 0, _, hz => (Nat.zero_add k) ▸ hz
  | i + 1, _, _ => clicks_mem k i (click_mem i k _)

/-- The clicks carry one side of the triangle of words to the other. -/
theorem clicks_mul_star_prefixWord (k : ℕ) : ∀ i ≤ k, ∀ {z : 𝔄}, z ∈ L.alg i (i + k) →
    clicks L k i z * star (prefixWord L k i) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (∑ s ∈ Finset.range i, (k - s - 1)) • (z * halfWord L 0 i)
  | 0, _, z, _ => by simp [clicks, prefixWord, halfWord]
  | i + 1, hi, z, hz => by
    have hz' : z ∈ L.alg (i + 1) (i + k + 1) := by rwa [Nat.add_right_comm] at hz
    have hc : halfWord L 0 i * star (L.asc (2 * i) (k - i)) =
        star (L.asc (2 * i) (k - i)) * halfWord L 0 i := by
      have h := (asc_commute_of_mem L (le_of_eq (Nat.zero_add (2 * i))) (k - i)
        (star_mem (halfWord_mem (L := L) 0 i))).eq
      simpa only [star_mul, star_star] using congrArg star h
    rw [clicks, prefixWord, star_mul, ← mul_assoc,
      clicks_mul_star_prefixWord k i (by omega) (click_mem i k z), smul_mul_assoc, mul_assoc, hc,
      ← mul_assoc, click_mul_star_asc L (by omega) hz', smul_mul_assoc, smul_smul, ← pow_add,
      Finset.sum_range_succ, halfWord, Nat.zero_add, mul_assoc]

/-- All the clicks of an element of `A k (2 k)` are a multiple of its reflection. -/
theorem reflect_clicks (k : ℕ) {z : 𝔄} (hz : z ∈ L.alg k (k + k)) :
    reflect L k (clicks L k k z) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (∑ s ∈ Finset.range k, (k - s - 1)) • z := by
  obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord L k
  refine reflect_eq_of_mul_multiJones_eq ((L.alg k (2 * k)).smul_mem (two_mul k ▸ hz) _) ?_
  have h := clicks_mul_star_prefixWord L k k le_rfl hz
  rw [prefixWord_self, star_star] at h
  rw [hc, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, h, smul_mul_assoc, smul_mul_assoc]

/-- The clicks of a shifted element are two more clicks of the shift. -/
theorem clicks_add_two_shift {k : ℕ} (hk : 1 ≤ k) : ∀ (i : ℕ) {z : 𝔄}, z ∈ L.alg i (i + k) →
    clicks L k (i + 2) (L.shift z) = click L 0 k (click L 1 k (L.shift (clicks L k i z)))
  | 0, _, _ => rfl
  | i + 1, z, hz => by
    have hz' : z ∈ L.alg (i + 1) (i + k + 1) := by rwa [Nat.add_right_comm] at hz
    change clicks L k (i + 2) (click L (i + 2) k (L.shift z)) = _
    rw [click_shift hk hz', clicks_add_two_shift hk i (click_mem i k z)]
    rfl

/-- The clicks of an iterated shift are iterated double clicks. -/
theorem clicks_iterate_shift {k : ℕ} (hk : 1 ≤ k) {a : 𝔄} (ha : a ∈ L.alg 0 k) : ∀ m : ℕ,
    clicks L k (2 * m) (L.shift^[m] a) = (fun x => click L 0 k (click L 1 k (L.shift x)))^[m] a
  | 0 => rfl
  | m + 1 => by
    have hm : L.shift^[m] a ∈ L.alg (2 * m) (2 * m + k) := by
      have := (iterate_shift_mem_iff m).2 ha
      rwa [Nat.zero_add, Nat.add_comm k] at this
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← clicks_iterate_shift hk ha m]
    exact clicks_add_two_shift L hk (2 * m) hm

/-- Iterated double clicks are iterated rotations by two strings the other way round. -/
theorem iterate_click_click {n : ℕ} (hn : 1 ≤ n) {a : 𝔄} (ha : a ∈ L.alg 0 n) : ∀ m : ℕ,
    (fun x => click L 0 n (click L 1 n (L.shift x)))^[m] (star a) =
      (((L.modulus : ℂ)⁻¹ ^ 2) ^ (n - 1)) ^ m • star ((turn L n)^[m] a)
  | 0 => by simp
  | m + 1 => by
    have hm := star_mem (iterate_turn_mem L ha m)
    rw [Function.iterate_succ_apply', iterate_click_click hn ha m, shift_smul, map_smul, map_smul,
      click_click_shift L hn hm, star_star, smul_smul, ← pow_succ,
      Function.iterate_succ_apply']

/-- The sum of the exponents. -/
theorem sum_range_sub (m : ℕ) :
    ∑ s ∈ Finset.range (2 * m), (2 * m - s - 1) = (2 * m - 1) * m := by
  have h : ∑ s ∈ Finset.range (2 * m), (2 * m - s - 1) = ∑ s ∈ Finset.range (2 * m), s := by
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (Finset.sum_range_reflect (fun j => j) (2 * m))
    omega
  have h2 := Finset.sum_range_id_mul_two (2 * m)
  rw [h]
  nlinarith

/-- **Half a turn.** In a standard λ-lattice the rotation of the level `2 m` by half a turn is the
`m`-th power of the rotation by two strings. -/
theorem iterate_turn {L : LambdaLattice 𝔄} (hL : L.IsStandard) {m : ℕ} (hm : 1 ≤ m) {a : 𝔄}
    (ha : a ∈ L.alg 0 (2 * m)) : (turn L (2 * m))^[m] a = rotation L (2 * m) a := by
  set y := (turn L (2 * m))^[m] a with hy
  have hym : y ∈ L.alg 0 (2 * m) := iterate_turn_mem L ha m
  have h1 := clicks_iterate_shift L (k := 2 * m) (by omega) (star_mem ha) m
  rw [iterate_click_click L (by omega) ha m, ← hy, ← pow_mul] at h1
  have h2 := reflect_clicks L (2 * m) (z := L.shift^[m] (star a)) (by
    have := (iterate_shift_mem_iff m).2 (star_mem ha)
    rwa [Nat.zero_add] at this)
  rw [h1, map_smul, sum_range_sub] at h2
  have h3 : reflect L (2 * m) (star y) = L.shift^[m] (star a) :=
    smul_right_injective 𝔄 (pow_ne_zero _ L.inv_modulus_sq_ne_zero) h2
  have h4 : rotation L (2 * m) (star y) = star a := rotation_eq (by
    rw [h3, Nat.mul_div_cancel_left _ two_pos])
  rw [rotation_star hL hym, star_inj] at h4
  rw [← h4, rotation_rotation hL (even_two_mul m) hym]

end Published2.Links.HalfTurn
