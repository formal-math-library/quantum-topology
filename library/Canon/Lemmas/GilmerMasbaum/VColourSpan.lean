/-
The powers of the colour `(z + 2) / (1 - q)` as integral combinations of twisted Kirby colours.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.WRT.IntegralConstants
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The span of the twisted Kirby colours

Let `A` be a primitive `2p`-th root of unity, `p = 2d + 1` prime, `h = 1 - A²`, and let `O` be a
subring of `ℂ` with `A`, and `i` when `p ≡ 1 (mod 4)`.  Modulo the colour relation
`S_d - S_(d-1)` the powers `((z + 2) / h) ^ j`, `j < d`, and the colours `η ω_k`, `k < d`, the
Kirby colour with `k` full twists, differ by a matrix over `O` of invertible determinant: in the
basis of the colours the first have determinant `h ^ (-d (d - 1) / 2)` and the second `η ^ d` times
quantum integers and a Vandermonde product of the twist factors.

## Main results

* `KirbyColour.dvd_S_add_sub_S`: the colour relation gives `e_(d+i) = e_(d-1-i)`.
* `KirbyColour.exists_dvd_vColourPow_sub_sum`: the powers as combinations of the twisted colours;
* `KirbyColour.exists_dvd_vColourPow_sub_twistedColor`: the same for every exponent.
-/

open Finset Polynomial

namespace KirbyColour

/-- Modulo `S_d - S_(d-1)` the colours `d + i` and `d - 1 - i` agree. -/
theorem dvd_S_add_sub_S (R : Type*) [CommRing R] (d : ℤ) (i : ℕ) :
    Chebyshev.S R d - Chebyshev.S R (d - 1) ∣
      Chebyshev.S R (d + i) - Chebyshev.S R (d - 1 - i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one =>
    refine ⟨X + 1, ?_⟩
    rw [Nat.cast_one, Chebyshev.S_add_one, show d - 1 - 1 = d - 2 by ring, Chebyshev.S_sub_two]
    ring
  | more i ih₀ ih₁ =>
    have e₁ := Chebyshev.S_add_two R (d + i)
    have e₂ := Chebyshev.S_sub_two R (d - 1 - i)
    push_cast at ih₁ ⊢
    rw [show d + ((i : ℤ) + 2) = d + i + 2 by ring, 
      show d - 1 - ((i : ℤ) + 2) = d - 1 - i - 2 by ring,
      e₁, e₂, show d + (i : ℤ) + 1 = d + (i + 1) by ring,
      show d - 1 - (i : ℤ) - 1 = d - 1 - (i + 1) by ring,
      show X * Chebyshev.S R (d + (i + 1)) - Chebyshev.S R (d + i) -
          (X * Chebyshev.S R (d - 1 - (i + 1)) - Chebyshev.S R (d - 1 - i)) =
        X * (Chebyshev.S R (d + (i + 1)) - Chebyshev.S R (d - 1 - (i + 1))) -
          (Chebyshev.S R (d + i) - Chebyshev.S R (d - 1 - i)) by ring]
    exact dvd_sub (ih₁.mul_left _) ih₀

/-- The coefficient of `(z + 2) ^ j`, `j < d`, in `S_d - S_(d-1)` is divisible by `2d + 1` when
that number is prime. -/
theorem prime_dvd_choose_add_choose {d j : ℕ} (hp : (2 * d + 1).Prime) (hj : j < d) :
    2 * d + 1 ∣ (d + 1 + j).choose (2 * j + 1) + (d + j).choose (2 * j + 1) := by
  refine ((hp.dvd_mul (m := 2 * j + 1)).1 ⟨(d + j).choose (2 * j), ?_⟩).resolve_left
    fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have h₁ := Nat.choose_succ_right_eq (d + j) (2 * j)
  rw [show d + j - 2 * j = d - j by omega] at h₁
  rw [show d + 1 + j = d + j + 1 by omega, Nat.choose_succ_succ (d + j) (2 * j)]
  obtain ⟨e, rfl⟩ : ∃ e, d = j + e := ⟨d - j, by omega⟩
  rw [Nat.add_sub_cancel_left] at h₁
  linear_combination 2 * h₁

/-- The colour relation in the powers of `z + 2`. -/
theorem colourRel_eq_sum (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    Chebyshev.S R (d : ℤ) - Chebyshev.S R ((d : ℤ) - 1) =
      (X + C 2) ^ d + ∑ j ∈ range d, C ((-1) ^ (d + j) *
        (((d + 1 + j).choose (2 * j + 1) + (d + j).choose (2 * j + 1) : ℕ) : R)) *
          (X + C 2) ^ j := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [show ((e + 1 : ℕ) : ℤ) - 1 = (e : ℤ) by push_cast; ring, S_eq_sum_choose_mul_pow,
    S_eq_sum_choose_mul_pow, sum_range_succ _ (e + 1)]
  rw [show e + 1 + 1 + (e + 1) = 2 * (e + 1) + 1 by ring, Nat.choose_self, Nat.cast_one, mul_one,
    (Even.add_self (e + 1)).neg_one_pow, C_1, one_mul, add_sub_right_comm, ← sum_sub_distrib,
    add_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul, ← C_sub]
  congr 2
  push_cast
  rw [show e + 1 + j = e + j + 1 by ring, pow_succ]
  ring

/-- A product of units of a subring times powers of a number is one of the same form. -/
theorem exists_unit_prod_eq {O : Subring ℂ} {ι : Type*} (h : ℂ) (s : Finset ι) {f : ι → ℂ}
    {e : ι → ℕ} (hf : ∀ i ∈ s, ∃ u : Oˣ, f i = ((u : O) : ℂ) * h ^ e i) :
    ∃ u : Oˣ, ∏ i ∈ s, f i = ((u : O) : ℂ) * h ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s has ih =>
    obtain ⟨u, hu⟩ := hf a (mem_insert_self a s)
    obtain ⟨v, hv⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    exact ⟨u * v, by rw [prod_insert has, sum_insert has, hu, hv, Units.val_mul, Subring.coe_mul,
      pow_add, mul_mul_mul_comm]⟩

variable {p d : ℕ} [hp : Fact p.Prime] {A : ℂˣ} {O : Subring ℂ}

/-- The differences of the twist factors of two even colours below `p - 1` are units times
`1 - A²`. -/
theorem exists_unit_eq_twistFactor_sub (hd : p = 2 * d + 1) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O) {m n : ℕ} (hmn : m < n)
    (hn : n < d) :
    ∃ u : Oˣ, ((WRT.twistFactor A (2 * n) : ℂˣ) : ℂ) - ((WRT.twistFactor A (2 * m) : ℂˣ) : ℂ) =
      ((u : O) : ℂ) * (1 - (A : ℂ) ^ 2) := by
  set q : O := (⟨A, hAO⟩ : O) ^ 2 with hqd
  have hq : IsPrimitiveRoot q p := isPrimitiveRoot_sq_subring hA hAO
  obtain ⟨e, rfl⟩ : ∃ e, n = m + 1 + e := ⟨n - m - 1, by omega⟩
  have hco : (2 * (e + 1) * (2 * m + 2 + e)).Coprime p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => ?_)
    rcases hp.out.dvd_mul.1 h with h | h
    · rcases hp.out.dvd_mul.1 h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
      · have := Nat.le_of_dvd (by omega) h
        omega
    · have := Nat.le_of_dvd (by omega) h
      omega
  obtain ⟨u, hu⟩ := hq.associated_sub_one_pow_sub_one_of_coprime hco
  obtain ⟨v, hv⟩ : IsUnit (-(q ^ (2 * m * (m + 1)) * (u : O))) :=
    (((hq.isUnit hp.out.ne_zero).pow _).mul u.isUnit).neg
  refine ⟨v, ?_⟩
  have hu' := congrArg O.subtype hu
  simp only [map_mul, map_sub, map_pow, map_one, hqd] at hu'
  have htw : ∀ i, ((WRT.twistFactor A (2 * i) : ℂˣ) : ℂ) = ((A : ℂ) ^ 2) ^ (2 * i * (i + 1)) :=
    fun i => by
      rw [WRT.twistFactor, (even_two_mul i).neg_one_pow, one_mul, Units.val_pow_eq_pow_val,
        ← pow_mul]
      congr 1
      ring
  rw [hv, htw, htw]
  push_cast [hqd]
  rw [show 2 * (m + 1 + e) * (m + 1 + e + 1) =
      2 * m * (m + 1) + 2 * (e + 1) * (2 * m + 2 + e) by ring, pow_add]
  simp only [Subring.coe_subtype] at hu'
  linear_combination -((A : ℂ) ^ 2) ^ (2 * m * (m + 1)) * hu'

/-- The product of the differences of the twist factors of the even colours below `p - 1` is a
unit times `(1 - A²) ^ (0 + 1 + ⋯ + (d - 1))`. -/
theorem exists_unit_eq_det_vandermonde (hd : p = 2 * d + 1) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O) :
    ∃ u : Oˣ, (Matrix.vandermonde fun m : Fin d =>
        ((WRT.twistFactor A (2 * m) : ℂˣ) : ℂ)).det =
      ((u : O) : ℂ) * (1 - (A : ℂ) ^ 2) ^ ∑ i ∈ range d, i := by
  have he : ∑ i : Fin d, (Ioi i).card = ∑ i ∈ range d, i := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i => d - 1 - i), sum_range_reflect (fun i => i) d]
  rw [← he, Matrix.det_vandermonde]
  refine exists_unit_prod_eq _ _ fun i _ => ?_
  rw [card_eq_sum_ones]
  refine exists_unit_prod_eq _ _ fun j hj => ?_
  rw [pow_one]
  have hij : i < j := mem_Ioi.1 hj
  exact exists_unit_eq_twistFactor_sub hd hp2 hA hAO hij j.2

/-- Modulo the colour relation every power of `(z + 2) / h` is an integral combination of those
below `d`. -/
theorem exists_vColourPow_eq_sum (hd : p = 2 * d + 1) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hAO : (A : ℂ) ∈ O) (n : ℕ) :
    ∃ c : ℕ → ℂ, (∀ j, c j ∈ O) ∧
      Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1) ∣
        (C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ n -
          ∑ j ∈ range d, C (c j) * (C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ j := by
  have hd1 : 1 ≤ d := by have := hp.out.two_le; omega
  set h : ℂ := 1 - (A : ℂ) ^ 2 with hh
  set v : ℂ[X] := C h⁻¹ * (X + C 2) with hv
  have hne : h ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by have := hp.out.pos; omega) rfl).ne_one hp.out.one_lt).symm
  obtain ⟨w, hw⟩ := associated_natCast_one_sub_pow hp.out (isPrimitiveRoot_sq_subring hA hAO)
  have hw' : h ^ (p - 1) * ((w : O) : ℂ) = (p : ℂ) := by
    have := congrArg O.subtype hw
    simp only [map_mul, map_pow, map_sub, map_one, map_natCast, Subring.coe_subtype] at this
    exact this
  -- the relation in the powers of `v`
  have hb : ∀ j, ∃ e : O, j < d → h ^ (d - j) * (e : ℂ) = (-1) ^ (d + j) *
      (((d + 1 + j).choose (2 * j + 1) + (d + j).choose (2 * j + 1) : ℕ) : ℂ) := fun j => by
    by_cases hj : j < d
    · obtain ⟨m, hm⟩ := prime_dvd_choose_add_choose (d := d) (hd ▸ hp.out) hj
      refine ⟨(-1) ^ (d + j) * (1 - (⟨A, hAO⟩ : O) ^ 2) ^ (d + j) * (w : O) * (m : O),
        fun _ => ?_⟩
      push_cast [hm, ← hd]
      rw [← hh, ← hw', show p - 1 = (d - j) + (d + j) by omega, pow_add]
      ring
    · exact ⟨0, fun hj' => absurd hj' hj⟩
  choose e he using hb
  have hrel : C (h ^ d)⁻¹ * (Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1)) =
      v ^ d + ∑ j ∈ range d, C (e j : ℂ) * v ^ j := by
    rw [colourRel_eq_sum ℂ hd1, mul_add, mul_sum]
    congr 1
    · rw [hv, mul_pow, ← C_pow, inv_pow]
    · refine sum_congr rfl fun j hj => ?_
      rw [← he j (mem_range.1 hj), hv, mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul,
        ← C_mul]
      congr 2
      rw [inv_pow]
      conv_lhs => rw [← Nat.sub_add_cancel (mem_range.1 hj).le, pow_add]
      field_simp
      rw [Nat.add_sub_cancel]
  induction n with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun j => ?_, ?_⟩
    · beta_reduce
      split_ifs <;> simp [O.one_mem, O.zero_mem]
    · rw [sum_eq_single 0 (by simp +contextual) (by simp [mem_range]; omega)]
      simp
  | succ n ih =>
    obtain ⟨c, hc, hdvd⟩ := ih
    refine ⟨fun j => (if j = 0 then 0 else c (j - 1)) - c (d - 1) * e j, fun j => ?_, ?_⟩
    · refine O.sub_mem ?_ (O.mul_mem (hc _) (e j).2)
      split_ifs
      · exact O.zero_mem
      · exact hc _
    have hshift : ∑ j ∈ range d, C (if j = 0 then 0 else c (j - 1)) * v ^ j +
        C (c (d - 1)) * v ^ d = v * ∑ j ∈ range d, C (c j) * v ^ j := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, sum_range_succ', if_pos rfl, C_0, zero_mul, add_zero, mul_sum,
        sum_range_succ _ m]
      congr 1
      · exact sum_congr rfl fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel]; ring
      · ring
    have key : v ^ (n + 1) - ∑ j ∈ range d,
        C ((if j = 0 then 0 else c (j - 1)) - c (d - 1) * (e j : ℂ)) * v ^ j =
        v * (v ^ n - ∑ j ∈ range d, C (c j) * v ^ j) +
          C (c (d - 1)) * (v ^ d + ∑ j ∈ range d, C (e j : ℂ) * v ^ j) := by
      simp only [C_sub, C_mul, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
      linear_combination -hshift
    rw [key, ← hrel]
    exact dvd_add (hdvd.mul_left _) ((dvd_mul_left _ _).mul_left _)

/-- **The powers of `(z + 2) / h` from the twisted Kirby colours.**  For `p = 2d + 1` prime, `A` a
primitive `2p`-th root of unity and `O` a subring of `ℂ` with `A`, and with `i` when
`p ≡ 1 (mod 4)`: modulo the colour relation `S_d - S_(d-1)`, the power `((z + 2) / h) ^ j`,
`j < d`, is an `O`-combination of the colours `η ω_k`, `k < d`. -/
theorem exists_dvd_vColourPow_sub_sum (hd : p = 2 * d + 1)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    {j : ℕ} (hj : j < d) :
    ∃ c : Fin d → ℂ, (∀ k, c k ∈ O) ∧
      Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1) ∣
        (C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ j -
          ∑ k : Fin d, C (c k) *
            (C (WRT.eta p A) * WRT.twistedColor A (WRT.levelColours p) (k : ℤ)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hp2 : p ≠ 2 := by omega
  set h : ℂ := 1 - (A : ℂ) ^ 2 with hh
  set η : ℂ := WRT.eta p A with hη
  set P : ℂ[X] := Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1) with hP
  set v : ℂ[X] := C h⁻¹ * (X + C 2) with hv
  have hne : h ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  -- the relation is monic of degree `d`
  have hdeg : (Chebyshev.S ℂ ((d : ℤ) - 1)).natDegree < (Chebyshev.S ℂ (d : ℤ)).natDegree := by
    rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, Chebyshev.natDegree_S_natCast,
      Chebyshev.natDegree_S_natCast]
    omega
  have hPm : P.Monic :=
    (Chebyshev.monic_S_natCast ℂ d).sub_of_left (degree_lt_degree hdeg)
  have hPd : P.natDegree = d := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt hdeg, Chebyshev.natDegree_S_natCast]
  -- the coordinates modulo the relation
  let K : ℂ[X] →ₗ[ℂ] (Fin d → ℂ) :=
    LinearMap.pi fun i : Fin d => (lcoeff ℂ (i : ℕ)).comp (modByMonicHom P)
  have hK : ∀ f g, P ∣ f - g → K f = K g := fun f g hfg => by
    ext i
    change (f %ₘ P).coeff i = (g %ₘ P).coeff i
    rw [modByMonic_eq_of_dvd_sub hPm hfg]
  have hKlow : ∀ f : ℂ[X], f.natDegree < d → ∀ i : Fin d, K f i = f.coeff i := fun f hf i => by
    change (f %ₘ P).coeff i = f.coeff i
    rw [(modByMonic_eq_self_iff hPm).2 (degree_lt_degree (hf.trans_eq hPd.symm))]
  have hKC : ∀ (c : Fin d → ℂ) (f : Fin d → ℂ[X]) (i : Fin d),
      K (∑ m, C (c m) * f m) i = ∑ m, c m * K (f m) i := fun c f i => by
    simp only [C_mul', map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- the twisted colours in the powers of `v`
  have hN : ∀ k : Fin d, ∃ c : Fin d → O,
      P ∣ C η * WRT.twistedColor A (WRT.levelColours p) (k : ℤ) -
        ∑ m : Fin d, C (c m : ℂ) * v ^ (m : ℕ) := fun k => by
    obtain ⟨u, hu⟩ := exists_unit_eq_eta_mul hp2 hA hAO hI
    obtain ⟨c, hc, e⟩ := exists_eta_mul_twistedColor_eq_sum hp.out hp2 A
      (hA.pow (by omega) rfl) O hAO (hu ▸ (u : O).2) (k : ℤ)
    choose a ha hav using fun n => exists_vColourPow_eq_sum hd hA hAO n
    refine ⟨fun m => ⟨∑ n ∈ range (p - 1), c n * a n m,
      O.sum_mem fun n _ => O.mul_mem (hc n) (ha n m)⟩, ?_⟩
    have hsum : ∑ m : Fin d, C (∑ n ∈ range (p - 1), c n * a n m) * v ^ (m : ℕ) =
        ∑ n ∈ range (p - 1), C (c n) * ∑ m ∈ range d, C (a n m) * v ^ m := by
      simp only [map_sum, C_mul, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun n _ =>
        Fin.sum_univ_eq_sum_range (fun m => C (c n) * (C (a n m) * v ^ m)) d
    rw [hη, e, hsum, ← sum_sub_distrib]
    exact dvd_sum fun n _ => by rw [← mul_sub]; exact (hav n).mul_left _
  choose N hN using hN
  -- both sides in the coordinates
  set w : Fin d → ℂ[X] := fun k => C η * WRT.twistedColor A (WRT.levelColours p) (k : ℤ) with hw
  let Nc : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun k m => (N k m : ℂ)
  let σ : Fin d → Fin d := fun m =>
    if hm : 2 * (m : ℕ) < d then ⟨2 * m, hm⟩ else ⟨2 * d - 1 - 2 * m, by omega⟩
  have hσ : Function.Bijective σ := by
    refine Finite.injective_iff_bijective.1 fun a b hab => Fin.ext ?_
    have := congrArg Fin.val hab
    simp only [σ] at this
    split_ifs at this <;> simp only at this <;> omega
  let Me : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun m i => K (Chebyshev.S ℂ (m : ℕ)) i
  let Mv : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun m i => K (v ^ (m : ℕ)) i
  let μ : Fin d → ℂ := fun m => ((WRT.twistFactor A (2 * (m : ℕ)) : ℂˣ) : ℂ)
  let b : Fin d → ℂ := fun m => η * QuantumGroup.qInt (A ^ 2) ((2 * (m : ℕ) : ℕ) + 1 : ℤ)
  have h1 : Nc * Mv = (Matrix.vandermonde μ).transpose * Matrix.diagonal b *
      Me.submatrix (Equiv.ofBijective σ hσ) id := by
    refine Matrix.ext fun k i => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans ((hKC (fun m => Nc k m) (fun m => v ^ (m : ℕ)) i).symm.trans
      (congrFun (hK _ _ (hN k)) i).symm) ?_
    have hw' : C η * WRT.twistedColor A (WRT.levelColours p) (k : ℤ) =
        ∑ m : Fin d, C (b m * μ m ^ (k : ℕ)) * Chebyshev.S ℂ (2 * (m : ℕ) : ℕ) := by
      rw [WRT.levelColours_of_odd (hp.out.odd_of_ne_two hp2), WRT.twistedColor, mul_sum]
      symm
      refine sum_bij' (fun m _ => 2 * (m : ℕ)) (fun i hi => ⟨i / 2, ?_⟩) (fun m _ => ?_)
        (fun i _ => mem_univ _) (fun m _ => Fin.ext (by simp)) (fun i hi => ?_) (fun m _ => ?_)
      · have := mem_filter.1 hi
        have := mem_range.1 this.1
        omega
      · exact mem_filter.2 ⟨mem_range.2 (by omega), even_two_mul _⟩
      · obtain ⟨t, ht⟩ := (mem_filter.1 hi).2
        simp only
        omega
      · rw [← mul_assoc, ← C_mul, zpow_natCast, WRT.eval_S_neg_qInt_two,
          Units.val_pow_eq_pow_val, (even_two_mul _).neg_one_pow, one_mul]
        simp only [b, μ, mul_assoc]
    rw [hw', hKC]
    refine sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm (μ m ^ _)]
    congr 1
    refine congrFun (hK _ _ ?_) i
    rw [Equiv.ofBijective_apply]
    simp only [σ]
    split_ifs with hm
    · rw [sub_self]; exact dvd_zero _
    · have e := dvd_S_add_sub_S ℂ (d : ℤ) (2 * (m : ℕ) - d)
      rwa [show ((d : ℤ) + ((2 * (m : ℕ) - d : ℕ) : ℤ)) = ((2 * (m : ℕ) : ℕ) : ℤ) by omega,
        show (d : ℤ) - 1 - ((2 * (m : ℕ) - d : ℕ) : ℤ) = ((2 * d - 1 - 2 * (m : ℕ) : ℕ) : ℤ) by
          omega] at e
  -- the determinants of the triangular matrices
  have hMe : Me.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine prod_eq_one fun m _ => ?_
      simp only [Me, Matrix.of_apply]
      rw [hKlow _ ((Chebyshev.natDegree_S_natCast ℂ _).trans_lt m.2)]
      simpa [Chebyshev.natDegree_S_natCast] using
        (Chebyshev.monic_S_natCast ℂ (m : ℕ)).coeff_natDegree
    · intro m i hmi
      simp only [Me, Matrix.of_apply]
      rw [hKlow _ ((Chebyshev.natDegree_S_natCast ℂ _).trans_lt m.2)]
      exact coeff_eq_zero_of_natDegree_lt (by rw [Chebyshev.natDegree_S_natCast]; exact hmi)
  have hvm : ∀ m : ℕ, v ^ m = C (h⁻¹ ^ m) * (X + C 2) ^ m := fun m => by
    rw [hv, mul_pow, C_pow]
  have hvd : ∀ m : ℕ, (v ^ m).natDegree = m := fun m => by
    rw [hvm, natDegree_C_mul (pow_ne_zero m (inv_ne_zero hne)), natDegree_pow, natDegree_X_add_C,
      mul_one]
  have hMv : Mv.det = h⁻¹ ^ ∑ i ∈ range d, i := by
    rw [Matrix.det_of_isLowerTriangular, ← Fin.sum_univ_eq_sum_range, ← prod_pow_eq_pow_sum]
    · refine prod_congr rfl fun m _ => ?_
      simp only [Mv, Matrix.of_apply]
      rw [hKlow _ ((hvd m).trans_lt m.2), hvm, coeff_C_mul, coeff_X_add_C_pow]
      simp
    · intro m i hmi
      simp only [Mv, Matrix.of_apply]
      rw [hKlow _ ((hvd m).trans_lt m.2)]
      exact coeff_eq_zero_of_natDegree_lt (by rw [hvd]; exact hmi)
  -- the determinant is a unit of `O`
  obtain ⟨uη, huη⟩ := exists_unit_eq_eta_mul hp2 hA hAO hI
  obtain ⟨uV, huV⟩ := exists_unit_eq_det_vandermonde hd hp2 hA hAO
  obtain ⟨ub, hub⟩ : ∃ u : Oˣ, ∏ m : Fin d, b m * h ^ (d - 1) =
      ((u : O) : ℂ) * h ^ ∑ _m : Fin d, 0 := by
    refine exists_unit_prod_eq h _ fun m _ => ?_
    have hAu : IsUnit (⟨A, hAO⟩ : O) :=
      IsUnit.of_pow_eq_one (Subtype.ext (by simpa using hA.pow_eq_one)) (by omega : 2 * p ≠ 0)
    obtain ⟨uq, huq⟩ := isUnit_qInt hp.out hp2 (v := hAu.unit ^ 2)
      (by simpa using isPrimitiveRoot_sq_subring hA hAO) (n := 2 * (m : ℕ) + 1)
      (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
    refine ⟨uη * uq, ?_⟩
    have hmap : Units.map (O.subtype : O →* ℂ) (hAu.unit ^ 2) = A ^ 2 := Units.ext (by simp)
    have hq' := congrArg O.subtype huq
    rw [QuantumGroup.map_qInt, hmap] at hq'
    simp only [b]
    rw [Units.val_mul, Subring.coe_mul, huη, pow_zero, mul_one, show (p - 3) / 2 = d - 1 by omega,
      show ((2 * (m : ℕ) : ℕ) : ℤ) + 1 = ((2 * (m : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
      ← hq', ← hη, ← hh, Subring.coe_subtype]
    ring
  have hdet : Nc.det * h⁻¹ ^ (∑ i ∈ range d, i) =
      ((uV : O) : ℂ) * h ^ (∑ i ∈ range d, i) * (∏ m, b m) *
        (((Equiv.Perm.sign (Equiv.ofBijective σ hσ) : ℤˣ) : ℤ) : ℂ) := by
    have e := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hMv, Matrix.det_transpose, huV,
      Matrix.det_diagonal, Matrix.det_permute, hMe, mul_one, ← hh] at e
    exact e
  let NO : Matrix (Fin d) (Fin d) O := Matrix.of N
  have hNO : IsUnit NO.det := by
    obtain ⟨us, hus⟩ : ∃ u : Oˣ,
        ((u : O) : ℂ) = (((Equiv.Perm.sign (Equiv.ofBijective σ hσ) : ℤˣ) : ℤ) : ℂ) :=
      ⟨Units.map (Int.castRingHom O : ℤ →* O) (Equiv.Perm.sign (Equiv.ofBijective σ hσ)),
        by simp⟩
    refine ⟨uV * ub * us, Subtype.ext ?_⟩
    have hdetN : (NO.det : ℂ) = Nc.det := RingHom.map_det O.subtype NO
    rw [hdetN, Units.val_mul, Units.val_mul, Subring.coe_mul, Subring.coe_mul, hus]
    rw [sum_const_zero, pow_zero, mul_one, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, ← pow_mul] at hub
    rw [← hub]
    have hs : (∑ i ∈ range d, i) + ∑ i ∈ range d, i = (d - 1) * d := by
      rw [← mul_two, sum_range_id_mul_two, mul_comm]
    rw [← hs, pow_add]
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hne)] at hdet
    linear_combination -hdet
  refine ⟨fun k => ((NO⁻¹ ⟨j, hj⟩ k : O) : ℂ), fun k => (NO⁻¹ ⟨j, hj⟩ k).2, ?_⟩
  have hinv : ∀ m : Fin d, ∑ k, ((NO⁻¹ ⟨j, hj⟩ k : O) : ℂ) * (N k m : ℂ) =
      if (⟨j, hj⟩ : Fin d) = m then 1 else 0 := fun m => by
    have e := congrArg (fun M => (M ⟨j, hj⟩ m : ℂ))
      (Matrix.nonsing_inv_mul NO hNO)
    simp only [Matrix.mul_apply, Matrix.one_apply] at e
    push_cast at e
    simpa [NO, apply_ite] using e
  have key : v ^ j = ∑ k : Fin d, C ((NO⁻¹ ⟨j, hj⟩ k : O) : ℂ) *
      ∑ m : Fin d, C (N k m : ℂ) * v ^ (m : ℕ) := by
    simp only [mul_sum, ← mul_assoc, ← C_mul]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum, hinv]
    simp [apply_ite]
  rw [key, ← sum_sub_distrib]
  refine dvd_sum fun k _ => ?_
  rw [← mul_sub]
  exact (dvd_sub_comm.1 (hN k)).mul_left _

/-- Modulo the colour relation every power of `(z + 2) / h` is an `O`-combination of the colours
`η ω_k`, `k < d`. -/
theorem exists_dvd_vColourPow_sub_twistedColor (hd : p = 2 * d + 1)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    (n : ℕ) :
    ∃ c : Fin d → ℂ, (∀ k, c k ∈ O) ∧
      Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1) ∣
        (C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ n -
          ∑ k : Fin d, C (c k) *
            (C (WRT.eta p A) * WRT.twistedColor A (WRT.levelColours p) (k : ℤ)) := by
  obtain ⟨b, hb, hdvd⟩ := exists_vColourPow_eq_sum hd hA hAO n
  choose c hc hcdvd using fun j : Fin d => exists_dvd_vColourPow_sub_sum hd hA hAO hI j.2
  refine ⟨fun k => ∑ j : Fin d, b j * c j k,
    fun k => O.sum_mem fun j _ => O.mul_mem (hb _) (hc j k), ?_⟩
  set v : ℂ[X] := C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)
  set w : Fin d → ℂ[X] := fun k =>
    C (WRT.eta p A) * WRT.twistedColor A (WRT.levelColours p) (k : ℤ)
  have e : ∑ k : Fin d, C (∑ j : Fin d, b j * c j k) * w k =
      ∑ j : Fin d, C (b j) * ∑ k : Fin d, C (c j k) * w k := by
    simp only [map_sum, C_mul, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [show v ^ n - ∑ k : Fin d, C (∑ j : Fin d, b j * c j k) * w k =
    (v ^ n - ∑ j ∈ range d, C (b j) * v ^ j) +
      ∑ j : Fin d, C (b j) * (v ^ (j : ℕ) - ∑ k : Fin d, C (c j k) * w k) by
    rw [e, ← Fin.sum_univ_eq_sum_range]
    simp only [mul_sub, sum_sub_distrib]
    ring]
  exact dvd_add hdvd (dvd_sum fun j _ => (hcdvd j).mul_left _)

end KirbyColour
