/-
Torsion coefficients from the greatest shifts of a linear lattice.
-/
import Canon.Lemmas.FloerLinks.Greene.PeriodicSum
import Canon.Lemmas.FloerLinks.Greene.ShiftSum

/-!
# Torsion coefficients from greatest shifts

For a string of numerator `p` and denominator `q` and `m` with `m ^ 2 + q = p t`, the class `i` of
a surgery of slope `p` goes to the class `-m (p + 2 i) + p t` of the linear lattice, and
`latticeTorsion i` is half the difference of the quadratic shift of slope `p` and the greatest
shift there.  A periodic integer function whose second difference has, at the `p`-th roots of
unity, the values of the torsion of `L(p, q)` differs from it by a constant, which the sum over a
period fixes.

## Main definitions

* `FloerLinks.Greene.slopeShift`, `FloerLinks.Greene.shiftClass`,
  `FloerLinks.Greene.latticeTorsion`.

## Main results

* `FloerLinks.Greene.sum_latticeTorsion`: the sum over a period.
* `FloerLinks.Greene.eq_latticeTorsion`: the uniqueness.
-/

namespace FloerLinks.Greene

open Finset _root_.Greene

/-- The shift of slope `p` at the representative of `i` in `[0, p)`. -/
def slopeShift (p : ℕ) (i : ℤ) : ℚ :=
  ((2 * ((i % p : ℤ) : ℚ) - p) ^ 2 / p - 1) / 4

/-- The class of the linear lattice of the class `i` of the surgery. -/
def shiftClass (p : ℕ) (m t i : ℤ) : ℤ :=
  -m * (p + 2 * i) + p * t

/-- Half the difference of the shift of slope `p` and the greatest shift. -/
noncomputable def latticeTorsion (l : List ℤ) (p : ℕ) (m t i : ℤ) : ℚ :=
  (slopeShift p i - maxShift l (shiftClass p m t i)) / 2

/-- The second difference of the torsion coefficients, corrected at zero. -/
noncomputable def latticeCoefficient (l : List ℤ) (p : ℕ) (m t i : ℤ) : ℚ :=
  (if (p : ℤ) ∣ i then 1 else 0) + latticeTorsion l p m t (i - 1) -
    2 * latticeTorsion l p m t i + latticeTorsion l p m t (i + 1)

section Data

variable {l : List ℤ} {p : ℕ} {m t : ℤ} (hl : ∀ x ∈ l, (2 : ℤ) ≤ x) (hp : num l = p) (hp2 : 2 ≤ p)
  (hm : m ^ 2 + den l = p * t)

/-- Below `p` the only multiple of `p` is zero. -/
theorem natCast_dvd_natCast_iff_eq_zero {p i : ℕ} (hi : i < p) : (p : ℤ) ∣ (i : ℤ) ↔ i = 0 :=
  ⟨fun h => Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h) hi, fun h => by simp [h]⟩

/-- The shift of the slope `p` is `p`-periodic. -/
theorem periodic_slopeShift (p : ℕ) : Function.Periodic (slopeShift p) (p : ℤ) := fun i => by
  simp [slopeShift]

/-- The closed form of the shift on `[0, p]`, both ends included. -/
theorem slopeShift_eq {p : ℕ} {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ p) :
    slopeShift p i = ((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 := by
  rcases h1.eq_or_lt with rfl | h
  · simp [slopeShift]; ring
  · rw [slopeShift, Int.emod_eq_of_lt h0 h]

/-- The shift of the slope is even in the class. -/
theorem slopeShift_neg {p : ℕ} (i : ℤ) : slopeShift p (-i) = slopeShift p i := by
  by_cases hd : (p : ℤ) ∣ i
  · simp [slopeShift, Int.emod_eq_zero_of_dvd hd, Int.emod_eq_zero_of_dvd (dvd_neg.2 hd)]
  · rw [slopeShift, slopeShift, Int.neg_emod_eq_sub_emod, Int.sub_emod, Int.emod_self, zero_sub,
      Int.neg_emod, if_neg (fun h => hd (by
        have := dvd_add h (dvd_mul_right (p : ℤ) (i / p))
        rwa [Int.emod_add_mul_ediv] at this)), Int.natAbs_natCast, Int.emod_emod]
    push_cast
    ring

/-- Modulo even integers the shift of slope `p` is one quadratic function. -/
theorem exists_slopeShift_eq {p : ℕ} (hp : 0 < p) (i : ℤ) :
    ∃ c : ℤ, slopeShift p i = ((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 + 2 * c := by
  have h : ((i % p : ℤ) : ℚ) = i - p * (i / p : ℤ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast Int.emod_add_mul_ediv i p
  set k := i / (p : ℤ)
  obtain ⟨c, hc⟩ := (Int.even_mul_succ_self k).mul_left (p : ℤ)
  refine ⟨c - i * k, ?_⟩
  have hc' : (p : ℚ) * (k * (k + 1)) = c + c := by exact_mod_cast hc
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [slopeShift, h]
  push_cast
  field_simp
  linear_combination (4 * (p : ℚ)) * hc'

include hp in
/-- The torsion coefficients of the lattice depend only on the class modulo `p`. -/
theorem periodic_latticeTorsion : Function.Periodic (latticeTorsion l p m t) (p : ℤ) := fun i => by
  rw [latticeTorsion, latticeTorsion, periodic_slopeShift p i,
    maxShift_congr (N' := shiftClass p m t i) ⟨-m, by rw [hp]; simp only [shiftClass]; ring⟩]

include hp in
/-- The coefficients of the lattice depend only on the class modulo `p`. -/
theorem periodic_latticeCoefficient :
    Function.Periodic (latticeCoefficient l p m t) (p : ℤ) := fun i => by
  have hg := periodic_latticeTorsion (l := l) (m := m) (t := t) hp
  simp only [latticeCoefficient, dvd_add_self_right, add_sub_right_comm i _ (1 : ℤ),
    add_right_comm i _ (1 : ℤ), hg _]

include hp hm in
/-- The classes reached are characteristic. -/
theorem even_shiftClass (i : ℤ) : Even (shiftClass p m t i + num l + den l + 1) := by
  have h : Even ((m + 1) * ((p : ℤ) + 1)) := by
    rcases Int.even_or_odd (p : ℤ) with hpe | hpo
    · rcases Int.even_or_odd m with hme | hmo
      · have hq : Even (den l) := by
          rw [show den l = p * t - m ^ 2 by linear_combination hm]
          exact (hpe.mul_right t).sub (hme.pow_of_ne_zero two_ne_zero)
        have := (isCoprime_num_den l).isUnit_of_dvd' (hp ▸ even_iff_two_dvd.1 hpe)
          (even_iff_two_dvd.1 hq)
        rw [Int.isUnit_iff] at this
        omega
      · exact (hmo.add_odd odd_one).mul_right _
    · exact (hpo.add_odd odd_one).mul_left _
  obtain ⟨k, hk⟩ := h
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self m
  refine ⟨k - m * p - m * i + den l + c - m, ?_⟩
  rw [hp, shiftClass]
  linear_combination hk + hc + -1 * hm

include hl hp hp2 hm in
/-- The greatest shift changes along the step `m` by the balanced representative. -/
theorem maxShift_step (i : ℤ) :
    maxShift l (shiftClass p m t (i + m)) - maxShift l (shiftClass p m t i) =
      -(balancedMod (shiftClass p m t i + den l) p : ℚ) / p := by
  set J := balancedMod (shiftClass p m t i + den l) p
  obtain ⟨c, hc⟩ := dvd_sub_balancedMod (shiftClass p m t i + den l) (p : ℤ)
  obtain ⟨h1, h2⟩ := balancedMod_mem (m := (p : ℤ)) (by omega) (shiftClass p m t i + den l)
  have hev := even_shiftClass hp hm i
  have hpar : Even (J + num l + 1) := by
    rw [Int.even_iff, hp] at hev
    rw [Int.even_iff, hp]
    have : (2 * (p : ℤ) * c) % 2 = 0 := by rw [mul_assoc, Int.mul_emod_right]
    omega
  have hJ : J ≠ p := fun h => by rw [h, hp, Int.even_iff] at hpar; omega
  have e := maxShift_sub_maxShift l hl J (by rw [hp, abs_lt]; omega) hpar
  rw [maxShift_congr (N := shiftClass p m t i) (N' := J - den l)
      ⟨c, by rw [hp]; linear_combination hc⟩,
    maxShift_congr (N := shiftClass p m t (i + m)) (N' := J + den l)
      ⟨c - t, by rw [hp]; simp only [J, shiftClass] at hc ⊢; linear_combination hc - 2 * hm⟩, e, hp]
  norm_cast

include hl hp hp2 hm in
/-- Between classes `m` apart the torsion coefficients differ by an integer. -/
theorem exists_int_latticeTorsion_step (i : ℤ) :
    ∃ z : ℤ, latticeTorsion l p m t (i + m) - latticeTorsion l p m t i = z := by
  obtain ⟨c₁, h₁⟩ := exists_slopeShift_eq (show 0 < p by omega) (i + m)
  obtain ⟨c₂, h₂⟩ := exists_slopeShift_eq (show 0 < p by omega) i
  obtain ⟨c, hc⟩ := dvd_sub_balancedMod (shiftClass p m t i + den l) (p : ℤ)
  have e := maxShift_step hl hp hp2 hm i
  refine ⟨t - m - c + c₁ - c₂, ?_⟩
  have hc' := congrArg (Int.cast : ℤ → ℚ) hc
  have hm' := congrArg (Int.cast : ℤ → ℚ) hm
  simp only [shiftClass] at hc' e
  push_cast at hc' hm' e
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [latticeTorsion, h₁, h₂]
  simp only [shiftClass]
  push_cast
  field_simp at e ⊢
  linear_combination (-4) * e - 4 * hc' + 4 * hm'

include hp hm in
/-- The step `m` is prime to `p`. -/
theorem isCoprime_step : IsCoprime m (p : ℤ) := by
  obtain ⟨a, b, h⟩ := isCoprime_num_den l
  rw [hp] at h
  exact ⟨-b * m, a + b * t, by linear_combination h - b * hm⟩

include hl hp hp2 hm in
/-- The differences of the torsion coefficients are integers. -/
theorem exists_int_latticeTorsion_sub (i j : ℤ) :
    ∃ z : ℤ, latticeTorsion l p m t i - latticeTorsion l p m t j = z := by
  let H : AddSubgroup ℤ :=
    { carrier := {d | ∀ i, ∃ z : ℤ, latticeTorsion l p m t (i + d) - latticeTorsion l p m t i = z}
      zero_mem' := fun i => ⟨0, by simp⟩
      add_mem' := fun {a b} ha hb i => by
        obtain ⟨x, hx⟩ := ha i
        obtain ⟨y, hy⟩ := hb (i + a)
        exact ⟨x + y, by rw [← add_assoc]; push_cast; linarith⟩
      neg_mem' := fun {a} ha i => by
        obtain ⟨x, hx⟩ := ha (i + -a)
        exact ⟨-x, by rw [neg_add_cancel_right] at hx; push_cast; linarith⟩ }
  have hmH : m ∈ H := exists_int_latticeTorsion_step hl hp hp2 hm
  have hpH : (p : ℤ) ∈ H := fun i => ⟨0, by rw [periodic_latticeTorsion hp i]; simp⟩
  obtain ⟨a, b, hab⟩ := isCoprime_step hp hm
  have h1 : (i - j) * (a * m + b * p) ∈ H := by
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_mem (by simpa using H.zsmul_mem hmH ((i - j) * a))
      (by simpa using H.zsmul_mem hpH ((i - j) * b))
  rw [hab, mul_one] at h1
  obtain ⟨z, hz⟩ := h1 j
  exact ⟨z, by rw [add_sub_cancel] at hz; exact hz⟩

include hl hp hp2 hm in
/-- The coefficients of the lattice are integers. -/
theorem exists_int_latticeCoefficient (i : ℤ) : ∃ z : ℤ, latticeCoefficient l p m t i = z := by
  obtain ⟨x, hx⟩ := exists_int_latticeTorsion_sub hl hp hp2 hm (i - 1) i
  obtain ⟨y, hy⟩ := exists_int_latticeTorsion_sub hl hp hp2 hm (i + 1) i
  refine ⟨(if (p : ℤ) ∣ i then 1 else 0) + x + y, ?_⟩
  rw [latticeCoefficient]
  push_cast
  rw [← hx, ← hy]
  ring

include hl hp hm in
/-- The torsion coefficients of the lattice are even in the class. -/
theorem latticeTorsion_neg (i : ℤ) : latticeTorsion l p m t (-i) = latticeTorsion l p m t i := by
  rw [latticeTorsion, latticeTorsion, slopeShift_neg,
    maxShift_congr (N := shiftClass p m t (-i)) (N' := -shiftClass p m t i)
      ⟨t - m, by rw [hp]; simp only [shiftClass]; ring⟩, maxShift_neg hl (even_shiftClass hp hm i)]

include hl hp hm in
/-- The coefficients of the lattice are even in the class. -/
theorem latticeCoefficient_neg (i : ℤ) :
    latticeCoefficient l p m t (-i) = latticeCoefficient l p m t i := by
  have h := latticeTorsion_neg hl hp hm
  simp only [latticeCoefficient, dvd_neg]
  rw [h i, show -i - 1 = -(i + 1) by ring, h, show -i + 1 = -(i - 1) by ring, h]
  ring

/-- The sum of the shifts of slope `p`. -/
theorem sum_slopeShift {p : ℕ} (hp : 0 < p) :
    ∑ i ∈ range p, slopeShift p i = p * dedekindSum 1 p := by
  have h := dedekindSum_reciprocity one_pos hp (Nat.coprime_one_left p)
  have h0 : dedekindSum (p : ℤ) 1 = 0 := by simp [dedekindSum]
  rw [h0] at h
  have e : ∀ i ∈ range p, slopeShift p (i : ℤ) = -((1 - (-(p : ℚ) + 2 * i) ^ 2 / p) / 4) :=
    fun i hi => by
      rw [slopeShift_eq (by omega) (by exact_mod_cast (mem_range.1 hi).le)]
      push_cast
      ring
  rw [sum_congr rfl e, sum_neg_distrib, sum_range_square]
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  push_cast at h
  field_simp at h ⊢
  linear_combination (-1 : ℚ) * h

include hl hp hp2 hm in
/-- **The sum over a period** of the torsion coefficients of the lattice. -/
theorem sum_latticeTorsion :
    ∑ i ∈ range p, latticeTorsion l p m t i =
      p * (dedekindSum (den l) p + dedekindSum 1 p) / 2 := by
  have hpar := even_shiftClass hp hm
  have h0 : NeZero p := ⟨by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, shiftClass p m t 0 - (1 - num l - den l) = 2 * s := by
    have := hpar 0
    rw [Int.even_iff] at this
    exact ⟨(shiftClass p m t 0 - (1 - num l - den l)) / 2, by omega⟩
  have hsum : ∑ i ∈ range p, maxShift l (shiftClass p m t i) = windowSum l (num l).toNat := by
    rw [windowSum, show (num l).toNat = p by omega]
    rw [← sum_range_affine (f := fun k : ℤ => maxShift l (1 - num l - den l + 2 * k))
      (fun k => maxShift_congr ⟨1, by rw [hp]; ring⟩) (u := -m) (isCoprime_step hp hm).neg_left s]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    simp only [shiftClass] at hs ⊢
    linear_combination hs
  simp only [latticeTorsion, sub_div, sum_sub_distrib, ← sum_div]
  rw [hsum, sum_maxShift l hl, sum_slopeShift (by omega), hp, Int.toNat_natCast]
  push_cast
  ring

/-- The second difference of the shift of slope `p`. -/
theorem slopeShift_second_difference {p : ℕ} (hp : 2 ≤ p) (i : ℤ) :
    slopeShift p (i - 1) - 2 * slopeShift p i + slopeShift p (i + 1) =
      2 / p - 2 * if (p : ℤ) ∣ i then 1 else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨e, k, he0, hep, rfl⟩ : ∃ e k : ℤ, 0 ≤ e ∧ e < p ∧ i = e + k * p :=
    ⟨i % p, i / p, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp0,
      by rw [mul_comm]; exact (Int.emod_add_mul_ediv i p).symm⟩
  have hk : ∀ x, slopeShift p (x + k * p) = slopeShift p x := fun x => by simp [slopeShift]
  have hd : (p : ℤ) ∣ e + k * p ↔ e = 0 := by
    rw [dvd_add_left (dvd_mul_left _ _)]
    exact ⟨fun h => Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega), fun h => h ▸ dvd_zero _⟩
  rw [show e + k * p - 1 = e - 1 + k * p by ring, show e + k * p + 1 = e + 1 + k * p by ring,
    hk, hk, hk]
  simp only [hd]
  rw [slopeShift_eq (p := p) (i := e) he0 hep.le,
    slopeShift_eq (p := p) (i := e + 1) (by omega) (by omega)]
  by_cases h0 : e = 0
  · subst h0
    rw [show (0 : ℤ) - 1 = -1 by rfl, slopeShift_neg,
      slopeShift_eq (p := p) (i := 1) (by omega) (by omega), if_pos rfl]
    push_cast
    field_simp
    ring
  · rw [slopeShift_eq (p := p) (i := e - 1) (by omega) (by omega), if_neg h0]
    push_cast
    field_simp
    ring

include hl hp hp2 hm in
/-- Along a step that lowers the class by two the change along `m` jumps once in a period. -/
theorem exists_maxShift_step_step {a : ℤ} (ha : (p : ℤ) ∣ m * a - 1) :
    ∃ i₀ : ℤ, ∀ i : ℤ,
      (maxShift l (shiftClass p m t (i + a + m)) - maxShift l (shiftClass p m t (i + a))) -
        (maxShift l (shiftClass p m t (i + m)) - maxShift l (shiftClass p m t i)) =
          2 / p - 2 * if (p : ℤ) ∣ i - i₀ then 1 else 0 := by
  obtain ⟨s, hs⟩ : ∃ s, shiftClass p m t 0 + den l + p - 1 = 2 * s := by
    have := even_shiftClass hp hm 0
    rw [Int.even_iff, hp] at this
    exact ⟨(shiftClass p m t 0 + den l + p - 1) / 2, by omega⟩
  obtain ⟨u, hu⟩ := ha
  -- the class of `i` is the smallest representative exactly for `m i = s`
  refine ⟨a * s, fun i => ?_⟩
  have hd : (p : ℤ) ∣ i - a * s ↔ (p : ℤ) ∣ s - m * i :=
    ⟨fun ⟨c, hc⟩ => ⟨-m * c - u * s, by linear_combination (-m) * hc - s * hu⟩,
      fun h => (isCoprime_step hp hm).symm.dvd_of_dvd_mul_left <| by
        obtain ⟨c, hc⟩ := h
        exact ⟨-c - u * s, by linear_combination -hc - s * hu⟩⟩
  rw [maxShift_step hl hp hp2 hm, maxShift_step hl hp hp2 hm]
  simp only [hd, balancedMod]
  set X := shiftClass p m t i + den l + p - 1
  have hX : X = 2 * (s - m * i) := by simp only [X, shiftClass] at hs ⊢; linear_combination hs
  have hX' : (shiftClass p m t (i + a) + den l + p - 1) % (2 * (p : ℤ)) = (X - 2) % (2 * p) := by
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ⟨-u, ?_⟩)
    simp only [X, shiftClass]
    linear_combination (-2) * hu
  rw [hX', hX, show (2 : ℤ) * (s - m * i) - 2 = 2 * (s - m * i - 1) by ring,
    Int.mul_emod_mul_of_pos _ _ (by omega : (0 : ℤ) < 2),
    Int.mul_emod_mul_of_pos _ _ (by omega : (0 : ℤ) < 2)]
  set y := s - m * i
  have hp0 : (0 : ℤ) < p := by omega
  by_cases hy : (p : ℤ) ∣ y
  · have h1 : (y - 1) % (p : ℤ) = p - 1 := by
      obtain ⟨c, hc⟩ := hy
      rw [hc, show (p : ℤ) * c - 1 = p - 1 + p * (c - 1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1, Int.emod_eq_zero_of_dvd hy, if_pos hy]
    push_cast
    field_simp
    ring
  · have h1 : (y - 1) % (p : ℤ) = y % p - 1 := by
      have h2 : 0 < y % (p : ℤ) := (Int.emod_nonneg _ (by omega)).lt_of_ne fun h =>
        hy (Int.dvd_of_emod_eq_zero h.symm)
      have h3 := Int.emod_lt_of_pos y hp0
      rw [show y - 1 = y % p - 1 + p * (y / p) by
          linear_combination -Int.emod_add_mul_ediv y p, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1, if_neg hy]
    push_cast
    field_simp
    ring

/-- The sum at a root of unity other than one of the indicator of a residue. -/
theorem sum_const_sub_indicator {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (h1 : ω ≠ 1)
    (c i₀ : ℤ) :
    ∑ i ∈ range p, ((c : ℂ) / p - 2 * if (p : ℤ) ∣ (i : ℤ) - i₀ then 1 else 0) * ω ^ (i : ℤ) =
      -2 * ω ^ i₀ := by
  have h0 : ω ≠ 0 := fun h => by simp [h, zero_pow (NeZero.ne p)] at hω
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, zpow_natCast, geom_sum_eq h1, hω,
    sub_self, zero_div, mul_zero, zero_sub, neg_mul]
  have hsub := sum_range_add_zpow (p := p) (f := fun i : ℤ => if (p : ℤ) ∣ i then 1 else 0)
    (fun i => by simp [dvd_add_self_right]) hω (-i₀)
  simp only [zpow_natCast, neg_neg, ← sub_eq_add_neg] at hsub
  rw [hsub, sum_eq_single_of_mem 0 (mem_range.2 (NeZero.pos p)) fun i hi hi0 => by
    rw [if_neg (fun h => hi0 ((natCast_dvd_natCast_iff_eq_zero (mem_range.1 hi)).1 h)), zero_mul]]
  simp

include hl hp hp2 hm in
/-- The sums of the second difference at the roots of unity are the torsion of the lens space. -/
theorem exists_sum_latticeCoefficient_zpow {a : ℤ} (ha : (p : ℤ) ∣ m * a - 1) :
    ∃ e : ℤ, ∀ ω : ℂ, ω ^ p = 1 → ω ≠ 1 →
      (∑ i ∈ range p, (latticeCoefficient l p m t i : ℂ) * ω ^ (i : ℤ)) *
          (ω ^ a - 1) * (ω ^ (-m) - 1) = -ω ^ e * (ω - 1) ^ 2 := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨i₀, hi₀⟩ := exists_maxShift_step_step hl hp hp2 hm ha
  refine ⟨a + i₀ - 1, fun ω hω h1 => ?_⟩
  have h0 : ω ≠ 0 := fun h => by simp [h, zero_pow (NeZero.ne p)] at hω
  set Q : ℤ → ℂ := fun i => (slopeShift p i : ℂ) with hQdef
  set M : ℤ → ℂ := fun i => (maxShift l (shiftClass p m t i) : ℂ) with hMdef
  have hQ : Function.Periodic Q (p : ℤ) := fun i => by simp [Q, periodic_slopeShift p i]
  have hM : Function.Periodic M (p : ℤ) := fun i => by
    simp only [M]
    rw [maxShift_congr (N' := shiftClass p m t i) ⟨-m, by rw [hp]; simp only [shiftClass]; ring⟩]
  set FQ := ∑ i ∈ range p, Q i * ω ^ (i : ℤ)
  set FM := ∑ i ∈ range p, M i * ω ^ (i : ℤ)
  have hFQ : (ω + ω⁻¹ - 2) * FQ = -2 := by
    have h := sum_const_sub_indicator hω h1 2 0
    rw [sum_congr rfl fun (i : ℕ) _ => show _ =
        (Q ((i : ℤ) + -1) - 2 * Q i + Q ((i : ℤ) + 1)) * ω ^ (i : ℤ) by
      have := congrArg (Rat.cast : ℚ → ℂ) (slopeShift_second_difference hp2 i)
      push_cast at this
      rw [← sub_eq_add_neg, hQdef]
      simp only [sub_zero]
      rw [this]
      split_ifs <;> simp] at h
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum,
      sum_range_add_zpow hQ hω, neg_neg, zpow_one, zpow_neg, zpow_zero, mul_one] at h
    linear_combination h
  have hFM : (ω ^ (-a) - 1) * (ω ^ (-m) - 1) * FM = -2 * ω ^ i₀ := by
    have h := sum_const_sub_indicator hω h1 2 i₀
    rw [sum_congr rfl fun (i : ℕ) _ => show _ =
        (M ((i : ℤ) + (a + m)) - M ((i : ℤ) + a) - (M ((i : ℤ) + m) - M i)) * ω ^ (i : ℤ) by
      have := congrArg (Rat.cast : ℚ → ℂ) (hi₀ i)
      push_cast at this
      rw [← add_assoc, hMdef]
      simp only []
      rw [this]
      split_ifs <;> simp] at h
    simp only [sub_mul, sum_sub_distrib, sum_range_add_zpow hM hω, neg_add, zpow_add₀ h0] at h
    linear_combination h
  have hH : (∑ i ∈ range p, (latticeCoefficient l p m t i : ℂ) * ω ^ (i : ℤ)) =
      -(ω + ω⁻¹ - 2) * FM / 2 := by
    rw [sum_congr rfl fun (i : ℕ) _ => show _ =
        ((if (p : ℤ) ∣ ((i : ℤ) - 0) then 1 else 0) + ((Q ((i : ℤ) + -1) - M ((i : ℤ) + -1)) / 2 -
          2 * ((Q i - M i) / 2) + (Q ((i : ℤ) + 1) - M ((i : ℤ) + 1)) / 2)) * ω ^ (i : ℤ) by
      simp only [latticeCoefficient, latticeTorsion, Q, M, ← sub_eq_add_neg, sub_zero]
      split_ifs <;> push_cast <;> ring]
    have hind : ∑ i ∈ range p, (if (p : ℤ) ∣ ((i : ℤ) - 0) then 1 else 0) * ω ^ (i : ℤ) = (1 : ℂ) :=
      by
      have h := sum_const_sub_indicator hω h1 0 0
      simp only [Int.cast_zero, zero_div, zero_sub, neg_mul, mul_assoc, ← mul_sum, sum_neg_distrib,
        neg_inj, zpow_zero, mul_one] at h
      simpa using mul_left_cancel₀ two_ne_zero (h.trans (mul_one 2).symm)
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, hind, mul_assoc,
      div_mul_eq_mul_div,
      ← sum_div, ← mul_sum, sum_range_add_zpow hQ hω, sum_range_add_zpow hM hω, neg_neg, zpow_one,
      zpow_neg]
    linear_combination hFQ / 2
  rw [hH, zpow_sub_one₀ h0, zpow_add₀ h0]
  rw [zpow_neg ω a] at hFM
  have hA : ω ^ a ≠ 0 := zpow_ne_zero _ h0
  field_simp at hFM ⊢
  linear_combination (ω - 1) ^ 2 * hFM

variable {T c : ℤ → ℤ}

include hl hp hp2 hm in
/-- A symmetric periodic integer function with the sums of the lens space torsion is a translate
of the second difference of the torsion coefficients of the lattice. -/
theorem exists_translate_latticeCoefficient {a : ℤ} (ha : (p : ℤ) ∣ m * a - 1)
    (hcp : Function.Periodic c (p : ℤ)) (hc1 : ∑ i ∈ range p, c i = 1) {ε : ℤˣ} {j : ℤ}
    (hc : ∀ ω : ℂ, ω ^ p = 1 → ω ≠ 1 →
      (∑ i ∈ range p, (c i : ℂ) * ω ^ (i : ℤ)) * (ω ^ a - 1) * (ω ^ (-m) - 1) =
        ((ε : ℤ) : ℂ) * ω ^ j * (ω - 1) ^ 2) :
    ∃ d : ℤ, ∀ i, (c i : ℚ) = latticeCoefficient l p m t (i + d) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨e, he⟩ := exists_sum_latticeCoefficient_zpow hl hp hp2 hm ha
  set h : ℤ → ℂ := fun i => (latticeCoefficient l p m t i : ℂ) with hhdef
  have hper : Function.Periodic h (p : ℤ) := fun i => by
    simp [h, periodic_latticeCoefficient hp i]
  have hcC : Function.Periodic (fun i => (c i : ℂ)) (p : ℤ) := fun i => by simp [hcp i]
  have hh1 : ∑ i ∈ range p, latticeCoefficient l p m t i = 1 := by
    have hg := periodic_latticeTorsion (l := l) (m := m) (t := t) hp
    simp only [latticeCoefficient, sub_eq_add_neg _ (1 : ℤ)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have e₁ := fun d : ℤ => sum_range_affine (p := p) hg (u := 1) isCoprime_one_left d
    simp only [one_mul] at e₁
    rw [e₁ (-1), e₁ 1, sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun i hi hi0 => by
      rw [if_neg fun h => hi0 ((natCast_dvd_natCast_iff_eq_zero (mem_range.1 hi)).1 h)]]
    simp
    ring
  -- the sums agree up to the sign
  have hkey : ∀ ω : ℂ, ω ^ p = 1 → ω ≠ 1 → ∑ i ∈ range p, (c i : ℂ) * ω ^ (i : ℤ) =
      -((ε : ℤ) : ℂ) * ∑ i ∈ range p, h ((i : ℤ) + (e - j)) * ω ^ (i : ℤ) := fun ω hω h1 => by
    have h0 : ω ≠ 0 := fun h => by simp [h, zero_pow (NeZero.ne p)] at hω
    rw [sum_range_add_zpow hper hω, neg_sub, zpow_sub₀ h0]
    have hd : ω ^ a - 1 ≠ 0 ∧ ω ^ (-m) - 1 ≠ 0 := by
      constructor <;> intro hz <;> refine h1 ?_
      · obtain ⟨u, hu⟩ := ha
        rw [← zpow_one ω, show (1 : ℤ) = a * m + p * -u by linear_combination -hu, zpow_add₀ h0,
          zpow_mul, sub_eq_zero.1 hz, one_zpow, zpow_mul, zpow_natCast, hω, one_zpow, mul_one]
      · obtain ⟨u, hu⟩ := ha
        rw [← zpow_one ω, show (1 : ℤ) = -m * -a + p * -u by linear_combination -hu, zpow_add₀ h0,
          zpow_mul, sub_eq_zero.1 hz, one_zpow, zpow_mul, zpow_natCast, hω, one_zpow, mul_one]
    refine mul_right_cancel₀ (mul_ne_zero hd.1 hd.2) ?_
    rw [← mul_assoc, hc ω hω h1]
    have hE := zpow_ne_zero e h0
    have := he ω hω h1
    simp only [h] at this ⊢
    field_simp
    linear_combination this
  rcases Int.units_eq_one_or ε with rfl | rfl
  · -- the other sign only fits the period two
    have hz := eq_zero_of_forall_sum_zpow_eq_zero (p := p)
      (f := fun i => (c i : ℂ) + h (i + (e - j)) - 2 / p)
      (fun i => by simp [hcp i, add_right_comm i _ (e - j), hper _]) fun ω hω => by
        simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, zpow_natCast]
        by_cases h1 : ω = 1
        · subst h1
          have e₁ := sum_range_affine (p := p) hper (u := 1) isCoprime_one_left (e - j)
          simp only [one_mul] at e₁
          simp only [one_pow, mul_one, e₁, sum_const, card_range, nsmul_eq_mul]
          rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne p)), ← Int.cast_sum, hc1]
          simp only [h, ← Rat.cast_sum, hh1]
          norm_num
        · have := hkey ω hω h1
          simp only [Units.val_one, Int.cast_one, zpow_natCast] at this
          rw [geom_sum_eq h1, hω, this]
          ring
    obtain ⟨z, hz'⟩ := exists_int_latticeCoefficient hl hp hp2 hm (0 + (e - j))
    have h2 : p = 2 := by
      have := hz 0
      simp only [h, hz', sub_eq_zero, Rat.cast_intCast] at this
      rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne p))] at this
      have h3 : (c 0 + z) * (p : ℤ) = 2 := by exact_mod_cast this
      have : (p : ℤ) ∣ 2 := ⟨c 0 + z, by linear_combination -h3⟩
      have := Int.le_of_dvd two_pos this
      omega
    subst h2
    refine ⟨e - j + 1, fun i => ?_⟩
    have h3 := hz i
    have e₁ := sum_range_affine (p := 2) hper (u := 1) isCoprime_one_left (i + (e - j))
    simp only [sum_range_succ, sum_range_zero, zero_add, one_mul, Nat.cast_zero, Nat.cast_one] at e₁
    simp only [Nat.cast_ofNat, div_self (two_ne_zero' ℂ)] at h3
    have h4 : h 0 + h 1 = 1 := by
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one] at hh1
      simp only [h]
      exact_mod_cast hh1
    have : (c i : ℂ) = h (i + (e - j + 1)) := by
      rw [show i + (e - j + 1) = 1 + (i + (e - j)) by ring]
      linear_combination h3 - e₁ - h4
    simp only [h] at this
    exact_mod_cast this
  · refine ⟨e - j, fun i => ?_⟩
    have hz := eq_zero_of_forall_sum_zpow_eq_zero (p := p)
      (f := fun i => (c i : ℂ) - h (i + (e - j)))
      (fun i => by simp [hcp i, add_right_comm i _ (e - j), hper _]) (fun ω hω => by
        simp only [sub_mul, sum_sub_distrib]
        by_cases h1 : ω = 1
        · subst h1
          have e₁ := sum_range_affine (p := p) hper (u := 1) isCoprime_one_left (e - j)
          simp only [one_mul] at e₁
          simp only [one_zpow, mul_one, e₁]
          rw [← Int.cast_sum, hc1]
          simp only [h, ← Rat.cast_sum, hh1]
          norm_num
        · rw [hkey ω hω h1]
          simp) i
    simp only [h, sub_eq_zero] at hz
    exact_mod_cast hz

include hl hp hp2 hm in
/-- **Uniqueness.** A symmetric periodic integer function whose second difference has the torsion
of the lens space at the roots of unity and whose sum is that of the lattice is the torsion
coefficient function of the lattice. -/
theorem eq_latticeTorsion {a : ℤ} (ha : (p : ℤ) ∣ m * a - 1)
    (hTp : Function.Periodic T (p : ℤ)) (hTs : ∀ i, T (-i) = T i)
    (hTc : ∀ i, c i = (if (p : ℤ) ∣ i then 1 else 0) + T (i - 1) - 2 * T i + T (i + 1))
    {ε : ℤˣ} {j : ℤ}
    (hc : ∀ ω : ℂ, ω ^ p = 1 → ω ≠ 1 →
      (∑ i ∈ range p, (c i : ℂ) * ω ^ (i : ℤ)) * (ω ^ a - 1) * (ω ^ (-m) - 1) =
        ((ε : ℤ) : ℂ) * ω ^ j * (ω - 1) ^ 2)
    (hsum : (∑ i ∈ range p, (T i : ℚ)) = p * (dedekindSum (den l) p + dedekindSum 1 p) / 2)
    (i : ℤ) : (T i : ℚ) = latticeTorsion l p m t i := by
  have : NeZero p := ⟨by omega⟩
  have hcp : Function.Periodic c (p : ℤ) := fun i => by
    simp only [hTc, dvd_add_self_right, add_sub_right_comm i _ (1 : ℤ),
      add_right_comm i _ (1 : ℤ), hTp _]
  have hcs : ∀ i, c (-i) = c i := fun i => by
    simp only [hTc, dvd_neg]
    rw [hTs i, show -i - 1 = -(i + 1) by ring, hTs, show -i + 1 = -(i - 1) by ring, hTs]
    ring
  have hc1 : ∑ i ∈ range p, c i = 1 := by
    simp only [hTc, sub_eq_add_neg _ (1 : ℤ)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have e₁ := fun d : ℤ => sum_range_affine (p := p) hTp (u := 1) isCoprime_one_left d
    simp only [one_mul] at e₁
    rw [e₁ (-1), e₁ 1, sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun i hi hi0 => by
      rw [if_neg fun h => hi0 ((natCast_dvd_natCast_iff_eq_zero (mem_range.1 hi)).1 h)]]
    simp
    ring
  obtain ⟨d, hd⟩ := exists_translate_latticeCoefficient hl hp hp2 hm ha hcp hc1 hc
  set g := latticeTorsion l p m t with hg
  have hgp : Function.Periodic g (p : ℤ) := periodic_latticeTorsion hp
  have hgs : ∀ i, g (-i) = g i := latticeTorsion_neg hl hp hm
  set h := latticeCoefficient l p m t with hh
  -- the translation is a half period
  have h2d : (p : ℤ) ∣ 2 * d := by
    obtain ⟨e, he⟩ := exists_sum_latticeCoefficient_zpow hl hp hp2 hm ha
    have hper : ∀ i, h (i + 2 * d) = h i := fun i => by
      rw [show i + 2 * d = (i + d) + d by ring, ← hd, ← hcs, hd,
        show -(i + d) + d = -i by ring, hh, latticeCoefficient_neg hl hp hm]
    set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
    have hsum0 := sum_range_add_zpow (p := p) (f := fun i => (h i : ℂ))
      (fun i => by simp [h, periodic_latticeCoefficient hp i]) hζ.pow_eq_one (2 * d)
    simp only [hper] at hsum0
    have hne : (∑ i ∈ range p, (h i : ℂ) * ζ ^ (i : ℤ)) ≠ 0 := fun h0 => by
      have := he ζ hζ.pow_eq_one hζ1
      rw [hh] at h0
      rw [h0, zero_mul, zero_mul] at this
      exact mul_ne_zero (neg_ne_zero.2 (zpow_ne_zero _ (hζ.ne_zero (NeZero.ne p))))
        (pow_ne_zero _ (sub_ne_zero.2 hζ1)) this.symm
    exact dvd_neg.1 <| (hζ.zpow_eq_one_iff_dvd _).1
      (mul_right_cancel₀ hne (hsum0.symm.trans (one_mul _).symm))
  -- the translation is a period
  have hd0 : (p : ℤ) ∣ d := by
    by_contra hnd
    set u : ℤ → ℚ := fun i => T i - g (i + d)
    have hsymm : ∀ i, u (-i) = u i := fun i => by
      obtain ⟨k, hk⟩ := h2d
      simp only [u, hTs]
      rw [show -i + d = -(i + d) + k * p by linear_combination hk,
        show g (-(i + d) + k * p) = g (-(i + d)) by simpa using hgp.int_mul k (-(i + d)), hgs]
    have h0 : u (-1) - 2 * u 0 + u 1 = -1 := by
      have h := hd 0
      rw [hTc] at h
      simp only [u, hh, latticeCoefficient, dvd_zero, if_true, zero_add, if_neg hnd] at h ⊢
      push_cast at h
      rw [hg, show (-1 : ℤ) + d = d - 1 by ring, show (1 : ℤ) + d = d + 1 by ring]
      linarith
    rw [hsymm] at h0
    obtain ⟨z, hz⟩ := exists_int_latticeTorsion_sub hl hp hp2 hm (1 + d) (0 + d)
    simp only [u, ← hg] at h0 hz
    have : (2 * (T 1 - T 0 - z) : ℚ) = -1 := by linarith
    have h3 : (2 * (T 1 - T 0 - z) : ℤ) = -1 := by exact_mod_cast this
    omega
  set u : ℤ → ℚ := fun i => T i - g i with hu
  have hup : Function.Periodic u (p : ℤ) := fun i => by simp [u, hTp i, hgp i]
  have hstep : ∀ i, u (i + 1) - u i = u i - u (i - 1) := fun i => by
    obtain ⟨k, hk⟩ := hd0
    have h' := hd i
    rw [hTc, hk, hh, show latticeCoefficient l p m t (i + p * k) = latticeCoefficient l p m t i by
        simpa [mul_comm] using
          (periodic_latticeCoefficient (l := l) (m := m) (t := t) hp).int_mul k i,
      latticeCoefficient, ← hg] at h'
    simp only [u]
    split_ifs at h' <;> push_cast at h' <;> linarith
  have hlin : ∀ n : ℕ, u n = u 0 + n * (u 1 - u 0) ∧ u (n + 1) = u 0 + (n + 1) * (u 1 - u 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := hstep ((n : ℤ) + 1)
      rw [add_sub_cancel_right] at this
      push_cast
      linarith [ih.1, ih.2]
  have hconst : ∀ i, u i = u 0 := fun i => by
    have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have h0 := (hlin p).1
    rw [show ((p : ℕ) : ℤ) = 0 + (p : ℤ) by ring, hup 0] at h0
    have hz : u 1 - u 0 = 0 :=
      (mul_eq_zero.1 (by linarith : (p : ℚ) * (u 1 - u 0) = 0)).resolve_left hp'
    rw [apply_eq_of_periodic hup i, (hlin _).1, hz, mul_zero, add_zero]
  have hsum' : ∑ i ∈ range p, u i = 0 := by
    simp only [u, sum_sub_distrib]
    rw [hsum, hg, sum_latticeTorsion hl hp hp2 hm, sub_self]
  rw [sum_congr rfl fun (i : ℕ) _ => hconst i, sum_const, card_range, nsmul_eq_mul,
    mul_eq_zero] at hsum'
  have := hconst i
  rw [hsum'.resolve_left (Nat.cast_ne_zero.2 (NeZero.ne p))] at this
  simp only [u] at this
  linarith

end Data

end FloerLinks.Greene
