import Canon.Lemmas.JonesRep.Cable.TubaWenzl
import Canon.Lemmas.JonesRep.Cable.TubaWenzlFour

/-!
# Traces that are not sums of roots of unity

A complex matrix of finite order has a trace that is a sum of as many roots of unity as it has
rows (`exists_multiset_of_pow_eq_one`). If a number of a cyclotomic field is such a sum, then
so are its conjugates, which are therefore bounded by the number of summands
(`norm_aeval_le_card_of_aeval_eq_sum`). So a matrix whose trace has a conjugate larger than its
size has infinite order (`pow_ne_one_of_card_lt_norm_aeval`).

This is applied to the products `A B⁻¹` (and `A³ B⁻³`) of the two generators of an irreducible
unitary representation of the braid group on three strands of dimension two, three or four, whose
traces are known in terms of the eigenvalues of `A` (`pow_ne_one_of_card_two`,
`pow_ne_one_of_card_three`, `pow_ne_one_of_card_three_of_cube`, `pow_ne_one_of_card_four`), and
then to the eigenvalues that occur for the cabled generators of the path model at `r = 7` and
`r = 9`: `pow_ne_one_of_card_three_of_seven`, `pow_ne_one_of_card_two_of_seven`,
`pow_ne_one_of_card_three_of_nine`, `pow_ne_one_of_card_three_of_nine_of_cube`,
`pow_ne_one_of_card_two_of_nine` and `pow_ne_one_of_card_four_of_nine`.
-/

namespace JonesRep

open Polynomial

section Trace

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The trace of a complex matrix of finite order is a sum of as many roots of unity as the
matrix has rows: the roots of its characteristic polynomial. -/
theorem exists_multiset_of_pow_eq_one {g : Matrix N N ℂ} {k : ℕ} (hg : g ^ k = 1) :
    ∃ s : Multiset ℂ, s.card = Fintype.card N ∧ (∀ z ∈ s, z ^ k = 1) ∧ g.trace = s.sum := by
  refine ⟨g.charpoly.roots, ?_, fun z hz => ?_, g.trace_eq_sum_roots_charpoly⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  · have h1 : z ∈ spectrum ℂ g :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz)
    have h2 := spectrum.pow_mem_pow g k h1
    rw [hg, spectrum.mem_iff, ← map_one (algebraMap ℂ (Matrix N N ℂ)), ← map_sub] at h2
    by_contra hne
    exact h2 ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map _)

end Trace

section Conjugate

/-- Let `ζ = exp (2πi / M)` and let `P` be a rational polynomial. If `P (ζ)` is a sum of roots of
unity, then `P (ζ ^ j)` is at most their number in absolute value for every `j` prime to `M`:
inside a cyclotomic field that contains all these roots of unity, a conjugation that carries
`ζ` to `ζ ^ j` carries each of them to a root of unity. -/
theorem norm_aeval_le_card_of_aeval_eq_sum {M : ℕ} (hM : 0 < M) {P : ℚ[X]} {s : Multiset ℂ}
    {k : ℕ} (hk : 0 < k) (hs : ∀ z ∈ s, z ^ k = 1)
    (hP : aeval (Complex.exp (2 * Real.pi * Complex.I / M)) P = s.sum) {j : ℕ}
    (hj : j.Coprime M) :
    ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) P‖ ≤ s.card := by
  have hK0 : M * k ≠ 0 := Nat.mul_ne_zero hM.ne' hk.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M * k : ℕ)) with hω
  have hωp : IsPrimitiveRoot ω (M * k) := Complex.isPrimitiveRoot_exp (M * k) hK0
  have hζ : Complex.exp (2 * Real.pi * Complex.I / M) = ω ^ k := by
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hζM : (ω ^ k) ^ M = 1 := by rw [← pow_mul, mul_comm, hωp.pow_eq_one]
  have hωk : IsPrimitiveRoot (ω ^ M) k := hωp.pow (Nat.pos_of_ne_zero hK0) rfl
  -- every element of `s` is a power of `ω ^ M`
  have hz : ∀ z ∈ s, ∃ e : ℕ, z = ω ^ (M * e) := by
    intro z hz
    have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨e, -, he⟩ := hωk.eq_pow_of_pow_eq_one (hs z hz)
    exact ⟨e, by rw [← he, pow_mul]⟩
  choose! e he using hz
  -- the rational polynomial `P (X ^ k) - ∑ X ^ (M e)` vanishes at `ω`
  set Q : ℚ[X] := P.comp (X ^ k) - (s.map fun z => (X : ℚ[X]) ^ (M * e z)).sum with hQ
  have hQx : ∀ x : ℂ, aeval x Q = aeval (x ^ k) P - (s.map fun z => x ^ (M * e z)).sum := by
    intro x
    rw [hQ, map_sub, aeval_comp, map_pow, aeval_X, map_multiset_sum, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp
  have hQ0 : aeval ω Q = 0 := by
    rw [hQx, ← hζ, hP, sub_eq_zero]
    congr 1
    conv_lhs => rw [← Multiset.map_id' s]
    exact Multiset.map_congr rfl fun z hz => he z hz
  -- an exponent prime to `M k` that is congruent to `j` modulo `M`
  obtain ⟨j', hj', hmod⟩ : ∃ j' : ℕ, j'.Coprime (M * k) ∧ j' % M = j % M := by
    have : NeZero (M * k) := ⟨hK0⟩
    have : NeZero M := ⟨hM.ne'⟩
    obtain ⟨x, hx⟩ := ZMod.unitsMap_surjective (Dvd.intro k rfl : M ∣ M * k)
      (ZMod.unitOfCoprime j hj)
    refine ⟨(x : ZMod (M * k)).val, ZMod.val_coe_unit_coprime x, ?_⟩
    have h1 := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hx
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at h1
    rw [← ZMod.natCast_val] at h1
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  have hconj : aeval (ω ^ j') Q = 0 := by
    have hd := minpoly.dvd ℚ ω hQ0
    rw [← cyclotomic_eq_minpoly_rat hωp (Nat.pos_of_ne_zero hK0),
      cyclotomic_eq_minpoly_rat (hωp.pow_of_coprime j' hj') (Nat.pos_of_ne_zero hK0)] at hd
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ _)
  rw [hQx, sub_eq_zero] at hconj
  have hpow : (ω ^ j') ^ k = Complex.exp (2 * Real.pi * Complex.I / M) ^ j := by
    rw [hζ, ← pow_mul, mul_comm j' k, pow_mul, pow_eq_pow_mod j' hζM, hmod,
      ← pow_eq_pow_mod j hζM]
  have hnorm : ‖ω‖ = 1 := hωp.norm'_eq_one hK0
  rw [← hpow, hconj]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have h1 : (Multiset.map (norm ∘ fun z => (ω ^ j') ^ (M * e z)) s) =
      Multiset.map (fun _ => (1 : ℝ)) s :=
    Multiset.map_congr rfl fun z _ => by simp [hnorm]
  rw [h1, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]

/-- Let `ζ = exp (2πi / M)`. A rational polynomial that vanishes at `ζ` vanishes at `ζ ^ j` for
every `j` prime to `M`. -/
theorem aeval_pow_eq_zero_of_aeval_eq_zero {M : ℕ} (hM : 0 < M) {P : ℚ[X]}
    (hP : aeval (Complex.exp (2 * Real.pi * Complex.I / M)) P = 0) {j : ℕ} (hj : j.Coprime M) :
    aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) P = 0 := by
  have h := norm_aeval_le_card_of_aeval_eq_sum hM (s := 0) one_pos (by simp)
    (by rw [hP, Multiset.sum_zero]) hj
  simpa using h

end Conjugate

section Order

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A criterion for infinite order. Let `ζ = exp (2πi / M)` and let the trace of the matrix `g` be
the value at `ζ` of a rational polynomial `P`. If `P (ζ ^ j)` is larger in absolute value than
the size of `g` for some `j` prime to `M`, then no positive power of `g` is the identity. -/
theorem pow_ne_one_of_card_lt_norm_aeval {g : Matrix N N ℂ} {M : ℕ} (hM : 0 < M) {P : ℚ[X]}
    (hP : g.trace = aeval (Complex.exp (2 * Real.pi * Complex.I / M)) P) {j : ℕ}
    (hj : j.Coprime M)
    (hlt : (Fintype.card N : ℝ) < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) P‖) :
    ∀ k : ℕ, 0 < k → g ^ k ≠ 1 := by
  intro k hk hg
  obtain ⟨s, hcard, hs, htr⟩ := exists_multiset_of_pow_eq_one hg
  have h := norm_aeval_le_card_of_aeval_eq_sum hM hk hs (hP ▸ htr) hj
  rw [hcard] at h
  exact absurd h (not_le.2 hlt)

open Matrix TubaWenzl

variable {a : N → ℂ} {B : Matrix N N ℂ}

/-- Infinite order of `A B⁻¹` in dimension three. Let `A` be diagonal with entries `a i` of
absolute value one and `B` unitary with `A B A = B A B`, only the scalar matrices commuting with
both. Let `∑ a i = c S (ζ)` and `∑ conj (a i) = conj c · S' (ζ)` for rational polynomials `S`, `S'`,
`ζ = exp (2πi / M)` and a phase `c`. If `S S' - 1` is larger than `3` in absolute value at `ζ ^ j`
for some `j` prime to `M`, then no positive power of `A B⁻¹` is the identity. -/
theorem pow_ne_one_of_card_three (hn : Fintype.card N = 3) (ha : ∀ i, a i * star (a i) = 1)
    (hB : B * star B = 1) (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    {M : ℕ} (hM : 0 < M) {S S' : ℚ[X]} {c : ℂ} (hc : c * star c = 1)
    (hS : ∑ i, a i = c * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S)
    (hS' : ∑ i, star (a i) = star c * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S')
    {j : ℕ} (hj : j.Coprime M)
    (hlt : 3 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) (S * S' - 1)‖) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  have hsum : ∑ i, a i ≠ 0 := by
    intro h0
    rw [hS] at h0
    have h1 := aeval_pow_eq_zero_of_aeval_eq_zero hM
      ((mul_eq_zero.1 h0).resolve_left (left_ne_zero_of_mul_eq_one hc)) hj
    rw [map_sub, map_mul, h1, zero_mul, map_one, zero_sub, norm_neg, norm_one] at hlt
    norm_num at hlt
  refine pow_ne_one_of_card_lt_norm_aeval hM (P := S * S' - 1) ?_ hj
    (by rw [hn]; exact_mod_cast hlt)
  rw [trace_diagonal_mul_star hn ha hB hbraid hirr hsum, hS, hS', map_sub, map_mul, map_one]
  linear_combination (aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S *
    aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S') * hc

/-- Infinite order of `A³ B⁻³` in dimension three. In the situation of `pow_ne_one_of_card_three`
let moreover `∏ a i = c³ T (ζ)` and `∏ conj (a i) = conj c³ · T' (ζ)`. If
`(S S' - 1) ((S S')² + 5 S S' - 3 - 2 (S³ T' + S'³ T))` is larger than `3` in absolute value at
`ζ ^ j` for some `j` prime to `M`, then no positive power of `A³ B⁻³` is the identity. -/
theorem pow_ne_one_of_card_three_of_cube (hn : Fintype.card N = 3)
    (ha : ∀ i, a i * star (a i) = 1) (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    {M : ℕ} (hM : 0 < M) {S S' T T' : ℚ[X]} {c : ℂ} (hc : c * star c = 1)
    (hS : ∑ i, a i = c * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S)
    (hS' : ∑ i, star (a i) = star c * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S')
    (hT : ∏ i, a i = c ^ 3 * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) T)
    (hT' : ∏ i, star (a i) = star c ^ 3 * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) T')
    {j : ℕ} (hj : j.Coprime M)
    (hlt : 3 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j)
      ((S * S' - 1) * ((S * S') ^ 2 + 5 * (S * S') - 3 - 2 * (S ^ 3 * T' + S' ^ 3 * T)))‖) :
    ∀ k : ℕ, 0 < k → (diagonal a ^ 3 * star B ^ 3) ^ k ≠ 1 := by
  have hsum : ∑ i, a i ≠ 0 := by
    intro h0
    have h0' : ∑ i, star (a i) = 0 := by rw [← star_sum, h0, star_zero]
    rw [hS] at h0
    rw [hS'] at h0'
    have h1 := aeval_pow_eq_zero_of_aeval_eq_zero hM
      ((mul_eq_zero.1 h0).resolve_left (left_ne_zero_of_mul_eq_one hc)) hj
    have h1' := aeval_pow_eq_zero_of_aeval_eq_zero hM
      ((mul_eq_zero.1 h0').resolve_left (star_ne_zero.2 (left_ne_zero_of_mul_eq_one hc))) hj
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, h1, h1'] at hlt
    norm_num at hlt
  refine pow_ne_one_of_card_lt_norm_aeval hM
    (P := (S * S' - 1) * ((S * S') ^ 2 + 5 * (S * S') - 3 - 2 * (S ^ 3 * T' + S' ^ 3 * T)))
    ?_ hj (by rw [hn]; exact_mod_cast hlt)
  rw [trace_diagonal_pow_three_mul_star_pow_three hn ha hB hbraid hirr hsum, hS, hS', hT, hT']
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
  have hc3 : c ^ 3 * star c ^ 3 = 1 := by rw [← mul_pow, hc, one_pow]
  generalize aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S = s
  generalize aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S' = s'
  generalize aeval (Complex.exp (2 * Real.pi * Complex.I / M)) T = t
  generalize aeval (Complex.exp (2 * Real.pi * Complex.I / M)) T' = t'
  have e1 : c * s * (star c * s') = s * s' := by linear_combination (s * s') * hc
  have e2 : (c * s) ^ 3 * (star c ^ 3 * t') = s ^ 3 * t' := by
    linear_combination (s ^ 3 * t') * hc3
  have e3 : (star c * s') ^ 3 * (c ^ 3 * t) = s' ^ 3 * t := by
    linear_combination (s' ^ 3 * t) * hc3
  rw [e1, e2, e3]

/-- Infinite order of `A B⁻¹` in dimension two. Let `A` be diagonal with entries `a i`, `a j` of
absolute value one and `B` unitary with `A B A = B A B`, only the scalar matrices commuting with
both. Let `a i / a j = R (ζ)` and `a j / a i = R' (ζ)` for rational polynomials `R`, `R'` and
`ζ = exp (2πi / M)`. If `1 + R + R'` is larger than `2` in absolute value at `ζ ^ t` for some `t`
prime to `M`, then no positive power of `A B⁻¹` is the identity. -/
theorem pow_ne_one_of_card_two (hn : Fintype.card N = 2) (ha : ∀ i, a i * star (a i) = 1)
    (hB : B * star B = 1) (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    {M : ℕ} (hM : 0 < M) {R R' : ℚ[X]} {i j : N} (hij : i ≠ j)
    (hR : a i / a j = aeval (Complex.exp (2 * Real.pi * Complex.I / M)) R)
    (hR' : a j / a i = aeval (Complex.exp (2 * Real.pi * Complex.I / M)) R')
    {t : ℕ} (ht : t.Coprime M)
    (hlt : 2 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ t) (1 + R + R')‖) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  refine pow_ne_one_of_card_lt_norm_aeval hM (P := 1 + R + R') ?_ ht
    (by rw [hn]; exact_mod_cast hlt)
  rw [trace_diagonal_mul_star_of_card_two hn ha hB hbraid hirr hij, hR, hR', map_add, map_add,
    map_one]

/-- Infinite order of `A B⁻¹` in dimension four. Let `A` be diagonal with distinct entries `a i`
of absolute value one and `B` unitary with `A B A = B A B`, only the scalar matrices commuting
with both. With `ζ = exp (2πi / M)` and a phase `c`, let `∑ a i = c S (ζ)`,
`∑ conj (a i) = conj c · S' (ζ)`, let the second elementary symmetric function of the `a i` be
`c² E (ζ)` and their product `(c² U (ζ))²`, where `U (ζ) U' (ζ) = 1`. If `S S' - 1 - E U'` and
`S S' - 1 + E U'`, the two possible values of the trace of `A B⁻¹`, are larger than `4` in absolute
value at `ζ ^ j₁` and at `ζ ^ j₂`, for some `j₁` and `j₂` prime to `M`, then no positive power of
`A B⁻¹` is the identity. -/
theorem pow_ne_one_of_card_four (hn : Fintype.card N = 4) (ha : ∀ i, a i * star (a i) = 1)
    (hinj : Function.Injective a) (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    {M : ℕ} (hM : 0 < M) {S S' E U U' : ℚ[X]} {c : ℂ} (hc : c * star c = 1)
    (hS : ∑ i, a i = c * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S)
    (hS' : ∑ i, star (a i) = star c * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S')
    (hE : ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 2 =
      c ^ 2 * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) E)
    (hU : ∏ i, a i = (c ^ 2 * aeval (Complex.exp (2 * Real.pi * Complex.I / M)) U) ^ 2)
    (hUU' : aeval (Complex.exp (2 * Real.pi * Complex.I / M)) U *
      aeval (Complex.exp (2 * Real.pi * Complex.I / M)) U' = 1)
    {j₁ j₂ : ℕ} (hj₁ : j₁.Coprime M) (hj₂ : j₂.Coprime M)
    (hlt₁ : 4 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j₁)
      (S * S' - 1 - E * U')‖)
    (hlt₂ : 4 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / M) ^ j₂)
      (S * S' - 1 + E * U')‖) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  obtain ⟨μ, hμ, -, htr⟩ :=
    exists_trace_mul_star_of_braid_of_card_eq_four hn ha hinj hB hbraid hirr
  rw [hU, sq_eq_sq_iff_eq_or_eq_neg] at hμ
  rw [hE, hS, hS'] at htr
  have hc0 : c ^ 2 ≠ 0 := pow_ne_zero 2 (left_ne_zero_of_mul_eq_one hc)
  have key : ∀ s s' x u u' : ℂ, u * u' = 1 →
      c * s * (star c * s') - 1 - c ^ 2 * x / (c ^ 2 * u) = s * s' - 1 - x * u' := by
    intro s s' x u u' huu'
    have h1 : c ^ 2 * x / (c ^ 2 * u) = x * u' := by
      rw [div_eq_iff (mul_ne_zero hc0 (left_ne_zero_of_mul_eq_one huu'))]
      linear_combination (-(c ^ 2 * x)) * huu'
    rw [h1]
    linear_combination (s * s') * hc
  rcases hμ with h | h
  · refine pow_ne_one_of_card_lt_norm_aeval hM (P := S * S' - 1 - E * U') ?_ hj₁
      (by rw [hn]; exact_mod_cast hlt₁)
    rw [htr, h]
    simp only [map_sub, map_mul, map_one]
    exact key _ _ _ _ _ hUU'
  · refine pow_ne_one_of_card_lt_norm_aeval hM (P := S * S' - 1 + E * U') ?_ hj₂
      (by rw [hn]; exact_mod_cast hlt₂)
    rw [htr, h, div_neg, sub_neg_eq_add]
    simp only [map_sub, map_add, map_mul, map_one]
    have h2 := key (aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S)
      (aeval (Complex.exp (2 * Real.pi * Complex.I / M)) S')
      (-aeval (Complex.exp (2 * Real.pi * Complex.I / M)) E) _ _ hUU'
    linear_combination h2

end Order

section Cosine

/-- `u ^ d + u ^ (M - d) = 2 cos (2π j d / M)` for `u = exp (2πi / M) ^ j`. -/
theorem exp_pow_pow_add_exp_pow_pow {M : ℕ} (hM : 0 < M) (j : ℕ) {d : ℕ} (hd : d ≤ M) :
    (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) ^ d +
        (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) ^ (M - d) =
      ((2 * Real.cos (2 * Real.pi * (j * d : ℕ) / M) : ℝ) : ℂ) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / M) with hζ
  have h1 : ζ ^ M = 1 := (Complex.isPrimitiveRoot_exp M hM.ne').pow_eq_one
  have h2 : (ζ ^ j) ^ (M - d) * (ζ ^ j) ^ d = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hd, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
  have h3 : (ζ ^ j) ^ d =
      Complex.exp (((2 * Real.pi * (j * d : ℕ) / M : ℝ) : ℂ) * Complex.I) := by
    rw [← pow_mul, hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : (ζ ^ j) ^ (M - d) =
      Complex.exp (-((2 * Real.pi * (j * d : ℕ) / M : ℝ) : ℂ) * Complex.I) := by
    rw [neg_mul, Complex.exp_neg, ← h3]
    exact eq_inv_of_mul_eq_one_left h2
  rw [h4, h3, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

/-- The cosine of `2π e / M` depends only on the residue of `e` modulo `M`. -/
theorem cos_two_pi_mul_div {M : ℕ} (hM : 0 < M) (e : ℕ) :
    Real.cos (2 * Real.pi * e / M) = Real.cos (2 * Real.pi * (e % M : ℕ) / M) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h : 2 * Real.pi * e / M =
      2 * Real.pi * (e % M : ℕ) / M + (e / M : ℕ) * (2 * Real.pi) := by
    have h1 : (e : ℝ) = (M : ℝ) * (e / M : ℕ) + (e % M : ℕ) := by
      exact_mod_cast (Nat.div_add_mod e M).symm
    field_simp
    rw [h1]
    ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- `cos (2π e / M) > 0` when the residue of `e` modulo `M` is smaller than `M / 4`. -/
theorem cos_two_pi_mul_div_pos {M e : ℕ} (h : 4 * (e % M) < M) :
    0 < Real.cos (2 * Real.pi * e / M) := by
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [cos_two_pi_mul_div hM]
  have h1 : (4 : ℝ) * (e % M : ℕ) < M := by exact_mod_cast h
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 * Real.pi * (e % M : ℕ) / M := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ hM']
    nlinarith [Real.pi_pos]

/-- `cos (2π e / M) > 1 / 2` when the residue of `e` modulo `M` is smaller than `M / 6`. -/
theorem half_lt_cos_two_pi_mul_div {M e : ℕ} (h : 6 * (e % M) < M) :
    1 / 2 < Real.cos (2 * Real.pi * e / M) := by
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [cos_two_pi_mul_div hM, ← Real.cos_pi_div_three]
  have h1 : (6 : ℝ) * (e % M : ℕ) < M := by exact_mod_cast h
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [div_lt_iff₀ hM']
  nlinarith [Real.pi_pos]

/-- `cos (2π e / M) < 0` when the residue of `e` modulo `M` lies strictly between `M / 4` and
`3 M / 4`. -/
theorem cos_two_pi_mul_div_neg {M e : ℕ} (h1 : M < 4 * (e % M)) (h2 : 4 * (e % M) < 3 * M) :
    Real.cos (2 * Real.pi * e / M) < 0 := by
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [cos_two_pi_mul_div hM]
  have h3 : (M : ℝ) < 4 * (e % M : ℕ) := by exact_mod_cast h1
  have h4 : (4 : ℝ) * (e % M : ℕ) < 3 * M := by exact_mod_cast h2
  refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
  · rw [lt_div_iff₀ hM']
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ hM']
    nlinarith [Real.pi_pos]

/-- `cos (2π e / M) ≥ 1 / 2` when the residue of `e` modulo `M` is at most `M / 6`. -/
theorem half_le_cos_two_pi_mul_div {M e : ℕ} (hM : 0 < M) (h : 6 * (e % M) ≤ M) :
    1 / 2 ≤ Real.cos (2 * Real.pi * e / M) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [cos_two_pi_mul_div hM, ← Real.cos_pi_div_three]
  have h1 : (6 : ℝ) * (e % M : ℕ) ≤ M := by exact_mod_cast h
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [div_le_iff₀ hM']
  nlinarith [Real.pi_pos]

/-- `cos (2π e / M) ≥ -1 / 2` when the residue of `e` modulo `M` is at most `M / 3`. -/
theorem neg_half_le_cos_two_pi_mul_div {M e : ℕ} (hM : 0 < M) (h : 3 * (e % M) ≤ M) :
    -(1 / 2) ≤ Real.cos (2 * Real.pi * e / M) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h0 : Real.cos (Real.pi - Real.pi / 3) = -(1 / 2) := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [cos_two_pi_mul_div hM, ← h0]
  have h1 : (3 : ℝ) * (e % M : ℕ) ≤ M := by exact_mod_cast h
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [div_le_iff₀ hM']
  nlinarith [Real.pi_pos]

end Cosine

section Phases

variable {N : Type*} [Fintype N] {d M : ℕ} {a : N → ℂ} {c : ℂ} {p : Fin d → ℕ}

/-- The complex conjugate of a power of `exp (2πi / M)`. -/
theorem star_exp_pow (hM : 0 < M) {k : ℕ} (hk : k ≤ M) :
    star (Complex.exp (2 * Real.pi * Complex.I / M) ^ k) =
      Complex.exp (2 * Real.pi * Complex.I / M) ^ (M - k) := by
  have hp := Complex.isPrimitiveRoot_exp M hM.ne'
  have h1 : Complex.exp (2 * Real.pi * Complex.I / M) ^ k *
      Complex.exp (2 * Real.pi * Complex.I / M) ^ (M - k) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk, hp.pow_eq_one]
  have h2 : Complex.exp (2 * Real.pi * Complex.I / M) ^ k *
      star (Complex.exp (2 * Real.pi * Complex.I / M) ^ k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hp.norm'_eq_one hM.ne', one_pow]
    simp
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)

variable (e : Fin d ≃ N)
  (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / M) ^ p i)
include hval

/-- If the numbers `a i` are `c ζ ^ p i`, `ζ = exp (2πi / M)`, their sum is `c` times the value
at `ζ` of the polynomial `∑ X ^ p i`. -/
theorem sum_eq_mul_aeval_of_forall :
    ∑ i, a i = c * aeval (Complex.exp (2 * Real.pi * Complex.I / M))
      (∑ i, (X : ℚ[X]) ^ p i) := by
  rw [← Equiv.sum_comp e, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hval, map_pow, aeval_X]

/-- If the numbers `a i` are `c ζ ^ p i`, `ζ = exp (2πi / M)`, the sum of their squares is `c²`
times the value at `ζ` of the polynomial `∑ X ^ (2 p i)`. -/
theorem sum_sq_eq_mul_aeval_of_forall :
    ∑ i, a i ^ 2 = c ^ 2 * aeval (Complex.exp (2 * Real.pi * Complex.I / M))
      (∑ i, (X : ℚ[X]) ^ (2 * p i)) := by
  rw [← Equiv.sum_comp e, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hval, map_pow, aeval_X, mul_pow, ← pow_mul']

/-- If the numbers `a i` are `c ζ ^ p i`, `ζ = exp (2πi / M)`, their product is `c ^ d` times
the value at `ζ` of the monomial `X ^ ∑ p i`. -/
theorem prod_eq_mul_aeval_of_forall :
    ∏ i, a i = c ^ d * aeval (Complex.exp (2 * Real.pi * Complex.I / M))
      ((X : ℚ[X]) ^ ∑ i, p i) := by
  rw [← Equiv.prod_comp e, map_pow, aeval_X, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hval]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If the numbers `a i` are `c ζ ^ p i`, `ζ = exp (2πi / M)`, the sum of their conjugates is
`conj c` times the value at `ζ` of the polynomial `∑ X ^ (M - p i)`. -/
theorem sum_star_eq_mul_aeval_of_forall (hM : 0 < M) (hp : ∀ i, p i ≤ M) :
    ∑ i, star (a i) = star c * aeval (Complex.exp (2 * Real.pi * Complex.I / M))
      (∑ i, (X : ℚ[X]) ^ (M - p i)) := by
  rw [← Equiv.sum_comp e, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hval, star_mul', star_exp_pow hM (hp i), map_pow, aeval_X]

/-- If the numbers `a i` are `c ζ ^ p i`, `ζ = exp (2πi / M)`, the product of their conjugates is
`conj c ^ d` times the value at `ζ` of the monomial `X ^ ∑ (M - p i)`. -/
theorem prod_star_eq_mul_aeval_of_forall (hM : 0 < M) (hp : ∀ i, p i ≤ M) :
    ∏ i, star (a i) = star c ^ d * aeval (Complex.exp (2 * Real.pi * Complex.I / M))
      ((X : ℚ[X]) ^ ∑ i, (M - p i)) := by
  rw [← Equiv.prod_comp e, map_pow, aeval_X, ← Finset.prod_pow_eq_pow_sum]
  have h : ∀ i, star (a (e i)) =
      star c * Complex.exp (2 * Real.pi * Complex.I / M) ^ (M - p i) := fun i => by
    rw [hval, star_mul', star_exp_pow hM (hp i)]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype N] in
/-- The numbers `c ζ ^ p i`, `ζ = exp (2πi / M)`, have absolute value one when `c` has. -/
theorem mul_star_eq_one_of_forall (hM : 0 < M) (hc : c * star c = 1) (i : N) :
    a i * star (a i) = 1 := by
  obtain ⟨k, rfl⟩ := e.surjective i
  have hp := Complex.isPrimitiveRoot_exp M hM.ne'
  have h1 : Complex.exp (2 * Real.pi * Complex.I / M) ^ p k *
      star (Complex.exp (2 * Real.pi * Complex.I / M) ^ p k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hp.norm'_eq_one hM.ne', one_pow]
    simp
  rw [hval, star_mul']
  linear_combination (Complex.exp (2 * Real.pi * Complex.I / M) ^ p k *
    star (Complex.exp (2 * Real.pi * Complex.I / M) ^ p k)) * hc + h1

omit [Fintype N] in
/-- The numbers `c ζ ^ p i`, `ζ = exp (2πi / M)`, are distinct when `c ≠ 0` and the exponents
`p i < M` are distinct. -/
theorem injective_of_forall (hM : 0 < M) (hc : c ≠ 0) (hp : ∀ i, p i < M)
    (hinj : Function.Injective p) : Function.Injective a := by
  intro x y hxy
  obtain ⟨k, rfl⟩ := e.surjective x
  obtain ⟨l, rfl⟩ := e.surjective y
  rw [hval, hval] at hxy
  exact congrArg e (hinj ((Complex.isPrimitiveRoot_exp M hM.ne').pow_inj (hp k) (hp l)
    (mul_left_cancel₀ hc hxy)))

end Phases

section Numbers

/-- `exp (2πi / M) ^ j` is an `M`-th root of unity. -/
theorem exp_pow_pow_self {M : ℕ} (hM : 0 < M) (j : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) ^ M = 1 := by
  rw [pow_right_comm, (Complex.isPrimitiveRoot_exp M hM.ne').pow_eq_one, one_pow]

/-- A primitive `36`-th root of unity is a root of `X ^ 12 - X ^ 6 + 1`. -/
theorem pow_twelve_sub_pow_six_add_one {v : ℂ} (h : IsPrimitiveRoot v 36) :
    v ^ 12 - v ^ 6 + 1 = 0 := by
  have h18 : v ^ 18 = -1 := by
    have h1 : v ^ 18 * v ^ 18 = 1 := by rw [← pow_add]; exact h.pow_eq_one
    exact (mul_self_eq_one_iff.1 h1).resolve_left
      (h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have h6 : v ^ 6 + 1 ≠ 0 := by
    intro h0
    refine h.pow_ne_one_of_pos_of_lt (l := 12) (by norm_num) (by norm_num) ?_
    linear_combination (v ^ 6 - 1) * h0
  refine (mul_eq_zero.1 ?_).resolve_left h6
  linear_combination h18

/-- The number `|ζ²⁰ + ζ¹⁰ + ζ⁴|² - 1`, `ζ = exp (2πi / 28)`, has a conjugate larger than `3`. -/
theorem three_lt_norm_aeval_seven :
    3 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^ 5)
      ((X ^ 20 + X ^ 10 + X ^ 4) * (X ^ 8 + X ^ 18 + X ^ 24) - 1 : ℚ[X])‖ := by
  have h28 := exp_pow_pow_self (M := 28) (by norm_num) 5
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 28) (by norm_num) 5 (d := 18) (by norm_num)
  have h2 := exp_pow_pow_add_exp_pow_pow (M := 28) (by norm_num) 5 (d := 12) (by norm_num)
  have h3 := exp_pow_pow_add_exp_pow_pow (M := 28) (by norm_num) 5 (d := 6) (by norm_num)
  have c1 := cos_two_pi_mul_div_pos (M := 28) (e := 5 * 18) (by norm_num)
  have c2 := cos_two_pi_mul_div_pos (M := 28) (e := 5 * 12) (by norm_num)
  have c3 := half_lt_cos_two_pi_mul_div (M := 28) (e := 5 * 6) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^ 5 = u at h28 h1 h2 h3 ⊢
  have halg : aeval u ((X ^ 20 + X ^ 10 + X ^ 4) * (X ^ 8 + X ^ 18 + X ^ 24) - 1 : ℚ[X]) =
      2 + (u ^ 18 + u ^ (28 - 18)) + (u ^ 12 + u ^ (28 - 12)) + (u ^ 6 + u ^ (28 - 6)) := by
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one]
    linear_combination (3 + u ^ 10 + u ^ 16 + u ^ 6) * h28
  rw [halg, h1, h2, h3, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- The number `1 + ζ⁶ + ζ⁻⁶`, `ζ = exp (2πi / 28)`, has a conjugate larger than `2`. -/
theorem two_lt_norm_aeval_seven :
    2 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^ 5)
      (1 + X ^ 6 + X ^ 22 : ℚ[X])‖ := by
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 28) (by norm_num) 5 (d := 6) (by norm_num)
  have c1 := half_lt_cos_two_pi_mul_div (M := 28) (e := 5 * 6) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^ 5 = u at h1 ⊢
  have halg : aeval u (1 + X ^ 6 + X ^ 22 : ℚ[X]) = 1 + (u ^ 6 + u ^ (28 - 6)) := by
    simp only [map_add, map_pow, aeval_X, map_one]
    ring
  rw [halg, h1, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- The number `|ζ¹⁶ + ζ⁶ + 1|² - 1`, `ζ = exp (2πi / 36)`, has a conjugate larger than `3`. -/
theorem three_lt_norm_aeval_nine :
    3 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 7)
      ((X ^ 16 + X ^ 6 + 1) * (X ^ 20 + X ^ 30 + X ^ 36) - 1 : ℚ[X])‖ := by
  have h36 := exp_pow_pow_self (M := 36) (by norm_num) 7
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 16) (by norm_num)
  have h2 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 6) (by norm_num)
  have h3 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 26) (by norm_num)
  have c1 := cos_two_pi_mul_div_pos (M := 36) (e := 7 * 16) (by norm_num)
  have c2 := cos_two_pi_mul_div_pos (M := 36) (e := 7 * 6) (by norm_num)
  have c3 := half_lt_cos_two_pi_mul_div (M := 36) (e := 7 * 26) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 7 = u at h36 h1 h2 h3 ⊢
  have halg : aeval u ((X ^ 16 + X ^ 6 + 1) * (X ^ 20 + X ^ 30 + X ^ 36) - 1 : ℚ[X]) =
      2 + (u ^ 16 + u ^ (36 - 16)) + (u ^ 6 + u ^ (36 - 6)) + (u ^ 26 + u ^ (36 - 26)) := by
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one]
    linear_combination (3 + u ^ 6 + u ^ 10 + u ^ 16) * h36
  rw [halg, h1, h2, h3, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- The number `1 + ζ¹⁰ + ζ⁻¹⁰`, `ζ = exp (2πi / 36)`, has a conjugate larger than `2`. -/
theorem two_lt_norm_aeval_nine :
    2 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 7)
      (1 + X ^ 10 + X ^ 26 : ℚ[X])‖ := by
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 26) (by norm_num)
  have c1 := half_lt_cos_two_pi_mul_div (M := 36) (e := 7 * 26) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 7 = u at h1 ⊢
  have halg : aeval u (1 + X ^ 10 + X ^ 26 : ℚ[X]) = 1 + (u ^ 26 + u ^ (36 - 26)) := by
    simp only [map_add, map_pow, aeval_X, map_one]
    ring
  rw [halg, h1, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- The value `4 - 2 cos (π / 9)` of the trace polynomial of `A³ B⁻³` at the phases
`ζ²⁸, ζ¹⁴, ζ⁴`, `ζ = exp (2πi / 36)`, has the conjugate `4 - 2 cos (5π / 9)`, larger than `3`. -/
theorem three_lt_norm_aeval_nine_cube :
    3 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 5)
      (((X ^ 28 + X ^ 14 + X ^ 4) * (X ^ 8 + X ^ 22 + X ^ 32) - 1) *
        (((X ^ 28 + X ^ 14 + X ^ 4) * (X ^ 8 + X ^ 22 + X ^ 32)) ^ 2 +
          5 * ((X ^ 28 + X ^ 14 + X ^ 4) * (X ^ 8 + X ^ 22 + X ^ 32)) - 3 -
          2 * ((X ^ 28 + X ^ 14 + X ^ 4) ^ 3 * X ^ 62 +
            (X ^ 8 + X ^ 22 + X ^ 32) ^ 3 * X ^ 46)) : ℚ[X])‖ := by
  have hΦ := pow_twelve_sub_pow_six_add_one
    ((Complex.isPrimitiveRoot_exp 36 (by norm_num)).pow_of_coprime 5 (by norm_num))
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 5 (d := 2) (by norm_num)
  have c1 := cos_two_pi_mul_div_neg (M := 36) (e := 5 * 2) (by norm_num) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 5 = u at hΦ h1 ⊢
  have hs : u ^ 28 + u ^ 14 + u ^ 4 = -u ^ 2 + u ^ 4 + u ^ 8 - u ^ 10 := by
    linear_combination (u ^ 2 + u ^ 10 + u ^ 16) * hΦ
  have hs' : u ^ 8 + u ^ 22 + u ^ 32 = u ^ 2 - u ^ 4 := by
    linear_combination (-u ^ 2 + u ^ 4 + u ^ 10 + u ^ 14 + u ^ 20) * hΦ
  have ht : u ^ 46 = u ^ 10 := by
    linear_combination (-u ^ 10 - u ^ 16 + u ^ 28 + u ^ 34) * hΦ
  have ht' : u ^ 62 = -u ^ 8 := by
    linear_combination (u ^ 8 + u ^ 14 - u ^ 26 - u ^ 32 + u ^ 44 + u ^ 50) * hΦ
  have hN : (-u ^ 2 + u ^ 4 + u ^ 8 - u ^ 10) * (u ^ 2 - u ^ 4) =
      2 - u ^ 2 - u ^ 4 + u ^ 10 := by
    linear_combination (-2 + u ^ 2) * hΦ
  have hw : (-u ^ 2 + u ^ 4 + u ^ 8 - u ^ 10) ^ 3 * -u ^ 8 =
      3 - 3 * u ^ 4 - u ^ 8 + 3 * u ^ 10 := by
    linear_combination (-3 + 3 * u ^ 4 - 3 * u ^ 6 + u ^ 8 + 2 * u ^ 14 - 6 * u ^ 16 +
      6 * u ^ 18 - 3 * u ^ 20 + 3 * u ^ 22 - 3 * u ^ 24 + u ^ 26) * hΦ
  have hw' : (u ^ 2 - u ^ 4) ^ 3 * u ^ 10 = 3 - 3 * u ^ 2 + u ^ 10 := by
    linear_combination (-3 + 3 * u ^ 2 - 3 * u ^ 6 + 3 * u ^ 8 - u ^ 10) * hΦ
  have halg : aeval u (((X ^ 28 + X ^ 14 + X ^ 4) * (X ^ 8 + X ^ 22 + X ^ 32) - 1) *
        (((X ^ 28 + X ^ 14 + X ^ 4) * (X ^ 8 + X ^ 22 + X ^ 32)) ^ 2 +
          5 * ((X ^ 28 + X ^ 14 + X ^ 4) * (X ^ 8 + X ^ 22 + X ^ 32)) - 3 -
          2 * ((X ^ 28 + X ^ 14 + X ^ 4) ^ 3 * X ^ 62 +
            (X ^ 8 + X ^ 22 + X ^ 32) ^ 3 * X ^ 46)) : ℚ[X]) =
      4 - (u ^ 2 + u ^ (36 - 2)) := by
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one, map_ofNat]
    rw [hs, hs', ht, ht', hN, hw, hw']
    linear_combination (-5 - u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8 - 3 * u ^ 10 -
      2 * u ^ 12 + u ^ 16 + u ^ 18 + u ^ 22) * hΦ
  rw [halg, h1, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- The first of the two possible values of the trace of `A B⁻¹` at the phases
`ζ³⁰, ζ¹⁶, ζ⁶, 1`, `ζ = exp (2πi / 36)`, has a conjugate larger than `4`. -/
theorem four_lt_norm_aeval_nine_sub :
    4 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 5)
      ((X ^ 30 + X ^ 16 + X ^ 6 + 1) * (X ^ 6 + X ^ 20 + X ^ 30 + X ^ 36) - 1 -
        (X ^ 46 + X ^ 36 + X ^ 30 + X ^ 22 + X ^ 16 + X ^ 6) * X ^ 10 : ℚ[X])‖ := by
  have h36 := exp_pow_pow_self (M := 36) (by norm_num) 5
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 5 (d := 4) (by norm_num)
  have h2 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 5 (d := 30) (by norm_num)
  have h3 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 5 (d := 24) (by norm_num)
  have h4 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 5 (d := 22) (by norm_num)
  have c1 := cos_two_pi_mul_div_neg (M := 36) (e := 5 * 4) (by norm_num) (by norm_num)
  have c2 := half_le_cos_two_pi_mul_div (M := 36) (e := 5 * 30) (by norm_num) (by norm_num)
  have c3 := neg_half_le_cos_two_pi_mul_div (M := 36) (e := 5 * 24) (by norm_num)
    (by norm_num)
  have c4 := cos_two_pi_mul_div_pos (M := 36) (e := 5 * 22) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 5 = u at h36 h1 h2 h3 h4 ⊢
  have halg : aeval u ((X ^ 30 + X ^ 16 + X ^ 6 + 1) * (X ^ 6 + X ^ 20 + X ^ 30 + X ^ 36) - 1 -
        (X ^ 46 + X ^ 36 + X ^ 30 + X ^ 22 + X ^ 16 + X ^ 6) * X ^ 10 : ℚ[X]) =
      3 - (u ^ 4 + u ^ (36 - 4)) + 2 * (u ^ 30 + u ^ (36 - 30)) + (u ^ 24 + u ^ (36 - 24)) +
        (u ^ 22 + u ^ (36 - 22)) := by
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one]
    linear_combination (4 - u ^ 4 + u ^ 6 + u ^ 14 + u ^ 16 - u ^ 20 + u ^ 24 + u ^ 30) * h36
  rw [halg, h1, h2, h3, h4]
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  linarith

/-- The second of the two possible values of the trace of `A B⁻¹` at the phases
`ζ³⁰, ζ¹⁶, ζ⁶, 1`, `ζ = exp (2πi / 36)`, has a conjugate larger than `4`. -/
theorem four_lt_norm_aeval_nine_add :
    4 < ‖aeval (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 7)
      ((X ^ 30 + X ^ 16 + X ^ 6 + 1) * (X ^ 6 + X ^ 20 + X ^ 30 + X ^ 36) - 1 +
        (X ^ 46 + X ^ 36 + X ^ 30 + X ^ 22 + X ^ 16 + X ^ 6) * X ^ 10 : ℚ[X])‖ := by
  have h36 := exp_pow_pow_self (M := 36) (by norm_num) 7
  have h1 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 32) (by norm_num)
  have h2 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 6) (by norm_num)
  have h3 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 26) (by norm_num)
  have h4 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 12) (by norm_num)
  have h5 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 22) (by norm_num)
  have h6 := exp_pow_pow_add_exp_pow_pow (M := 36) (by norm_num) 7 (d := 16) (by norm_num)
  have c1 := cos_two_pi_mul_div_pos (M := 36) (e := 7 * 32) (by norm_num)
  have c2 := half_le_cos_two_pi_mul_div (M := 36) (e := 7 * 6) (by norm_num) (by norm_num)
  have c3 := half_lt_cos_two_pi_mul_div (M := 36) (e := 7 * 26) (by norm_num)
  have c4 := neg_half_le_cos_two_pi_mul_div (M := 36) (e := 7 * 12) (by norm_num)
    (by norm_num)
  have c5 := neg_half_le_cos_two_pi_mul_div (M := 36) (e := 7 * 22) (by norm_num)
    (by norm_num)
  have c6 := half_lt_cos_two_pi_mul_div (M := 36) (e := 7 * 16) (by norm_num)
  generalize Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ 7 = u
    at h36 h1 h2 h3 h4 h5 h6 ⊢
  have halg : aeval u ((X ^ 30 + X ^ 16 + X ^ 6 + 1) * (X ^ 6 + X ^ 20 + X ^ 30 + X ^ 36) - 1 +
        (X ^ 46 + X ^ 36 + X ^ 30 + X ^ 22 + X ^ 16 + X ^ 6) * X ^ 10 : ℚ[X]) =
      3 + (u ^ 32 + u ^ (36 - 32)) + 2 * (u ^ 6 + u ^ (36 - 6)) +
        2 * (u ^ 26 + u ^ (36 - 26)) + (u ^ 12 + u ^ (36 - 12)) + (u ^ 22 + u ^ (36 - 22)) +
        2 * (u ^ 16 + u ^ (36 - 16)) := by
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one]
    linear_combination (4 + u ^ 4 + u ^ 6 + 2 * u ^ 10 + u ^ 14 + u ^ 16 + u ^ 20 + u ^ 24 +
      u ^ 30) * h36
  rw [halg, h1, h2, h3, h4, h5, h6]
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  linarith

end Numbers

section Instances

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N] {a : N → ℂ} {B : Matrix N N ℂ}

/-- Infinite order of `A B⁻¹` for the eigenvalues `c ζ²⁰, c ζ¹⁰, c ζ⁴` of `A`,
`ζ = exp (2πi / 28)`. -/
theorem pow_ne_one_of_card_three_of_seven (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    (e : Fin 3 ≃ N) {c : ℂ} (hc : c * star c = 1)
    (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^
      (![20, 10, 4] : Fin 3 → ℕ) i) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  have hn : Fintype.card N = 3 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hS := sum_eq_mul_aeval_of_forall e hval
  have hS' := sum_star_eq_mul_aeval_of_forall e hval (by norm_num) (by decide)
  rw [show (∑ i : Fin 3, (X : ℚ[X]) ^ (![20, 10, 4] : Fin 3 → ℕ) i) =
    X ^ 20 + X ^ 10 + X ^ 4 by simp [Fin.sum_univ_three]] at hS
  rw [show (∑ i : Fin 3, (X : ℚ[X]) ^ (28 - (![20, 10, 4] : Fin 3 → ℕ) i)) =
    X ^ 8 + X ^ 18 + X ^ 24 by simp [Fin.sum_univ_three]] at hS'
  exact pow_ne_one_of_card_three hn (mul_star_eq_one_of_forall e hval (by norm_num) hc) hB
    hbraid hirr (by norm_num) hc hS hS' (j := 5) (by norm_num) three_lt_norm_aeval_seven

/-- Infinite order of `A B⁻¹` for two eigenvalues `c ζ ^ (p + 6)`, `c ζ ^ p` of `A`,
`ζ = exp (2πi / 28)`. -/
theorem pow_ne_one_of_card_two_of_seven (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    (e : Fin 2 ≃ N) {c : ℂ} (hc : c * star c = 1) {p : Fin 2 → ℕ} (hp : p 0 = p 1 + 6)
    (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^ p i) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  have hn : Fintype.card N = 2 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have h28 := (Complex.isPrimitiveRoot_exp 28 (by norm_num)).pow_eq_one
  have hζ : Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ≠ 0 := Complex.exp_ne_zero _
  refine pow_ne_one_of_card_two hn (mul_star_eq_one_of_forall e hval (by norm_num) hc) hB
    hbraid hirr (by norm_num) (R := X ^ 6) (R' := X ^ 22) (i := e 0) (j := e 1)
    (e.injective.ne (by decide)) ?_ ?_ (t := 5) (by norm_num) two_lt_norm_aeval_seven
  · rw [hval, hval, hp, map_pow, aeval_X, pow_add]
    field_simp
  · rw [hval, hval, hp, map_pow, aeval_X, pow_add, div_eq_iff (by positivity)]
    linear_combination (-c * Complex.exp (2 * Real.pi * Complex.I / (28 : ℕ)) ^ p 1) * h28

/-- Infinite order of `A B⁻¹` for the eigenvalues `c ζ¹⁶, c ζ⁶, c` of `A`,
`ζ = exp (2πi / 36)`. -/
theorem pow_ne_one_of_card_three_of_nine (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    (e : Fin 3 ≃ N) {c : ℂ} (hc : c * star c = 1)
    (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^
      (![16, 6, 0] : Fin 3 → ℕ) i) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  have hn : Fintype.card N = 3 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hS := sum_eq_mul_aeval_of_forall e hval
  have hS' := sum_star_eq_mul_aeval_of_forall e hval (by norm_num) (by decide)
  rw [show (∑ i : Fin 3, (X : ℚ[X]) ^ (![16, 6, 0] : Fin 3 → ℕ) i) =
    X ^ 16 + X ^ 6 + 1 by simp [Fin.sum_univ_three]] at hS
  rw [show (∑ i : Fin 3, (X : ℚ[X]) ^ (36 - (![16, 6, 0] : Fin 3 → ℕ) i)) =
    X ^ 20 + X ^ 30 + X ^ 36 by simp [Fin.sum_univ_three]] at hS'
  exact pow_ne_one_of_card_three hn (mul_star_eq_one_of_forall e hval (by norm_num) hc) hB
    hbraid hirr (by norm_num) hc hS hS' (j := 7) (by norm_num) three_lt_norm_aeval_nine

/-- Infinite order of `A³ B⁻³` for the eigenvalues `c ζ²⁸, c ζ¹⁴, c ζ⁴` of `A`,
`ζ = exp (2πi / 36)`; for these, `A B⁻¹` has order nine. -/
theorem pow_ne_one_of_card_three_of_nine_of_cube (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    (e : Fin 3 ≃ N) {c : ℂ} (hc : c * star c = 1)
    (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^
      (![28, 14, 4] : Fin 3 → ℕ) i) :
    ∀ k : ℕ, 0 < k → (diagonal a ^ 3 * star B ^ 3) ^ k ≠ 1 := by
  have hn : Fintype.card N = 3 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hS := sum_eq_mul_aeval_of_forall e hval
  have hS' := sum_star_eq_mul_aeval_of_forall e hval (by norm_num) (by decide)
  have hT := prod_eq_mul_aeval_of_forall e hval
  have hT' := prod_star_eq_mul_aeval_of_forall e hval (by norm_num) (by decide)
  rw [show (∑ i : Fin 3, (X : ℚ[X]) ^ (![28, 14, 4] : Fin 3 → ℕ) i) =
    X ^ 28 + X ^ 14 + X ^ 4 by simp [Fin.sum_univ_three]] at hS
  rw [show (∑ i : Fin 3, (X : ℚ[X]) ^ (36 - (![28, 14, 4] : Fin 3 → ℕ) i)) =
    X ^ 8 + X ^ 22 + X ^ 32 by simp [Fin.sum_univ_three]] at hS'
  rw [show (∑ i : Fin 3, (![28, 14, 4] : Fin 3 → ℕ) i) = 46 by simp [Fin.sum_univ_three]]
    at hT
  rw [show (∑ i : Fin 3, (36 - (![28, 14, 4] : Fin 3 → ℕ) i)) = 62 by
    simp [Fin.sum_univ_three]] at hT'
  exact pow_ne_one_of_card_three_of_cube hn (mul_star_eq_one_of_forall e hval (by norm_num) hc)
    hB hbraid hirr (by norm_num) hc hS hS' hT hT' (j := 5) (by norm_num)
    three_lt_norm_aeval_nine_cube

/-- Infinite order of `A B⁻¹` for two eigenvalues `c ζ ^ (p + 10)`, `c ζ ^ p` of `A`,
`ζ = exp (2πi / 36)`. -/
theorem pow_ne_one_of_card_two_of_nine (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    (e : Fin 2 ≃ N) {c : ℂ} (hc : c * star c = 1) {p : Fin 2 → ℕ} (hp : p 0 = p 1 + 10)
    (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ p i) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  have hn : Fintype.card N = 2 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have h36 := (Complex.isPrimitiveRoot_exp 36 (by norm_num)).pow_eq_one
  have hζ : Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ≠ 0 := Complex.exp_ne_zero _
  refine pow_ne_one_of_card_two hn (mul_star_eq_one_of_forall e hval (by norm_num) hc) hB
    hbraid hirr (by norm_num) (R := X ^ 10) (R' := X ^ 26) (i := e 0) (j := e 1)
    (e.injective.ne (by decide)) ?_ ?_ (t := 7) (by norm_num) two_lt_norm_aeval_nine
  · rw [hval, hval, hp, map_pow, aeval_X, pow_add]
    field_simp
  · rw [hval, hval, hp, map_pow, aeval_X, pow_add, div_eq_iff (by positivity)]
    linear_combination (-c * Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ p 1) * h36

/-- Infinite order of `A B⁻¹` for the eigenvalues `c ζ³⁰, c ζ¹⁶, c ζ⁶, c` of `A`,
`ζ = exp (2πi / 36)`. -/
theorem pow_ne_one_of_card_four_of_nine (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B)
    (hirr : ∀ X : Matrix N N ℂ, X * diagonal a = diagonal a * X → X * B = B * X →
      ∃ c : ℂ, X = c • (1 : Matrix N N ℂ))
    (e : Fin 4 ≃ N) {c : ℂ} (hc : c * star c = 1)
    (hval : ∀ i, a (e i) = c * Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^
      (![30, 16, 6, 0] : Fin 4 → ℕ) i) :
    ∀ k : ℕ, 0 < k → (diagonal a * star B) ^ k ≠ 1 := by
  have hn : Fintype.card N = 4 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have h36 := (Complex.isPrimitiveRoot_exp 36 (by norm_num)).pow_eq_one
  have hS := sum_eq_mul_aeval_of_forall e hval
  have hS' := sum_star_eq_mul_aeval_of_forall e hval (by norm_num) (by decide)
  have hQ := sum_sq_eq_mul_aeval_of_forall e hval
  have hT := prod_eq_mul_aeval_of_forall e hval
  rw [show (∑ i : Fin 4, (X : ℚ[X]) ^ (![30, 16, 6, 0] : Fin 4 → ℕ) i) =
    X ^ 30 + X ^ 16 + X ^ 6 + 1 by simp [Fin.sum_univ_four]] at hS
  rw [show (∑ i : Fin 4, (X : ℚ[X]) ^ (36 - (![30, 16, 6, 0] : Fin 4 → ℕ) i)) =
    X ^ 6 + X ^ 20 + X ^ 30 + X ^ 36 by simp [Fin.sum_univ_four]] at hS'
  rw [show (∑ i : Fin 4, (X : ℚ[X]) ^ (2 * (![30, 16, 6, 0] : Fin 4 → ℕ) i)) =
    X ^ 60 + X ^ 32 + X ^ 12 + 1 by simp [Fin.sum_univ_four]] at hQ
  rw [show (∑ i : Fin 4, (![30, 16, 6, 0] : Fin 4 → ℕ) i) = 52 by simp [Fin.sum_univ_four]]
    at hT
  refine pow_ne_one_of_card_four hn (mul_star_eq_one_of_forall e hval (by norm_num) hc)
    (injective_of_forall e hval (by norm_num) hc0 (by decide) (by decide)) hB hbraid hirr
    (by norm_num) (E := X ^ 46 + X ^ 36 + X ^ 30 + X ^ 22 + X ^ 16 + X ^ 6) (U := X ^ 26)
    (U' := X ^ 10) hc hS hS' ?_ ?_ ?_ (j₁ := 5) (j₂ := 7) (by norm_num) (by norm_num)
    four_lt_norm_aeval_nine_sub four_lt_norm_aeval_nine_add
  · rw [hS, hQ]
    simp only [map_add, map_pow, aeval_X, map_one]
    ring
  · rw [hT]
    simp only [map_pow, aeval_X]
    ring
  · simp only [map_pow, aeval_X]
    rw [← pow_add]
    exact h36

end Instances

end JonesRep
