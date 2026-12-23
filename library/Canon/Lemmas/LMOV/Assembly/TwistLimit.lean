/-
Congruences of cumulants from their values at infinitely many twists.
-/
import Canon.Lemmas.LMOV.Congruence.TwistPolynomial
import Canon.Lemmas.LMOV.Cumulant.Multilinear

/-!
# From twisted decorations to the decorations themselves

The twisted decoration of a class is a combination of components weighted by the powers
`y ^ (t m)` of a unit `y ≡ ε = ±1`.  A congruence of cumulants that holds for infinitely many odd
`t` holds with the powers replaced by the signs `ε ^ m`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.exists_sum_eq_pow_mul_of_forall_odd`: the congruence of sums at odd twists.
* `LMOV.Assembly.exists_cumulant_eq_pow_mul_of_forall_odd`: for one cumulant.
* `LMOV.Assembly.exists_cumulant_sub_eq_pow_mul_of_forall_odd`: for two cumulants.
* `LMOV.Assembly.oddTwists_infinite`: odd twists prime to given numbers.
-/

namespace LMOV.Assembly

open Finset Congruence Cumulant

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] (f : R →+* K)
  (hf : Function.Injective f) {e : R} (he : e ≠ 0)
  (hden : ∀ x : K, ∃ (a : ℕ) (r : R), f e ^ a * x = f r)

/-- The twists `t` that are odd and `1` modulo `L`. -/
def oddTwists (L : ℕ) : Set ℕ :=
  Set.range fun k : ℕ => 2 * L * k + 1

/-- There are infinitely many such twists. -/
theorem oddTwists_infinite {L : ℕ} (hL : 0 < L) : (oddTwists L).Infinite :=
  Set.infinite_range_of_injective fun a b h => by
    simpa [hL.ne'] using h

/-- These twists are odd. -/
theorem odd_of_mem_oddTwists {L t : ℕ} (h : t ∈ oddTwists L) : Odd t := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨L * k, by ring⟩

/-- These twists are prime to the divisors of `L`. -/
theorem coprime_of_mem_oddTwists {L t b : ℕ} (h : t ∈ oddTwists L) (hb : b ∣ L) :
    Nat.Coprime t b := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨d, rfl⟩ := hb
  dsimp only
  rw [show 2 * (b * d) * k + 1 = 1 + 2 * d * k * b by ring]
  exact (Nat.coprime_add_mul_right_left _ _ _).2 (Nat.coprime_one_left b)

variable (y ε : Rˣ) (hε : ε ^ 2 = 1) (hy : e ∣ (y : R) - ε)

omit [Algebra ℚ R] in
/-- A product of powers of one unit is the power to the sum of the exponents. -/
theorem prod_zpow_exp {α : Type*} (u : Rˣ) (s : Finset α) (g : α → ℤ) :
    ∏ i ∈ s, u ^ g i = u ^ ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [prod_cons, sum_cons, ih, zpow_add]

omit [Algebra ℚ R] in
/-- A sign to an integer power depends only on the parity. -/
theorem sign_zpow_eq {ε : Rˣ} (hε : ε ^ 2 = 1) {a b : ℤ} (h : 2 ∣ a - b) : ε ^ a = ε ^ b := by
  obtain ⟨d, hd⟩ := h
  rw [show a = b + 2 * d by omega, zpow_add, zpow_mul, zpow_ofNat, hε, one_zpow, mul_one]

include hf he hden hε hy

/-- A congruence of a sum at infinitely many odd twists holds at the signs. -/
theorem exists_sum_eq_pow_mul_of_forall_odd {α : Type*} (s : Finset α) (c : α → K) (m : α → ℤ)
    (M : ℕ) {T : Set ℕ} (hT : T.Infinite) (hodd : ∀ t ∈ T, Odd t)
    (h : ∀ t ∈ T, ∃ r : R,
      ∑ i ∈ s, c i * f ((y ^ ((t : ℤ) * m i) : Rˣ) : R) = f (e ^ M * r)) :
    ∃ r : R, ∑ i ∈ s, c i * f ((ε ^ m i : Rˣ) : R) = f (e ^ M * r) := by
  have hy' : e ∣ ((ε * y : Rˣ) : R) - 1 := by
    rw [Units.val_mul, show (ε : R) * y - 1 = ε * ((y : R) - ε) by
      rw [mul_sub, ← Units.val_mul ε ε, ← sq, hε, Units.val_one]]
    exact hy.mul_left _
  refine exists_sum_eq_pow_mul_of_forall_zpow f hf he (ε * y) hy' s
    (fun i => c i * f ((ε ^ m i : Rˣ) : R)) m M (fun i _ => hden _) hT fun t ht => ?_
  obtain ⟨r, hr⟩ := h t ht
  refine ⟨r, hr ▸ sum_congr rfl fun i _ => ?_⟩
  rw [mul_assoc, ← map_mul, ← Units.val_mul, mul_zpow, ← mul_assoc, ← zpow_add]
  obtain ⟨d, hd⟩ := hodd t ht
  rw [sign_zpow_eq hε (a := m i + t * m i) (b := 0)
    ⟨m i * (d + 1), by subst hd; push_cast; ring⟩, zpow_zero, one_mul]

omit [Algebra ℚ R] hf he hden hy in
/-- The signs of the components depend only on the parities. -/
theorem prod_mul_sign {S : Finset ℕ} {κ : ℕ → Type*} (χ : ∀ c, κ c → K) (m : ∀ c, κ c → ℤ)
    (w : ℕ → ℤ) (hm : ∀ (c : S) j, 2 ∣ m c j - w c) (φ : ∀ c : S, κ c) :
    (∏ c : S, χ c (φ c)) * f ((ε ^ ∑ c : S, m c (φ c) : Rˣ) : R) =
      f ((ε ^ ∑ c ∈ S, w c : Rˣ) : R) * ∏ c : S, χ c (φ c) := by
  rw [mul_comm, sign_zpow_eq hε (b := ∑ c ∈ S, w c)]
  rw [← sum_coe_sort S w, ← sum_sub_distrib]
  exact dvd_sum fun c _ => hm c _

variable {M : ℕ → Type*} [∀ c, AddCommGroup (M c)] [∀ c, Module K (M c)]
  {V : (∀ c, M c) → Finset ℕ → K} {S : Finset ℕ} (hV : IsMultilinearMoments V S)
  {κ : ℕ → Type*} [∀ c, Fintype (κ c)] (χ : ∀ c, κ c → K) (m : ∀ c, κ c → ℤ)
  (E : ∀ c, κ c → M c)

/-- The decorations with the components weighted by their coefficients. -/
def components (c : ℕ) : M c :=
  ∑ j, χ c j • E c j

/-- The decorations twisted `t` times. -/
def twisted (t : ℕ) (c : ℕ) : M c :=
  ∑ j, (χ c j * f ((y ^ ((t : ℤ) * m c j) : Rˣ) : R)) • E c j

/-- The choices of components, completed by the twisted decoration. -/
noncomputable def choiceDeco (φ : ∀ c : S, κ c) (c : ℕ) : M c :=
  if h : c ∈ S then E c (φ ⟨c, h⟩) else 0

include hV

omit [Algebra ℚ R] hf he hden hε hy in
/-- The cumulant of the twisted decorations as a sum over choices of components. -/
theorem cumulant_twisted (t : ℕ) :
    cumulant (V (twisted f y χ m E t)) S = ∑ φ : ∀ c : S, κ c,
      (∏ c : S, χ c (φ c)) * cumulant (V (choiceDeco E φ)) S *
        f ((y ^ ((t : ℤ) * ∑ c : S, m c (φ c)) : Rˣ) : R) := by
  rw [hV.cumulant_sum subset_rfl (fun c j => χ c j * f ((y ^ ((t : ℤ) * m c j) : Rˣ) : R)) E
    (twisted f y χ m E t) (fun _ => rfl) (choiceDeco E)
    fun φ c => by rw [choiceDeco, dif_pos c.2]]
  refine sum_congr rfl fun φ _ => ?_
  rw [prod_mul_distrib, ← map_prod, ← Units.coe_prod, prod_zpow_exp, ← mul_sum]
  ring

omit [Algebra ℚ R] hf he hden hy in
/-- The cumulant of the components with the signs of the twists. -/
theorem sum_choice_mul_sign (w : ℕ → ℤ) (hm : ∀ (c : S) j, 2 ∣ m c j - w c) :
    ∑ φ : ∀ c : S, κ c, (∏ c : S, χ c (φ c)) * cumulant (V (choiceDeco E φ)) S *
        f ((ε ^ ∑ c : S, m c (φ c) : Rˣ) : R) =
      f ((ε ^ ∑ c ∈ S, w c : Rˣ) : R) * cumulant (V (components χ E)) S := by
  rw [hV.cumulant_sum subset_rfl χ E (components χ E) (fun _ => rfl) (choiceDeco E)
    fun φ c => by rw [choiceDeco, dif_pos c.2], mul_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [mul_right_comm, prod_mul_sign f ε hε χ m w hm φ, mul_assoc]

/-- A congruence at infinitely many odd twists holds for the decorations. -/
theorem exists_cumulant_eq_pow_mul_of_forall_odd (w : ℕ → ℤ)
    (hm : ∀ (c : S) j, 2 ∣ m c j - w c) (n : ℕ) {T : Set ℕ} (hT : T.Infinite)
    (hodd : ∀ t ∈ T, Odd t)
    (h : ∀ t ∈ T, ∃ r : R, cumulant (V (twisted f y χ m E t)) S = f (e ^ n * r)) :
    ∃ r : R, cumulant (V (components χ E)) S = f (e ^ n * r) := by
  obtain ⟨r, hr⟩ := exists_sum_eq_pow_mul_of_forall_odd f hf he hden y ε hε hy univ
    (fun φ : ∀ c : S, κ c => (∏ c : S, χ c (φ c)) * cumulant (V (choiceDeco E φ)) S)
    (fun φ => ∑ c : S, m c (φ c)) n hT hodd fun t ht => by
      obtain ⟨r, hr⟩ := h t ht
      exact ⟨r, by rw [← hr, cumulant_twisted f y hV χ m E t]⟩
  rw [sum_choice_mul_sign f ε hε hV χ m E w hm] at hr
  exact ⟨((ε ^ ∑ c ∈ S, w c)⁻¹ : Rˣ) * r, by
    rw [mul_left_comm, map_mul, ← hr, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]⟩

variable {M' : ℕ → Type*} [∀ c, AddCommGroup (M' c)] [∀ c, Module K (M' c)]
  {V' : (∀ c, M' c) → Finset ℕ → K} (hV' : IsMultilinearMoments V' S)
  {κ' : ℕ → Type*} [∀ c, Fintype (κ' c)] (χ' : ∀ c, κ' c → K) (m' : ∀ c, κ' c → ℤ)
  (E' : ∀ c, κ' c → M' c)

include hV'

/-- A congruence of two cumulants at infinitely many odd twists holds for the decorations, with
the signs of the two parities. -/
theorem exists_cumulant_sub_eq_pow_mul_of_forall_odd (w w' : ℕ → ℤ)
    (hm : ∀ (c : S) j, 2 ∣ m c j - w c) (hm' : ∀ (c : S) j, 2 ∣ m' c j - w' c)
    (a a' : K) (n : ℕ) {T : Set ℕ} (hT : T.Infinite) (hodd : ∀ t ∈ T, Odd t)
    (h : ∀ t ∈ T, ∃ r : R, a * cumulant (V (twisted f y χ m E t)) S -
      a' * cumulant (V' (twisted f y χ' m' E' t)) S = f (e ^ n * r)) :
    ∃ r : R, a * f ((ε ^ ∑ c ∈ S, w c : Rˣ) : R) * cumulant (V (components χ E)) S -
      a' * f ((ε ^ ∑ c ∈ S, w' c : Rˣ) : R) * cumulant (V' (components χ' E')) S =
        f (e ^ n * r) := by
  have hsum : ∀ u : Rˣ, ∀ t : ℤ,
      a * ∑ φ : ∀ c : S, κ c, (∏ c : S, χ c (φ c)) * cumulant (V (choiceDeco E φ)) S *
          f ((u ^ (t * ∑ c : S, m c (φ c)) : Rˣ) : R) -
        a' * ∑ φ : ∀ c : S, κ' c, (∏ c : S, χ' c (φ c)) * cumulant (V' (choiceDeco E' φ)) S *
          f ((u ^ (t * ∑ c : S, m' c (φ c)) : Rˣ) : R) =
      ∑ i : (∀ c : S, κ c) ⊕ (∀ c : S, κ' c),
        Sum.elim (fun φ => a * ((∏ c : S, χ c (φ c)) * cumulant (V (choiceDeco E φ)) S))
          (fun φ => -a' * ((∏ c : S, χ' c (φ c)) * cumulant (V' (choiceDeco E' φ)) S)) i *
          f ((u ^ (t * Sum.elim (fun φ => ∑ c : S, m c (φ c))
            (fun φ => ∑ c : S, m' c (φ c)) i) : Rˣ) : R) := fun u t => by
    rw [Fintype.sum_sum_type, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> exact sum_congr rfl fun φ _ => by simp only [Sum.elim_inl, Sum.elim_inr]; ring
  obtain ⟨r, hr⟩ := exists_sum_eq_pow_mul_of_forall_odd f hf he hden y ε hε hy univ _
    (Sum.elim (fun φ : ∀ c : S, κ c => ∑ c : S, m c (φ c))
      fun φ : ∀ c : S, κ' c => ∑ c : S, m' c (φ c)) n hT hodd fun t ht => by
      obtain ⟨r, hr⟩ := h t ht
      refine ⟨r, ?_⟩
      rw [← hr, cumulant_twisted f y hV χ m E t, cumulant_twisted f y hV' χ' m' E' t]
      exact (hsum y t).symm
  refine ⟨r, ?_⟩
  rw [← hr, mul_assoc, mul_assoc, ← sum_choice_mul_sign f ε hε hV χ m E w hm,
    ← sum_choice_mul_sign f ε hε hV' χ' m' E' w' hm']
  simpa using hsum ε 1

end LMOV.Assembly
