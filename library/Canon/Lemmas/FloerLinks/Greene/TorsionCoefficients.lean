/-
Torsion coefficients of a symmetric Laurent polynomial and their periodisation.
-/
import Canon.Casson.Walker
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Torsion coefficients and their periodisation

For `Δ = ∑ aₓ T ^ x` the torsion coefficient at `n` is `∑ₓ max (x - |n|) 0 * aₓ`.  If `Δ` is
symmetric with value `1` at `1`, its second difference is `aₙ`, less one at zero, and its sum over
all `n` is half of `Γ`.  If moreover the nonzero coefficients are `±1`, alternate, and the top one
is `1` in degree `g`, it drops by `0` or `1` at each step, is positive below `g` and zero from `g`
on.  The periodisation sums it over the classes modulo `p`.

## Main definitions

* `FloerLinks.Greene.coeffTail`, `FloerLinks.Greene.torsionValue`,
  `FloerLinks.Greene.periodicTorsion`.

## Main results

* `FloerLinks.Greene.torsionValue_nonneg`, `FloerLinks.Greene.torsionValue_antitone`,
  `FloerLinks.Greene.isLeast_torsionValue_eq_zero`: the shape.
* `FloerLinks.Greene.periodicTorsion_second_difference`: the second difference of the
  periodisation is the sum of the coefficients over a class, less one at zero.
* `FloerLinks.Greene.sum_periodicTorsion`: the sum over a period.
* `FloerLinks.Greene.torsionValue_le_periodicTorsion`,
  `FloerLinks.Greene.periodicTorsion_eq_torsionValue`: comparison with one class.
-/

open scoped LaurentPolynomial
open Finset LaurentPolynomial

namespace FloerLinks.Greene

variable (Δ : ℤ[T;T⁻¹])

/-- The sum of the coefficients in the degrees from `m` on. -/
noncomputable def coeffTail (m : ℤ) : ℤ :=
  ∑ x ∈ Δ.coeff.support, if m ≤ x then Δ.coeff x else 0

/-- The torsion coefficient at `|n|`. -/
noncomputable def torsionValue (n : ℤ) : ℤ :=
  ∑ x ∈ Δ.coeff.support, max (x - |n|) 0 * Δ.coeff x

/-- A bound of the degrees. -/
noncomputable def degreeBound : ℕ :=
  Δ.coeff.support.sup Int.natAbs

/-- The torsion coefficients summed over a class modulo `p`. -/
noncomputable def periodicTorsion (p : ℕ) (i : ℤ) : ℤ :=
  ∑ n ∈ Icc (-(degreeBound Δ : ℤ)) (degreeBound Δ),
    if (p : ℤ) ∣ n - i then torsionValue Δ n else 0

variable {Δ}

/-- The degree bound bounds every degree of the support. -/
theorem natAbs_le_degreeBound {x : ℤ} (hx : x ∈ Δ.coeff.support) : x.natAbs ≤ degreeBound Δ :=
  le_sup hx

/-- The torsion coefficients are even. -/
theorem torsionValue_neg (n : ℤ) : torsionValue Δ (-n) = torsionValue Δ n := by
  simp [torsionValue]

/-- The torsion coefficients vanish from the degree bound on. -/
theorem torsionValue_eq_zero_of_le {n : ℤ} (h : (degreeBound Δ : ℤ) ≤ |n|) :
    torsionValue Δ n = 0 :=
  sum_eq_zero fun x hx => by
    have := natAbs_le_degreeBound hx
    rw [max_eq_right (by omega), zero_mul]

/-- A polynomial fixed by `T ↦ T⁻¹` has symmetric coefficients. -/
theorem coeff_neg_of_invert_eq (h : invert Δ = Δ) (x : ℤ) : Δ.coeff (-x) = Δ.coeff x := by
  conv_rhs => rw [← h, invert_apply]

/-- A value `1` at `1` says that the coefficients add up to one. -/
theorem sum_coeff_eq_one_of_eval₂ (h : eval₂ (RingHom.id ℤ) 1 Δ = 1) :
    (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1 := by
  rwa [eval₂_one_eq_sum] at h

/-- A sum weighted by symmetric coefficients does not see the sign of the degree. -/
theorem sum_support_neg (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x) {A : Type*} [AddCommMonoid A]
    (f : ℤ → ℤ → A) :
    ∑ x ∈ Δ.coeff.support, f (-x) (Δ.coeff x) = ∑ x ∈ Δ.coeff.support, f x (Δ.coeff x) :=
  sum_nbij' (fun x => -x) (fun x => -x)
    (fun x hx => by simpa [hsym] using hx) (fun x hx => by simpa [hsym] using hx)
    (fun x _ => neg_neg x) (fun x _ => neg_neg x) fun x _ => by rw [hsym]

/-- One less than the middle coefficient is twice the sum of those in positive degree. -/
theorem two_mul_coeffTail_one (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x)
    (hone : (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1) : 2 * coeffTail Δ 1 + Δ.coeff 0 = 1 := by
  have hneg := sum_support_neg hsym fun x a => if 1 ≤ x then a else 0
  have h0 : (∑ x ∈ Δ.coeff.support, if 0 = x then Δ.coeff x else 0) = Δ.coeff 0 := by
    simp +contextual
  have e : ∀ x ∈ Δ.coeff.support, Δ.coeff x = (if 1 ≤ x then Δ.coeff x else 0) +
      (if 1 ≤ -x then Δ.coeff x else 0) + if 0 = x then Δ.coeff x else 0 := fun x _ => by
    split_ifs <;> omega
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, hneg, h0] at hone
  rw [coeffTail]
  omega

/-- A tail is its first coefficient and the next tail. -/
theorem coeffTail_eq_add (m : ℤ) : coeffTail Δ m = Δ.coeff m + coeffTail Δ (m + 1) := by
  have e : ∀ x ∈ Δ.coeff.support, (if m ≤ x then Δ.coeff x else 0) =
      (if m = x then Δ.coeff x else 0) + if m + 1 ≤ x then Δ.coeff x else 0 := fun x _ => by
    split_ifs <;> omega
  rw [coeffTail, sum_congr rfl e, sum_add_distrib, coeffTail]
  congr 1
  simp +contextual

/-- The torsion coefficients drop by the tails. -/
theorem torsionValue_sub {n : ℤ} (hn : 0 ≤ n) :
    torsionValue Δ n - torsionValue Δ (n + 1) = coeffTail Δ (n + 1) := by
  rw [torsionValue, torsionValue, coeffTail, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [abs_of_nonneg hn, abs_of_nonneg (by omega : 0 ≤ n + 1), ← sub_mul]
  split_ifs with h
  · rw [max_eq_left (by omega), max_eq_left (by omega)]
    ring
  · rw [max_eq_right (by omega), max_eq_right (by omega)]
    ring

/-- The second difference of the torsion coefficients. -/
theorem torsionValue_second_difference (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x)
    (hone : (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1) (n : ℤ) :
    torsionValue Δ (n - 1) - 2 * torsionValue Δ n + torsionValue Δ (n + 1) =
      Δ.coeff n - if n = 0 then 1 else 0 := by
  have hpos : ∀ m : ℤ, 1 ≤ m →
      torsionValue Δ (m - 1) - 2 * torsionValue Δ m + torsionValue Δ (m + 1) = Δ.coeff m := by
    intro m hm
    have h1 := torsionValue_sub (Δ := Δ) (n := m - 1) (by omega)
    have h2 := torsionValue_sub (Δ := Δ) (n := m) (by omega)
    rw [sub_add_cancel] at h1
    have := coeffTail_eq_add (Δ := Δ) m
    linarith
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h := hpos (-n) (by omega)
    rw [show -n - 1 = -(n + 1) by ring, show -n + 1 = -(n - 1) by ring, torsionValue_neg,
      torsionValue_neg, torsionValue_neg, hsym] at h
    rw [if_neg hn.ne]
    linarith
  · have h := torsionValue_sub (Δ := Δ) (n := 0) le_rfl
    rw [zero_add] at h
    rw [zero_sub, zero_add, torsionValue_neg, if_pos rfl]
    linarith [two_mul_coeffTail_one hsym hone]
  · rw [if_neg hn.ne', sub_zero]
    exact hpos n hn

section Shape

variable {g : ℕ} (hg : IsGreatest {x : ℤ | Δ.coeff x ≠ 0} g) (htop : Δ.coeff g = 1)
  (hval : ∀ x, Δ.coeff x = 0 ∨ Δ.coeff x = 1 ∨ Δ.coeff x = -1)
  (halt : ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
    (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0)

include hg in
/-- The coefficients above the top degree vanish. -/
theorem coeff_eq_zero_of_gt {x : ℤ} (hx : (g : ℤ) < x) : Δ.coeff x = 0 :=
  of_not_not fun h => (hg.2 h).not_gt hx

include hg htop hval halt in
/-- A tail is one or zero, by the sign of its first coefficient. -/
theorem coeffTail_cases (m : ℤ) :
    (coeffTail Δ m = 1 ∧ ∃ x, m ≤ x ∧ Δ.coeff x = 1 ∧ ∀ c, m ≤ c → c < x → Δ.coeff c = 0) ∨
      (coeffTail Δ m = 0 ∧ ((∀ x, m ≤ x → Δ.coeff x = 0) ∨
        ∃ x, m ≤ x ∧ Δ.coeff x = -1 ∧ ∀ c, m ≤ c → c < x → Δ.coeff c = 0)) := by
  suffices h : ∀ d : ℕ, ∀ m : ℤ, (g : ℤ) + 1 - m ≤ d →
      (coeffTail Δ m = 1 ∧ ∃ x, m ≤ x ∧ Δ.coeff x = 1 ∧ ∀ c, m ≤ c → c < x → Δ.coeff c = 0) ∨
        (coeffTail Δ m = 0 ∧ ((∀ x, m ≤ x → Δ.coeff x = 0) ∨
          ∃ x, m ≤ x ∧ Δ.coeff x = -1 ∧ ∀ c, m ≤ c → c < x → Δ.coeff c = 0)) from
    h ((g : ℤ) + 1 - m).toNat m (Int.self_le_toNat _)
  intro d
  induction d with
  | zero =>
    intro m hm
    have hz : ∀ x, m ≤ x → Δ.coeff x = 0 := fun x hx => coeff_eq_zero_of_gt hg (by omega)
    exact Or.inr ⟨sum_eq_zero fun x _ => by split_ifs with h <;> simp [hz x, *], Or.inl hz⟩
  | succ d ih =>
    intro m hm
    have hrec := coeffTail_eq_add (Δ := Δ) m
    have hstep : ∀ {x}, m + 1 ≤ x → Δ.coeff x ≠ 0 → (∀ c, m + 1 ≤ c → c < x → Δ.coeff c = 0) →
        Δ.coeff m ≠ 0 → Δ.coeff m * Δ.coeff x < 0 := fun hx h0 hc hm0 =>
      halt m _ (by omega) hm0 h0 fun c h1 h2 => hc c (by omega) h2
    rcases hval m with h | h | h
    · have hc : ∀ {x : ℤ}, (∀ c, m + 1 ≤ c → c < x → Δ.coeff c = 0) →
          ∀ c, m ≤ c → c < x → Δ.coeff c = 0 := fun hc c h1 h2 => by
        rcases h1.eq_or_lt with rfl | h1
        exacts [h, hc c h1 h2]
      rcases ih (m + 1) (by omega) with ⟨e, x, h1, h2, h3⟩ | ⟨e, hz | ⟨x, h1, h2, h3⟩⟩
      · exact Or.inl ⟨by omega, x, by omega, h2, hc h3⟩
      · refine Or.inr ⟨by omega, Or.inl fun x hx => ?_⟩
        rcases hx.eq_or_lt with rfl | hx
        exacts [h, hz x hx]
      · exact Or.inr ⟨by omega, Or.inr ⟨x, by omega, h2, hc h3⟩⟩
    · refine Or.inl ⟨?_, m, le_rfl, h, fun c h1 h2 => by omega⟩
      rcases ih (m + 1) (by omega) with ⟨e, x, h1, h2, h3⟩ | ⟨e, -⟩
      · have := hstep h1 (by omega) h3 (by omega)
        rw [h, h2] at this
        omega
      · omega
    · refine Or.inr ⟨?_, Or.inr ⟨m, le_rfl, h, fun c h1 h2 => by omega⟩⟩
      rcases ih (m + 1) (by omega) with ⟨e, -⟩ | ⟨e, hz | ⟨x, h1, h2, h3⟩⟩
      · omega
      · rcases (hg.2 (show Δ.coeff m ≠ 0 by omega)).eq_or_lt with rfl | hlt
        · omega
        · have := hz g hlt
          omega
      · have := hstep h1 (by omega) h3 (by omega)
        rw [h, h2] at this
        omega

include hg htop hval halt in
/-- A tail is zero or one. -/
theorem coeffTail_mem (m : ℤ) : coeffTail Δ m = 0 ∨ coeffTail Δ m = 1 := by
  rcases coeffTail_cases hg htop hval halt m with ⟨h, -⟩ | ⟨h, -⟩
  exacts [Or.inr h, Or.inl h]

include hg htop in
/-- The tail at the top degree is one. -/
theorem coeffTail_top : coeffTail Δ g = 1 := by
  rw [coeffTail, sum_eq_single_of_mem (g : ℤ) (Finsupp.mem_support_iff.2 hg.1) fun x hx hne => by
    rw [if_neg fun h => Finsupp.mem_support_iff.1 hx
      (coeff_eq_zero_of_gt hg (lt_of_le_of_ne h hne.symm))], if_pos le_rfl, htop]

include hg in
/-- The torsion coefficients vanish from the top degree on. -/
theorem torsionValue_eq_zero {n : ℤ} (hn : (g : ℤ) ≤ |n|) : torsionValue Δ n = 0 :=
  sum_eq_zero fun x hx => by
    rw [max_eq_right (by linarith [hg.2 (Finsupp.mem_support_iff.1 hx)]), zero_mul]

include hg htop hval halt in
/-- The torsion coefficients are antitone and fall by at most one at each step. -/
theorem torsionValue_step {n : ℕ} :
    torsionValue Δ (n + 1 : ℕ) ≤ torsionValue Δ n ∧
      torsionValue Δ n ≤ torsionValue Δ (n + 1 : ℕ) + 1 := by
  have h := torsionValue_sub (Δ := Δ) (n := (n : ℤ)) (Int.natCast_nonneg n)
  have := coeffTail_mem hg htop hval halt ((n : ℤ) + 1)
  push_cast
  omega

include hg htop hval halt in
/-- The torsion coefficients fall as the index grows. -/
theorem torsionValue_antitone {m n : ℕ} (h : m ≤ n) : torsionValue Δ n ≤ torsionValue Δ m :=
  Nat.le_induction le_rfl (fun _ _ ih => (torsionValue_step hg htop hval halt).1.trans ih) n h

include hg htop hval halt in
/-- The torsion coefficients are not negative. -/
theorem torsionValue_nonneg (n : ℤ) : 0 ≤ torsionValue Δ n := by
  have h : torsionValue Δ n = torsionValue Δ (n.natAbs : ℤ) := by simp [torsionValue]
  have := torsionValue_antitone hg htop hval halt (le_max_left n.natAbs g)
  rw [torsionValue_eq_zero hg (n := (max n.natAbs g : ℕ)) (by rw [Nat.abs_cast]; omega)] at this
  omega

include hg htop hval halt in
/-- The torsion coefficients are positive below the top degree. -/
theorem torsionValue_pos {n : ℤ} (hn : |n| < g) : 0 < torsionValue Δ n := by
  have h : torsionValue Δ n = torsionValue Δ (n.natAbs : ℤ) := by simp [torsionValue]
  rw [Int.abs_eq_natAbs] at hn
  have hmono := torsionValue_antitone hg htop hval halt (show n.natAbs ≤ g - 1 by omega)
  have hlast := torsionValue_sub (Δ := Δ) (n := ((g - 1 : ℕ) : ℤ)) (Int.natCast_nonneg _)
  rw [show ((g - 1 : ℕ) : ℤ) + 1 = g by omega, coeffTail_top hg htop,
    torsionValue_eq_zero hg (n := (g : ℤ)) (le_abs_self _)] at hlast
  omega

include hg htop hval halt in
/-- The torsion coefficients as an antitone sequence of natural numbers. -/
theorem antitone_toNat_torsionValue : Antitone fun n : ℕ => (torsionValue Δ n).toNat :=
  fun _ _ h => Int.toNat_le_toNat (torsionValue_antitone hg htop hval halt h)

include hg in
/-- The nonzero coefficients lie within the top degree. -/
theorem abs_le_of_coeff_ne_zero (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x) {x : ℤ}
    (hx : Δ.coeff x ≠ 0) : |x| ≤ g :=
  abs_le.2 ⟨neg_le.1 (hg.2 (show Δ.coeff (-x) ≠ 0 by rwa [hsym])), hg.2 hx⟩

include hg htop hval halt in
/-- The top degree is the first zero of the torsion coefficients. -/
theorem isLeast_torsionValue_eq_zero :
    IsLeast {n : ℕ | (torsionValue Δ n).toNat = 0} g := by
  refine ⟨by simp [torsionValue_eq_zero hg (n := (g : ℤ)) (le_abs_self _)], fun n hn => ?_⟩
  by_contra h
  have := torsionValue_pos hg htop hval halt (n := (n : ℤ)) (by simp; omega)
  simp only [Set.mem_ofPred_eq, Int.toNat_eq_zero] at hn
  omega

end Shape

section Periodic

variable {p : ℕ}

/-- The periodisation may be summed over any larger set. -/
theorem periodicTorsion_eq_sum {s : Finset ℤ}
    (hs : Icc (-(degreeBound Δ : ℤ)) (degreeBound Δ) ⊆ s) (i : ℤ) :
    periodicTorsion Δ p i = ∑ n ∈ s, if (p : ℤ) ∣ n - i then torsionValue Δ n else 0 :=
  sum_subset hs fun n _ hn => by
    rw [mem_Icc] at hn
    have hle : (degreeBound Δ : ℤ) ≤ |n| := by rw [Int.abs_eq_natAbs]; omega
    simp [torsionValue_eq_zero_of_le hle]

/-- The periodisation has period `p`. -/
theorem periodic_periodicTorsion : Function.Periodic (periodicTorsion Δ p) (p : ℤ) := fun i =>
  sum_congr rfl fun n _ => if_congr (by rw [← sub_sub, dvd_sub_self_right]) rfl rfl

/-- The periodisation is even. -/
theorem periodicTorsion_neg (i : ℤ) : periodicTorsion Δ p (-i) = periodicTorsion Δ p i :=
  sum_nbij' (fun n => -n) (fun n => -n) (fun n hn => by simp only [mem_Icc] at hn ⊢; omega)
    (fun n hn => by simp only [mem_Icc] at hn ⊢; omega) (fun n _ => neg_neg n)
    (fun n _ => neg_neg n) fun n _ => by
      rw [torsionValue_neg, show -n - i = -(n - -i) by ring]
      exact if_congr dvd_neg.symm rfl rfl

/-- The periodisation at a neighbouring class. -/
theorem periodicTorsion_add (i d : ℤ) (hd : |d| ≤ 1) :
    periodicTorsion Δ p (i + d) = ∑ n ∈ Icc (-(degreeBound Δ : ℤ) - 1) (degreeBound Δ + 1),
      if (p : ℤ) ∣ n - i then torsionValue Δ (n + d) else 0 := by
  rw [abs_le] at hd
  rw [periodicTorsion_eq_sum (s := Icc (-(degreeBound Δ : ℤ) - 1 + d) (degreeBound Δ + 1 + d))
    (Icc_subset_Icc (by omega) (by omega)), ← map_add_right_Icc, sum_map]
  exact sum_congr rfl fun n _ => by simp [add_sub_add_right_eq_sub]

/-- The second difference of the periodisation. -/
theorem periodicTorsion_second_difference (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x)
    (hone : (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1) (i : ℤ) :
    (∑ x ∈ Δ.coeff.support, if (p : ℤ) ∣ x - i then Δ.coeff x else 0) =
      (if (p : ℤ) ∣ i then 1 else 0) + periodicTorsion Δ p (i - 1) -
        2 * periodicTorsion Δ p i + periodicTorsion Δ p (i + 1) := by
  set B := Icc (-(degreeBound Δ : ℤ) - 1) (degreeBound Δ + 1)
  have e0 : periodicTorsion Δ p i =
      ∑ n ∈ B, if (p : ℤ) ∣ n - i then torsionValue Δ n else 0 :=
    periodicTorsion_eq_sum (Icc_subset_Icc (by omega) (by omega)) i
  have e1 := periodicTorsion_add (Δ := Δ) (p := p) i (-1) (by norm_num)
  have e2 := periodicTorsion_add (Δ := Δ) (p := p) i 1 (by norm_num)
  simp only [← sub_eq_add_neg] at e1
  have hi : (if (p : ℤ) ∣ i then (1 : ℤ) else 0) =
      ∑ n ∈ B, if (p : ℤ) ∣ n - i then (if n = 0 then 1 else 0) else 0 := by
    rw [sum_eq_single_of_mem (0 : ℤ) (mem_Icc.2 ⟨by omega, by omega⟩) fun n _ hn => by simp [hn]]
    simp
  have hc : (∑ x ∈ Δ.coeff.support, if (p : ℤ) ∣ x - i then Δ.coeff x else 0) =
      ∑ n ∈ B, if (p : ℤ) ∣ n - i then Δ.coeff n else 0 :=
    sum_subset (fun x hx => by
        have := natAbs_le_degreeBound hx
        rw [mem_Icc]
        omega) fun x _ hx => by simp [Finsupp.notMem_support_iff.1 hx]
  rw [hc, e0, e1, e2, hi, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h := torsionValue_second_difference hsym hone n
  split_ifs at h ⊢ <;> omega

/-- The torsion coefficients of a single degree add up to its square. -/
theorem sum_max_sub_abs {N : ℕ} (x : ℕ) (hx : x ≤ N) :
    ∑ n ∈ Icc (-(N : ℤ)) N, max ((x : ℤ) - |n|) 0 = (x : ℤ) ^ 2 := by
  induction x with
  | zero => exact sum_eq_zero fun n _ => max_eq_right (by simp)
  | succ x ih =>
    have e : ∀ n : ℤ, max (((x + 1 : ℕ) : ℤ) - |n|) 0 =
        max ((x : ℤ) - |n|) 0 + if -(x : ℤ) ≤ n ∧ n ≤ x then 1 else 0 := fun n => by
      simp only [← abs_le]
      split_ifs with h
      · rw [max_eq_left (by omega), max_eq_left (by omega)]; omega
      · rw [max_eq_right (by omega), max_eq_right (by omega)]; omega
    have hcard : ((Icc (-(N : ℤ)) N).filter fun n => -(x : ℤ) ≤ n ∧ n ≤ x) =
        Icc (-(x : ℤ)) x := by
      ext n
      simp only [mem_filter, mem_Icc]
      omega
    rw [sum_congr rfl fun n _ => e n, sum_add_distrib, ih (by omega), sum_boole, hcard,
      Int.card_Icc]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- The torsion coefficients add up to half of `Γ`, over a period after periodisation. -/
theorem sum_periodicTorsion [NeZero p] (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x)
    (hone : (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1) :
    (∑ i ∈ range p, (periodicTorsion Δ p i : ℚ)) = Casson.IsWalkerInvariant.gamma Δ / 2 := by
  have hclass : ∀ n : ℤ, (∑ i ∈ range p,
      if (p : ℤ) ∣ n - (i : ℤ) then torsionValue Δ n else 0) = torsionValue Δ n := fun n => by
    have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne p)
    have h0 := Int.emod_nonneg n hp
    have h1 := Int.emod_lt_of_pos n (lt_of_le_of_ne (Int.natCast_nonneg p) hp.symm)
    rw [sum_eq_single_of_mem (n % p).toNat (mem_range.2 (by omega)) fun j hj hne => if_neg fun hd =>
      hne ?_, if_pos (by rw [Int.toNat_of_nonneg h0]; exact Int.dvd_self_sub_emod)]
    have hj' := mem_range.1 hj
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg j) (by omega)] at this
    omega
  have hT : (∑ i ∈ range p, periodicTorsion Δ p i) =
      ∑ x ∈ Δ.coeff.support, if 0 ≤ x then x ^ 2 * Δ.coeff x else 0 := by
    simp only [periodicTorsion]
    rw [sum_comm, sum_congr rfl fun n _ => hclass n]
    unfold torsionValue
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_mul]
    have hb := natAbs_le_degreeBound hx
    split_ifs with h
    · lift x to ℕ using h
      rw [sum_max_sub_abs x (by simpa using hb)]
    · rw [sum_eq_zero fun n _ => max_eq_right (by have := abs_nonneg n; omega), zero_mul]
  have h2 : 2 * (∑ i ∈ range p, periodicTorsion Δ p i) =
      ∑ x ∈ Δ.coeff.support, x ^ 2 * Δ.coeff x := by
    rw [hT, two_mul]
    nth_rewrite 1 [← sum_support_neg hsym fun x a => if 0 ≤ x then x ^ 2 * a else 0]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [neg_sq]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · split_ifs <;> omega
  have h1 : (Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ)) = 0 := by
    have h := sum_support_neg hsym fun (x a : ℤ) => (a : ℚ) * (x : ℚ)
    push_cast [mul_neg, sum_neg_distrib] at h
    rw [Finsupp.sum]
    linarith
  have h0 : (Δ.coeff.sum fun _ c => (c : ℚ)) = 1 := by
    rw [Finsupp.sum, ← Int.cast_sum, hone, Int.cast_one]
  have h2' := congrArg (Int.cast : ℤ → ℚ) h2
  push_cast at h2'
  rw [Casson.IsWalkerInvariant.gamma, h0, h1, Finsupp.sum]
  simp only [zero_pow two_ne_zero, sub_zero, div_one]
  rw [sum_congr rfl fun (x : ℤ) _ => mul_comm ((Δ.coeff x : ℚ)) ((x : ℚ) ^ 2), ← h2']
  ring

section Zero

variable {g : ℕ} (hg : IsGreatest {x : ℤ | Δ.coeff x ≠ 0} g) (htop : Δ.coeff g = 1)
  (hval : ∀ x, Δ.coeff x = 0 ∨ Δ.coeff x = 1 ∨ Δ.coeff x = -1)
  (halt : ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
    (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0)

include hg htop hval halt in
/-- The periodisation is not negative. -/
theorem periodicTorsion_nonneg (i : ℤ) : 0 ≤ periodicTorsion Δ p i :=
  sum_nonneg fun n _ => by split_ifs <;> simp [torsionValue_nonneg hg htop hval halt]

include hg htop hval halt in
/-- The torsion coefficient is at most the periodisation. -/
theorem torsionValue_le_periodicTorsion (i : ℤ) : torsionValue Δ i ≤ periodicTorsion Δ p i := by
  rw [periodicTorsion_eq_sum (s := insert i (Icc (-(degreeBound Δ : ℤ)) (degreeBound Δ)))
    (subset_insert _ _)]
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun n => if (p : ℤ) ∣ n - i then torsionValue Δ n else 0)
    (fun n _ => by split_ifs <;> simp [torsionValue_nonneg hg htop hval halt])
    (mem_insert_self _ _))
  simp

include hg in
/-- If twice the degree is at most the period, the periodisation is the torsion coefficient. -/
theorem periodicTorsion_eq_torsionValue [NeZero p] (h : 2 * g ≤ p) {i : ℤ} (hi : 2 * |i| ≤ p) :
    periodicTorsion Δ p i = torsionValue Δ i := by
  rw [periodicTorsion_eq_sum (s := insert i (Icc (-(degreeBound Δ : ℤ)) (degreeBound Δ)))
    (subset_insert _ _), sum_eq_single_of_mem i (mem_insert_self _ _) fun n _ hne => ?_,
    if_pos (by simp)]
  split_ifs with hd
  · refine torsionValue_eq_zero hg ?_
    have hpn : (p : ℤ) ≤ |n - i| :=
        Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hne)) ((dvd_abs _ _).2 hd)
    have := abs_sub n i
    omega
  · rfl

end Zero

end Periodic

end FloerLinks.Greene
