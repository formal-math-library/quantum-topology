import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Links2.Seifert.FlatLabels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Labels of the flat connections of a Seifert manifold

An irreducible class of representations in `SU(2)` of the group of a Seifert fibration with three
exceptional fibres has two labels. Both contain the sign of the regular fibre. The proofs add the
rotation numbers of the exceptional fibres, `Gauge.SeifertLeadingTerm.classes`; the official labels,
`Published2.Seifert.flatLabels`, add those of the loops around them. For coprime `p k` and `q k` the
two kinds of labels correspond to each other: equal traces give a bijection.
-/

open Real Gauge.SeifertLeadingTerm

namespace Published2.Links.Seifert

open Published2.Seifert

/-- Equal traces, in integers. -/
theorem cos_eq_cos_iff_exists {p : ℕ} (hp : 0 < p) (a b : ℤ) :
    cos (π * a / p) = cos (π * b / p) ↔ ∃ t : ℤ, b = a + 2 * p * t ∨ b = -a + 2 * p * t := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Real.cos_eq_cos_iff]
  refine exists_congr fun t => or_congr ?_ ?_
  · rw [← @Int.cast_inj ℝ]
    push_cast
    constructor <;> intro h
    · field_simp at h
      linarith
    · rw [h]
      field_simp
      ring
  · rw [← @Int.cast_inj ℝ]
    push_cast
    constructor <;> intro h
    · field_simp at h
      linarith
    · rw [h]
      field_simp
      ring

/-- Every trace is that of exactly one angle between `0` and `π`. -/
theorem existsUnique_label {p : ℕ} (hp : 0 < p) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃! l : ℕ, (0 < l ∧ l < p) ∧ cos (π * a / p) = cos (π * (p - l : ℤ) / p) := by
  have h0 := Int.emod_nonneg a (b := 2 * p) (by omega)
  have h1 := Int.emod_lt_of_pos a (b := 2 * p) (by omega)
  have h2 := Int.emod_add_mul_ediv a (2 * p)
  have h3 : a % (2 * p) ≠ 0 := fun h => ha ⟨2 * (a / (2 * p)), by linarith⟩
  have h4 : a % (2 * p) ≠ p := fun h => ha ⟨1 + 2 * (a / (2 * p)), by linarith⟩
  have key : ∃ l : ℕ, (0 < l ∧ l < p) ∧ cos (π * a / p) = cos (π * (p - l : ℤ) / p) := by
    simp only [cos_eq_cos_iff_exists hp]
    rcases lt_or_ge (a % (2 * p)) p with h | h
    · refine ⟨(p - a % (2 * p)).toNat, by omega, -(a / (2 * p)), .inl ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      linarith
    · refine ⟨(a % (2 * p) - p).toNat, by omega, a / (2 * p) + 1, .inr ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      linarith
  obtain ⟨l, hl, hc⟩ := key
  refine ⟨l, ⟨hl, hc⟩, fun l' ⟨hl', hc'⟩ => ?_⟩
  obtain ⟨t, ht | ht⟩ := (cos_eq_cos_iff_exists hp _ _).1 (hc.symm.trans hc')
  · obtain rfl : t = 0 := by nlinarith
    omega
  · have h5 : 0 < 1 - t := by nlinarith
    nlinarith

/-- For coprime `p` and `q`, every trace with the parity of `m * q` is that of exactly one rotation
number between `0` and `p` with the parity of `m`. -/
theorem existsUnique_rotation {p m : ℕ} {q : ℤ} (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) (hm : m < 2)
    {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (he : Even (n - m * q)) :
    ∃! v : ℕ, (0 < v ∧ v < p ∧ v % 2 = m) ∧ cos (π * (v * q : ℤ) / p) = cos (π * n / p) := by
  have key : ∃ w : ℤ, Even (w - m) ∧ 2 * (p : ℤ) ∣ n - w * q := by
    obtain ⟨a, b, hab⟩ := hq
    have h : ∃ s : ℤ, Even (n * b + p * s - m) ∧ Even (n * a - s * q) := by
      by_cases hq2 : Even q
      · have hp2 : ¬ Even (p : ℤ) := fun h => by
          have := (h.mul_left a).add (hq2.mul_left b)
          rw [hab] at this
          exact absurd this (by decide)
        refine ⟨m - n * b, ?_, ?_⟩ <;>
          simp only [Int.even_add, Int.even_sub, Int.even_mul] at he ⊢ <;> tauto
      · refine ⟨n * a, ?_, ?_⟩
        · have h1 : Even ((n * b + p * (n * a) - m) * q) := by
            have h2 : (n * b + p * (n * a) - m) * q =
              n - m * q + (n * a * p) * (q - 1) := by linear_combination n * hab
            rw [h2]
            exact he.add (((Int.not_even_iff_odd.1 hq2).sub_odd odd_one).mul_left _)
          exact (Int.even_mul.1 h1).resolve_right hq2
        · simp only [Int.even_sub, Int.even_mul]
          tauto
    obtain ⟨s, hs, c, hc⟩ := h
    exact ⟨_, hs, c, by linear_combination p * hc - n * hab⟩
  obtain ⟨w, hw, c, hc⟩ := key
  have h0 := Int.emod_nonneg w (b := 2 * p) (by omega)
  have h1 := Int.emod_lt_of_pos w (b := 2 * p) (by omega)
  have h2 := Int.emod_add_mul_ediv w (2 * p)
  rw [mul_assoc] at h2
  have h3 : ¬ (p : ℤ) ∣ w := fun h => hn <| by
    rw [← sub_add_cancel n (w * q), hc]
    exact dvd_add ⟨2 * c, by ring⟩ (h.mul_right q)
  have h4 : w % (2 * p) ≠ 0 := fun h => h3 ⟨2 * (w / (2 * p)), by linarith⟩
  have h5 : w % (2 * p) ≠ p := fun h => h3 ⟨1 + 2 * (w / (2 * p)), by linarith⟩
  obtain ⟨e, he'⟩ := hw
  have key : ∃ v : ℕ, (0 < v ∧ v < p ∧ v % 2 = m) ∧
      cos (π * (v * q : ℤ) / p) = cos (π * n / p) := by
    simp only [cos_eq_cos_iff_exists hp]
    rcases lt_or_ge (w % (2 * p)) p with h | h
    · refine ⟨(w % (2 * p)).toNat, by omega, w / (2 * p) * q + c, .inl ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      linear_combination hc - q * h2
    · refine ⟨(2 * p - w % (2 * p)).toNat, by omega, w / (2 * p) * q + q + c, .inr ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      linear_combination hc - q * h2
  obtain ⟨v, hv, hcv⟩ := key
  refine ⟨v, ⟨hv, hcv⟩, fun v' ⟨hv', hcv'⟩ => ?_⟩
  obtain ⟨t, ht | ht⟩ := (cos_eq_cos_iff_exists hp _ _).1 (hcv.trans hcv'.symm)
  · obtain ⟨s, hs⟩ : (p : ℤ) ∣ v' - v := hq.dvd_of_dvd_mul_right ⟨2 * t, by linarith⟩
    obtain rfl : s = 0 := by nlinarith
    omega
  · obtain ⟨s, hs⟩ : (p : ℤ) ∣ v' + v := hq.dvd_of_dvd_mul_right ⟨2 * t, by linarith⟩
    obtain rfl : s = 1 := by nlinarith
    have hq2 : (2 : ℤ) ∣ q := ⟨t, by
      have : (p : ℤ) * (q - 2 * t) = 0 := by linear_combination ht - q * hs
      have := (mul_eq_zero.1 this).resolve_left (by omega)
      omega⟩
    have := hq.isUnit_of_dvd' (show (2 : ℤ) ∣ p by omega) hq2
    exact absurd this (by decide)

/-- The triangle inequalities for the complementary angles. -/
theorem sum_cos_sq_lt_iff_rat {u : Fin 3 → ℚ} (hu : ∀ k, 0 < u k ∧ u k < 1) :
    ∑ k, cos (2 * π * ((1 - u k) / 2)) ^ 2 < 1 + 2 * ∏ k, cos (2 * π * ((1 - u k) / 2)) ↔
      1 < ∑ k, u k ∧ ∑ k, u k < 3 ∧ ∀ k, |∑ j, u j - 2 * u k| < 1 := by
  have hr : ∀ k, 0 < (1 - (u k : ℝ)) / 2 ∧ (1 - (u k : ℝ)) / 2 < 1 / 2 := fun k => by
    have h1 : (0 : ℝ) < u k := by exact_mod_cast (hu k).1
    have h2 : (u k : ℝ) < 1 := by exact_mod_cast (hu k).2
    constructor <;> linarith
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  rw [Fin.sum_univ_three, Fin.prod_univ_three, triangle_iff (hr 0) (hr 1) (hr 2),
    Fin.forall_fin_succ, Fin.forall_fin_two, Fin.sum_univ_three]
  simp only [abs_lt, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨a, b, c, d⟩
    have a' : 1 < u 0 + u 1 + u 2 := by rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
    have b' : u 1 + u 2 < 1 + u 0 := by rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
    have c' : u 0 + u 2 < 1 + u 1 := by rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
    have d' : u 0 + u 1 < 1 + u 2 := by rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
    refine ⟨a', ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, -, ⟨-, b⟩, ⟨-, c⟩, -, d⟩
    rw [← Rat.cast_lt (K := ℝ)] at a b c d
    push_cast at a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The inequalities of the official labels are the condition on the traces. -/
theorem sum_cos_sq_lt_iff {p l : Fin 3 → ℕ} (h : ∀ k, 0 < l k ∧ l k < p k) :
    ∑ k, cos (π * (p k - l k) / p k) ^ 2 < 1 + 2 * ∏ k, cos (π * (p k - l k) / p k) ↔
      1 < ∑ k, (l k / p k : ℚ) ∧ ∑ k, (l k / p k : ℚ) < 3 ∧
        ∀ k, |∑ j, (l j / p j : ℚ) - 2 * (l k / p k)| < 1 := by
  have hc : ∀ k, cos (π * (p k - l k) / p k) = cos (2 * π * ((1 - ((l k / p k : ℚ) : ℝ)) / 2)) :=
    fun k => by
      have h2 : (p k : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (h k).2).ne'
      congr 1
      push_cast
      field_simp
  simp only [hc]
  refine sum_cos_sq_lt_iff_rat (u := fun k => l k / p k) fun k => ?_
  have h1 : (0 : ℚ) < l k := by exact_mod_cast (h k).1
  have h2 : (l k : ℚ) < p k := by exact_mod_cast (h k).2
  exact ⟨div_pos h1 (h1.trans h2), (div_lt_one (h1.trans h2)).2 h2⟩

/-- A class of the proofs and an official label describe the same representations: they agree in
the sign of the regular fibre and in the traces of the loops around the exceptional fibres. -/
def SameTraces (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (d : ℕ × (Fin 3 → ℕ)) (c : Fin 2 × (Fin 3 → ℕ)) :
    Prop :=
  d.1 = c.1 ∧ ∀ k, halfTrace p q d.2 k = cos (π * (p k - c.2 k) / p k)

/-- Equal traces have equal parities. -/
theorem even_sub_of_cos_eq {p v m : ℕ} {q n : ℤ} (hp : 0 < p) (hv : v % 2 = m)
    (h : cos (π * (v * q : ℤ) / p) = cos (π * n / p)) : Even (n - m * q) := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (v : ℤ) = m + 2 * s := ⟨v / 2, by omega⟩
  obtain ⟨t, rfl | rfl⟩ := (cos_eq_cos_iff_exists hp _ _).1 h
  · exact ⟨s * q + p * t, by rw [hs]; ring⟩
  · exact ⟨-(m + s) * q + p * t, by rw [hs]; ring⟩

variable {p : Fin 3 → ℕ} {q : Fin 3 → ℤ}

/-- Equal traces, for a single fibre. -/
theorem halfTrace_eq_iff {v l : Fin 3 → ℕ} (k : Fin 3) :
    halfTrace p q v k = cos (π * (p k - l k) / p k) ↔
      cos (π * (v k * q k : ℤ) / p k) = cos (π * (p k - l k : ℤ) / p k) := by
  rw [halfTrace, mul_assoc]
  push_cast
  rfl

theorem lt_of_mem_flatLabels {c : Fin 2 × (Fin 3 → ℕ)} (hc : c ∈ flatLabels p q) (k : Fin 3) :
    0 < c.2 k ∧ c.2 k < p k := by
  simpa using Fintype.mem_piFinset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).2 k

/-- With the same traces, the conditions of the two kinds of labels agree. -/
theorem mem_classes_iff_mem_flatLabels {d : ℕ × (Fin 3 → ℕ)} {c : Fin 2 × (Fin 3 → ℕ)}
    (h : SameTraces p q d c) (hd : ∀ k, 0 < d.2 k ∧ d.2 k < p k ∧ d.2 k % 2 = d.1)
    (hc : ∀ k, 0 < c.2 k ∧ c.2 k < p k) : d ∈ classes p q ↔ c ∈ flatLabels p q := by
  have hm : d.1 ≤ 1 := by have := h.1; omega
  have he : ∀ k, Even (p k - c.2 k - c.1 * q k : ℤ) := fun k => by
    have := even_sub_of_cos_eq (Nat.zero_lt_of_lt (hc k).2) (hd k).2.2
      ((halfTrace_eq_iff k).1 (h.2 k))
    rwa [h.1] at this
  rw [mem_classes, flatLabels, Finset.mem_filter, ← sum_cos_sq_lt_iff hc]
  simp only [h.2]
  simp [hm, hd, he, hc]

/-- **Labels.** Let `p k` and `q k` be coprime. Every class of the proofs has the traces of exactly
one official label. -/
theorem existsUnique_mem_flatLabels (hpq : ∀ k, IsCoprime (p k : ℤ) (q k)) {d : ℕ × (Fin 3 → ℕ)}
    (hd : d ∈ classes p q) : ∃! c, c ∈ flatLabels p q ∧ SameTraces p q d c := by
  obtain ⟨hm, hd', -⟩ := mem_classes.1 hd
  have key := fun k => existsUnique_label (p := p k) (a := d.2 k * q k) (by have := hd' k; omega)
    fun h => by
      have := Int.le_of_dvd (by have := hd' k; omega) ((hpq k).dvd_of_dvd_mul_right h)
      have := hd' k
      omega
  choose l hl hl' using key
  have hs : SameTraces p q d (⟨d.1, by omega⟩, l) :=
    ⟨rfl, fun k => (halfTrace_eq_iff k).2 (hl k).2⟩
  refine ⟨_, ⟨(mem_classes_iff_mem_flatLabels hs hd' fun k => (hl k).1).1 hd, hs⟩, ?_⟩
  rintro ⟨m, l'⟩ ⟨hc, hc'⟩
  exact Prod.ext (Fin.ext hc'.1.symm) (funext fun k =>
    hl' k _ ⟨lt_of_mem_flatLabels hc k, (halfTrace_eq_iff k).1 (hc'.2 k)⟩)

/-- Every official label has the traces of exactly one class of the proofs. -/
theorem existsUnique_mem_classes (hpq : ∀ k, IsCoprime (p k : ℤ) (q k)) {c : Fin 2 × (Fin 3 → ℕ)}
    (hc : c ∈ flatLabels p q) : ∃! d, d ∈ classes p q ∧ SameTraces p q d c := by
  have hc1 := lt_of_mem_flatLabels hc
  have key := fun k => existsUnique_rotation (p := p k) (m := c.1) (n := p k - c.2 k)
    (by have := hc1 k; omega) (hpq k) c.1.2 (fun h => by
      have := Int.le_of_dvd (by have := hc1 k; omega) h
      have := hc1 k
      omega) ((Finset.mem_filter.1 hc).2.1 k)
  choose v hv hv' using key
  have hs : SameTraces p q (c.1, v) c := ⟨rfl, fun k => (halfTrace_eq_iff k).2 (hv k).2⟩
  refine ⟨_, ⟨(mem_classes_iff_mem_flatLabels hs (fun k => (hv k).1) hc1).2 hc, hs⟩, ?_⟩
  rintro ⟨m, v'⟩ ⟨hd, hd'⟩
  obtain ⟨-, hd1, -⟩ := mem_classes.1 hd
  obtain rfl : m = c.1 := hd'.1
  exact Prod.ext rfl (funext fun k => hv' k _ ⟨hd1 k, (halfTrace_eq_iff k).1 (hd'.2 k)⟩)

end Published2.Links.Seifert
