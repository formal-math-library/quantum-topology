/-
Spheres with three exceptional fibres, decided at corners.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CoherentSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.FareyCorners

/-!
# Spheres with three exceptional fibres, decided at corners

The slopes of a Seifert fibration of a closed manifold over the sphere with three exceptional fibres
form a triple of rational numbers.  A property of such triples that is inherited by smaller triples
of positive sum is decided by its values at a few of them: those of two Farey neighbours, where it
fails, and those near a fraction in lowest terms, where it holds.

## Main results

* `FurtherProofs.GraphManifold.exists_lt_corner`: three numbers below a corner.
* `FurtherProofs.GraphManifold.iff_isCoherent_of_corners`: the property is coherence.
-/

open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-- **Three numbers below a corner.**  Let `c` be the smallest of three numbers in the unit interval
and let the integral parts of `n a`, `n b`, `n c` have a sum of at most `n - 2` for some `n`.  Then
for some fraction `x / m` in lowest terms `a < x / m`, `b < 1 - x / m` and `c < 1 / m`. -/
theorem exists_lt_corner {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) (ha : a < 1)
    (h : ∃ n : ℕ, 0 < n ∧ ⌊n * a⌋ + ⌊n * b⌋ + ⌊n * c⌋ ≤ (n : ℤ) - 2) :
    ∃ x m : ℕ, x.Coprime m ∧ m * a < x ∧ m * b < m - x ∧ m * c < 1 := by
  by_contra! h0
  obtain ⟨x, m, x', m', hx, hx', he, hxa, hxb, hmc⟩ :=
    exists_farey_corner_of_forall_le hc hca hcb ha fun n y hnc hy => by
      by_contra! hb
      have hy0 : 0 < y := Nat.cast_pos.1 ((mul_nonneg n.cast_nonneg (hc.le.trans hca)).trans_lt hy)
      obtain ⟨g, y, n, hg, hco, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left n hy0)
      have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg
      have hg0 : (0 : ℝ) < g := Nat.cast_pos.2 hg
      push_cast at hnc hy hb
      have h1 := h0 y n hco (lt_of_mul_lt_mul_right (by linarith) hg0.le)
        (lt_of_mul_lt_mul_right (by linarith) hg0.le)
      nlinarith
  obtain ⟨n, hn, h⟩ := h
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm : 2 ≤ m := by nlinarith
  have hm' : 2 ≤ m' := by nlinarith
  have key {k : ℤ} {l : ℕ} {d : ℝ} (hl : 2 ≤ l) (hk : k ≤ l * d) : k * n < l * (⌊n * d⌋ + 1) := by
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (two_pos.trans_le hl)
    rw [← @Int.cast_lt ℝ]
    push_cast
    calc (k * n : ℝ) ≤ l * (n * d) := by nlinarith
      _ < _ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) hl0
  have h1 := key (k := x) hm hxa
  have h2 := key (k := m' - x') hm' (by push_cast; exact hxb)
  have hC : 0 ≤ ⌊n * c⌋ := Int.floor_nonneg.2 (by positivity)
  have h3 : (m + m') * (⌊n * c⌋ + 1) ≤ (n : ℤ) := by
    zify at hm hm' he
    calc (m + m') * (⌊n * c⌋ + 1) ≤ m + m' + m * m' * ⌊n * c⌋ := by
          nlinarith [mul_nonneg (show 0 ≤ ((m - 1) * (m' - 1) - 1 : ℤ) by nlinarith) hC]
      _ ≤ m + m' + m * m' * (n - 2 - ⌊n * a⌋ - ⌊n * b⌋) := by gcongr; omega
      _ ≤ m * (x' * n) - m' * (x * n) := by
          nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h1) (by omega : (0 : ℤ) ≤ m'),
            mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h2) (by omega : (0 : ℤ) ≤ m)]
      _ = n := by linear_combination n * he
  have h4 := Int.lt_floor_add_one (n * c)
  have h5 : ((m + m') * (⌊n * c⌋ + 1) : ℝ) ≤ n := by exact_mod_cast h3
  have h6 : (0 : ℝ) ≤ ⌊n * c⌋ := Int.cast_nonneg hC
  nlinarith

/-- The fractions `x / p` with `y p = x m + 1` come as close to `y / m` as one likes. -/
theorem exists_mul_eq_mul_add_one {y m : ℕ} (hm : 0 < m) (h : y.Coprime m) {u : ℚ} (hu0 : 0 ≤ u)
    (hu : m * u < y) : ∃ x p : ℕ, 2 ≤ p ∧ y * p = x * m + 1 ∧ u ≤ x / p := by
  have hy : 0 < y := Nat.cast_pos.1 ((mul_nonneg m.cast_nonneg hu0).trans_lt hu)
  obtain ⟨q, -, hq⟩ := Nat.exists_mul_mod_eq_of_coprime 1 h hm.ne'
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - m * u))
  have hp : k + 2 ≤ q + (k + 2) * m := by nlinarith
  have hp0 : 0 < y * (q + (k + 2) * m) := Nat.mul_pos hy (by omega)
  obtain ⟨x, hx⟩ := (Nat.modEq_iff_dvd' hp0).1 <| by
    rw [mul_add, ← mul_assoc]
    exact hq.symm.trans (Nat.add_mul_mod_self_right _ _ _).symm
  have hx : y * (q + (k + 2) * m) = x * m + 1 := by linarith [Nat.sub_add_cancel hp0]
  refine ⟨x, _, by omega, hx, ?_⟩
  generalize q + (k + 2) * m = p at *
  have hp : (k + 2 : ℚ) ≤ p := by exact_mod_cast hp
  have hx : (y * p : ℚ) = x * m + 1 := by exact_mod_cast hx
  rw [div_lt_iff₀ (sub_pos.2 hu)] at hk
  rw [le_div_iff₀ (by linarith [k.cast_nonneg (α := ℚ)])]
  exact le_of_mul_le_mul_right (by nlinarith) (Nat.cast_pos.2 hm)

/-- A triple is brought to a normal form by a permutation and by integers with sum zero. -/
theorem exists_normalForm (t : Fin 3 → ℚ) : ∃ r u s : ℚ, 0 ≤ r ∧ r ≤ u ∧ u < 1 ∧ r ≤ Int.fract s ∧
    r + u + s = ∑ j, t j ∧ ∀ Q : (Fin 3 → ℚ) → Prop,
      (∀ t (e : Equiv.Perm (Fin 3)), Q t → Q (t ∘ e)) →
      (∀ t (n : Fin 3 → ℤ), ∑ j, n j = 0 → Q t → Q fun j => t j + n j) → (Q t ↔ Q ![r, u, s]) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun j => Int.fract (t j))
    Finset.univ_nonempty
  let e := Equiv.swap 0 k
  let n : Fin 3 → ℤ := ![-⌊t (e 0)⌋, -⌊t (e 1)⌋, ⌊t (e 0)⌋ + ⌊t (e 1)⌋]
  have hn : ∑ j, n j = 0 := by
    simp only [n, Fin.sum_univ_three, Matrix.cons_val]
    ring
  have he : ![Int.fract (t (e 0)), Int.fract (t (e 1)), t (e 2) + (⌊t (e 0)⌋ + ⌊t (e 1)⌋ : ℤ)] =
      fun j => t (e j) + n j := by
    ext j
    fin_cases j <;> simp [n, Int.fract, sub_eq_add_neg]
  have h0 : e 0 = k := Equiv.swap_apply_left 0 k
  have hk' j : Int.fract (t (e 0)) ≤ Int.fract (t (e j)) := h0 ▸ hk _ (Finset.mem_univ _)
  refine ⟨_, _, t (e 2) + (⌊t (e 0)⌋ + ⌊t (e 1)⌋ : ℤ), Int.fract_nonneg _, hk' 1,
    Int.fract_lt_one _, by simpa only [Int.fract_add_intCast] using hk' 2, ?_, fun Q h1 h2 => ?_⟩
  · rw [← Equiv.sum_comp e t, Fin.sum_univ_three]
    push_cast
    simp only [Int.fract]
    ring
  · rw [he]
    refine ⟨fun h => h2 _ n hn (h1 t e h), fun h => ?_⟩
    have h3 := h1 _ e.symm (h2 _ (-n) (by simp [hn]) h)
    simpa [Function.comp_def] using h3

/-- The property is decided by the corners for triples in the normal form. -/
theorem iff_exists_floor_le_of_corners {P : (Fin 3 → ℚ) → Prop}
    (hlens : ∀ t, ∑ j, t j ≠ 0 → (t 0).den = 1 → ¬ P t)
    (hmono : ∀ t t', 0 < ∑ j, t j → t ≤ t' → P t' → P t)
    (hcorner : ∀ x m x' m' : ℕ, 0 < x → x' < m' → x' * m = x * m' + 1 →
      ¬ P ![1 / (m + m'), x / m, -(x' / m')])
    (hcable : ∀ x p y m : ℕ, 0 < m → 2 ≤ p → y * p = x * m + 1 → ∀ r s : ℚ, r < 1 / m →
      s < -(y / m) → 0 < r + x / p + s → P ![r, x / p, s])
    {r u s : ℚ} (h0 : 0 ≤ r) (hru : r ≤ u) (hu : u < 1) (hrs : r ≤ Int.fract s)
    (hpos : 0 < r + u + s) :
    P ![r, u, s] ↔ ∃ n : ℕ, 0 < n ∧ ⌊n * r⌋ + ⌊n * u⌋ + ⌊n * s⌋ ≤ -2 := by
  have hP : ∀ y m : ℕ, 0 < m → y.Coprime m → m * u < y → s < -(y / m) → r < 1 / m →
      P ![r, u, s] := fun y m hm hy huy hs hr => by
    obtain ⟨x, p, hp, he, hx⟩ := exists_mul_eq_mul_add_one hm hy (h0.trans hru) huy
    refine hmono _ _ (by simpa [Fin.sum_univ_three] using hpos) (fun j => ?_)
      (hcable x p y m hm hp he r s hr hs (by linarith))
    fin_cases j <;> simp [hx]
  rcases lt_or_ge 0 (u + s) with hus | hus
  · refine iff_of_false (fun h => hlens ![0, u, s] ?_ rfl (hmono _ _ ?_ (fun j => ?_) h)) ?_
    · simpa [Fin.sum_univ_three] using hus.ne'
    · simpa [Fin.sum_univ_three] using hus
    · fin_cases j <;> simp [h0]
    · rintro ⟨n, hn, h⟩
      have h1 : 0 ≤ ⌊n * r⌋ := Int.floor_nonneg.2 (by positivity)
      have h2 := Int.lt_floor_add_one (n * u)
      have h3 := Int.lt_floor_add_one (n * s)
      have h4 : (⌊n * u⌋ + ⌊n * s⌋ : ℚ) ≤ -2 := by exact_mod_cast (by omega)
      have h5 : 0 < n * (u + s) := mul_pos (Nat.cast_pos.2 hn) hus
      linarith
  have hr0 : 0 < r := by linarith
  rcases lt_or_ge s (-1) with hs1 | hs1
  · refine iff_of_true (hP 1 1 one_pos (by simp) (by simpa using hu) (by simpa using hs1)
      (by simpa using hru.trans_lt hu)) ⟨1, one_pos, ?_⟩
    have h1 : ⌊r⌋ < 1 := Int.floor_lt.2 (by simpa using hru.trans_lt hu)
    have h2 : ⌊u⌋ < 1 := Int.floor_lt.2 (by simpa using hu)
    have h3 : ⌊s⌋ < -1 := Int.floor_lt.2 (by simpa using hs1)
    simp only [Nat.cast_one, one_mul]
    omega
  rw [show Int.fract s = s + 1 from Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by simp⟩]
    at hrs
  have hfl (n : ℕ) : ⌊(n * u : ℝ)⌋ + ⌊(n * (s + 1 : ℚ) : ℝ)⌋ + ⌊(n * r : ℝ)⌋ =
      ⌊n * r⌋ + ⌊n * u⌋ + ⌊n * s⌋ + n := by
    have h1 : ⌊n * (s + 1)⌋ = ⌊n * s⌋ + n := by rw [mul_add, mul_one, Int.floor_add_natCast]
    have h2 (q : ℚ) : ⌊(n * q : ℝ)⌋ = ⌊n * q⌋ := by exact_mod_cast Rat.floor_cast (n * q)
    rw [h2, h2, h2, h1]
    ring
  have hr : (0 : ℝ) < r := Rat.cast_pos.2 hr0
  have hru : (r : ℝ) ≤ u := Rat.cast_le.2 hru
  have hrs : (r : ℝ) ≤ (s + 1 : ℚ) := Rat.cast_le.2 hrs
  have hu : (u : ℝ) < 1 := by exact_mod_cast hu
  by_cases h : ∃ n : ℕ, 0 < n ∧ ⌊n * r⌋ + ⌊n * u⌋ + ⌊n * s⌋ ≤ -2
  · obtain ⟨y, m, hy, h1, h2, h3⟩ := exists_lt_corner hr hru hrs hu
      (h.imp fun n hn => ⟨hn.1, by rw [hfl]; linarith [hn.2]⟩)
    have hm : 0 < m := by
      rcases m.eq_zero_or_pos with rfl | hm
      · simp at h2
        linarith [y.cast_nonneg (α := ℝ)]
      · exact hm
    have hm0 : (0 : ℚ) < m := Nat.cast_pos.2 hm
    refine iff_of_true (hP y m hm hy (by exact_mod_cast h1) ?_ ?_) h
    · rw [← neg_div, lt_div_iff₀ hm0]
      have h2 : m * (s + 1) < m - y := by exact_mod_cast h2
      linarith
    · rw [lt_div_iff₀' hm0]
      exact_mod_cast h3
  · push Not at h
    obtain ⟨x, m, x', m', hx, hx', he, h1, h2, h3⟩ := exists_farey_corner hr hru hrs hu
      fun n hn => by rw [hfl]; linarith [h n hn]
    have hm : 2 ≤ m := by nlinarith
    have hm' : 2 ≤ m' := by nlinarith
    have hm0 : (0 : ℚ) < m := Nat.cast_pos.2 (by omega)
    have hm0' : (0 : ℚ) < m' := Nat.cast_pos.2 (by omega)
    refine iff_of_false (fun hP => hcorner x m x' m' hx hx' he (hmono _ _ ?_ (fun j => ?_) hP)) ?_
    · have hmm : m + m' < m * m' := by
        by_contra! hle
        obtain rfl : m = 2 := by nlinarith
        obtain rfl : m' = 2 := by nlinarith
        omega
      have he : (x' * m : ℚ) = x * m' + 1 := by exact_mod_cast he
      have hmm : (m + m' : ℚ) < m * m' := by exact_mod_cast hmm
      calc (0 : ℚ) < 1 / (m + m') - 1 / (m * m') :=
            sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) hmm)
        _ = 1 / (m + m') + x / m + -(x' / m') := by
            field_simp
            linear_combination (m + m') * he
        _ = _ := by simp [Fin.sum_univ_three]
    · have h1 : x ≤ m * u := by exact_mod_cast h1
      have h2 : m' - x' ≤ m' * (s + 1) := by exact_mod_cast h2
      have h3 : 1 ≤ (m + m') * r := by exact_mod_cast h3
      fin_cases j
      · exact (div_le_iff₀' (by positivity)).2 h3
      · exact (div_le_iff₀' hm0).2 h1
      · show -(x' / m' : ℚ) ≤ s
        rw [← neg_div, div_le_iff₀' hm0']
        linarith
    · push Not
      exact h

/-- **The spheres with three exceptional fibres that are no L-spaces**, as a property `P` of triples
of slopes: it is decided by the surgeries on torus knots and on cables of the trefoil. -/
theorem iff_isCoherent_of_corners {P : (Fin 3 → ℚ) → Prop}
    (hperm : ∀ t (e : Equiv.Perm (Fin 3)), P t → P (t ∘ e))
    (hshift : ∀ t (n : Fin 3 → ℤ), ∑ j, n j = 0 → P t → P fun j => t j + n j)
    (hneg : ∀ t, P t → P (-t)) (hzero : ∀ t, ∑ j, t j = 0 → P t)
    (hlens : ∀ t, ∑ j, t j ≠ 0 → (t 0).den = 1 → ¬ P t)
    (hmono : ∀ t t', 0 < ∑ j, t j → t ≤ t' → P t' → P t)
    (hcorner : ∀ x m x' m' : ℕ, 0 < x → x' < m' → x' * m = x * m' + 1 →
      ¬ P ![1 / (m + m'), x / m, -(x' / m')])
    (hcable : ∀ x p y m : ℕ, 0 < m → 2 ≤ p → y * p = x * m + 1 → ∀ r s : ℚ, r < 1 / m →
      s < -(y / m) → 0 < r + x / p + s → P ![r, x / p, s])
    (t : Fin 3 → ℚ) :
    P t ↔ IsCoherent Set.univ fun j => ((t j : ℝ) : OnePoint ℝ) := by
  have main : ∀ t : Fin 3 → ℚ, 0 < ∑ j, t j →
      (P t ↔ HasUnitBound Set.univ fun j => (t j : ℝ)) := fun t ht => by
    obtain ⟨r, u, s, h0, hru, hu, hrs, hsum, hinv⟩ := exists_normalForm t
    rw [hinv P hperm hshift,
      hinv (fun t => HasUnitBound Set.univ fun j => (t j : ℝ)) (fun t e h => h.comp_perm e)
        (fun t n hn h => by push_cast; exact h.add_intCast hn),
      iff_exists_floor_le_of_corners hlens hmono hcorner hcable h0 hru hu hrs (hsum ▸ ht),
      hasUnitBound_univ_iff]
    simp only [Fin.sum_univ_three]
    exact_mod_cast Iff.rfl
  have hsum (t : Fin 3 → ℚ) : ∑ j, (t j : ℝ) = (∑ j, t j : ℚ) := by push_cast; rfl
  rw [isCoherent_coe_iff, hsum, Rat.cast_pos, Rat.cast_lt_zero]
  rcases lt_trichotomy (∑ j, t j) 0 with h | h | h
  · rw [show P t ↔ P (-t) from ⟨hneg t, fun h => neg_neg t ▸ hneg _ h⟩,
      main (-t) (by simpa using h)]
    simp [h, h.not_gt, Pi.neg_def]
  · simp [h, hzero t h]
  · simp [h, h.not_gt, main t h]

end FurtherProofs.GraphManifold
