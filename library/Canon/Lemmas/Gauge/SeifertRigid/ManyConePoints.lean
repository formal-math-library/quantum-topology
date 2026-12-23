/-
Representations of star-shaped relations in the unit quaternions.
-/
import Canon.Lemmas.Gauge.SeifertRigid.UnitQuaternion
import Mathlib.Topology.Order.Basic

/-!
# Four or more cone points

For pairs `(q, p)` of coprime integers with `2 ≤ q`, at least four of them, and any integer `b`,
there are unit quaternions `X` with `X ^ q = (-1) ^ p` and product `(-1) ^ b` for which the real
part of the product of the first two takes infinitely many values.  These are the
representations in `SU(2)` of the group of a Seifert manifold over the sphere which send the
fibre to `-1`: with four or more exceptional fibres they form infinitely many conjugacy classes.

## Main results

* `Quaternion.exists_cos_admissible`: for coprime `q ≥ 2` and `p` there is a cosine of absolute
  value at most `√2 / 2` which forces `X ^ q = (-1) ^ p`.
* `Quaternion.exists_forall₂_prod_eq`: the spherical polygon with sides of cosines at most
  `√2 / 2` in absolute value.
* `Quaternion.infinite_re_mul_of_four_le`: the infinitely many values.
-/

open Quaternion Real Filter Topology

noncomputable section

namespace Quaternion

/-- For coprime integers `q ≥ 2` and `p` there is a number `c` with `c² ≤ 1/2` such that the unit
quaternions with real part `c` have power `q` equal to `(-1) ^ p`; when `c² = 1/2` the same holds
for `-c`. -/
theorem exists_cos_admissible {q : ℕ} {p : ℤ} (hq : 2 ≤ q) (hpq : IsCoprime p q) :
    ∃ c : ℝ, c ^ 2 ≤ 1 / 2 ∧
      (∀ X : ℍ[ℝ], normSq X = 1 → X.re = c → X ^ q = (-1) ^ p) ∧
      (c ^ 2 < 1 / 2 ∨ ∀ X : ℍ[ℝ], normSq X = 1 → X.re = -c → X ^ q = (-1) ^ p) := by
  have key : ∀ k : ℕ, (Even k ↔ Even p) → ∀ X : ℍ[ℝ], normSq X = 1 → X.re = cos (k * π / q) →
      X ^ q = (-1) ^ p := by
    intro k hk X hX hre
    rw [pow_eq_neg_one_pow_of_re_eq_cos hX (by omega) hre]
    rcases Int.even_or_odd p with hp | hp
    · rw [hp.neg_one_zpow, (hk.2 hp).neg_one_pow]
    · rw [hp.neg_one_zpow, Odd.neg_one_pow ?_]
      exact Nat.not_even_iff_odd.1 fun h => Int.not_even_iff_odd.2 hp (hk.1 h)
  have strict : ∀ k : ℕ, q < 4 * k → 4 * k < 3 * q → (cos (k * π / q)) ^ 2 < 1 / 2 := by
    intro k h1 h2
    have h1' : (q : ℝ) < 4 * k := by exact_mod_cast h1
    have h2' : 4 * (k : ℝ) < 3 * q := by exact_mod_cast h2
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlo : π / 2 < 2 * (k * π / q) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ two_pos hq0]
      nlinarith [pi_pos]
    have hhi : 2 * (k * π / q) < π + π / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hq0]
      nlinarith [pi_pos]
    have h : cos (2 * (k * π / q)) < 0 := cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith)
    rw [cos_two_mul] at h
    linarith
  by_cases h4 : q = 4
  · subst h4
    have hp : ¬ Even p := by
      intro h
      have : IsUnit (2 : ℤ) := hpq.isUnit_of_dvd' h.two_dvd ⟨2, by norm_num⟩
      exact absurd (Int.isUnit_iff.1 this) (by norm_num)
    have h1 : Even 1 ↔ Even p := iff_of_false (by decide) hp
    have h3 : Even 3 ↔ Even p := iff_of_false (by decide) hp
    refine ⟨cos ((1 : ℕ) * π / (4 : ℕ)), ?_, key 1 h1, Or.inr fun X hX hre => key 3 h3 X hX ?_⟩
    · rw [Nat.cast_one, one_mul, Nat.cast_ofNat, cos_pi_div_four, div_pow,
        sq_sqrt (by norm_num)]
      norm_num
    · rw [hre, ← cos_pi_sub]
      congr 1
      push_cast
      ring
  · obtain ⟨k, hk, h1, h2⟩ : ∃ k : ℕ, (Even k ↔ Even p) ∧ q < 4 * k ∧ 4 * k < 3 * q := by
      by_cases h2' : q = 2
      · refine ⟨1, iff_of_false (by decide) fun h => ?_, by omega, by omega⟩
        subst h2'
        have : IsUnit (2 : ℤ) := hpq.isUnit_of_dvd' h.two_dvd dvd_rfl
        exact absurd (Int.isUnit_iff.1 this) (by norm_num)
      · by_cases h : (Even (q / 2) ↔ Even p)
        · exact ⟨q / 2, h, by omega, by omega⟩
        · refine ⟨q / 2 + 1, ?_, by omega, by omega⟩
          rw [Nat.even_add_one]
          tauto
    exact ⟨cos (k * π / q), (strict k h1 h2).le, key k hk, Or.inl (strict k h1 h2)⟩

/-- A spherical polygon: for at least two numbers of square at most `1/2`, every unit quaternion
with real part `0`, and for at least three every unit quaternion with real part of square at most
`1/2`, is a product of unit quaternions with these real parts. -/
theorem exists_forall₂_prod_eq (L : List ℝ) (hL : ∀ c ∈ L, c ^ 2 ≤ 1 / 2) (h2 : 2 ≤ L.length)
    {P : ℍ[ℝ]} (hP : normSq P = 1) (hre : P.re = 0 ∨ (3 ≤ L.length ∧ P.re ^ 2 ≤ 1 / 2)) :
    ∃ Xs : List ℍ[ℝ],
      List.Forall₂ (fun X c => normSq X = 1 ∧ X.re = c) Xs L ∧ Xs.prod = P := by
  induction L generalizing P with
  | nil => simp at h2
  | cons a L ih =>
    rw [List.forall_mem_cons] at hL
    rcases L with _ | ⟨b, _ | ⟨c, L⟩⟩
    · simp at h2
    · have hre0 : P.re = 0 := hre.resolve_right fun h => by simp at h
      have hb := hL.2 b (by simp)
      obtain ⟨X, Y, hX, hXa, hY, hYb, rfl⟩ := exists_mul_eq_of_re hP
        (a := a) (b := b) (by linarith) (by rw [hre0]; linarith)
      exact ⟨[X, Y], .cons ⟨hX, hXa⟩ (.cons ⟨hY, hYb⟩ .nil), by simp⟩
    · have hPsq : P.re ^ 2 ≤ 1 / 2 := by
        rcases hre with h | h
        · rw [h]; norm_num
        · exact h.2
      obtain ⟨X, Y, hX, hXa, hY, hYb, rfl⟩ := exists_mul_eq_of_re hP
        (a := a) (b := 0) (by linarith) (by linarith [hL.1])
      obtain ⟨Xs, hXs, hprod⟩ := ih hL.2 (by simp) hY (Or.inl hYb)
      exact ⟨X :: Xs, .cons ⟨hX, hXa⟩ hXs, by simp [hprod]⟩

/-- The triangle inequality for a small third cosine `s u`. -/
private theorem eventually_triangle {a b u : ℝ} (ha : a ^ 2 ≤ 1 / 2) (hb : b ^ 2 ≤ 1 / 2)
    (h : a ^ 2 + b ^ 2 < 1 ∨ 0 < u * (a * b)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), a ^ 2 + b ^ 2 + (s * u) ^ 2 ≤ 1 + 2 * a * b * (s * u) := by
  rcases h with h | h
  · have hc : Tendsto (fun s : ℝ => a ^ 2 + b ^ 2 + (s * u) ^ 2 - 2 * a * b * (s * u))
        (𝓝 0) (𝓝 (a ^ 2 + b ^ 2)) := by
      have := Continuous.tendsto
        (f := fun s : ℝ => a ^ 2 + b ^ 2 + (s * u) ^ 2 - 2 * a * b * (s * u)) (by fun_prop) 0
      simpa using this
    filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt_const h)] with s hs
    linarith
  · have hc : Tendsto (fun s : ℝ => s * u ^ 2) (𝓝 0) (𝓝 0) := by
      have := Continuous.tendsto (f := fun s : ℝ => s * u ^ 2) (by fun_prop) 0
      simpa using this
    filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt_const h), self_mem_nhdsWithin]
      with s hs (hs0 : 0 < s)
    nlinarith [mul_lt_mul_of_pos_left hs hs0, mul_pos hs0 h]

/-- Two numbers of square at most `1/2` whose squares sum to at least `1` have non-zero
product. -/
private theorem mul_ne_zero_of_one_le {a b : ℝ} (ha : a ^ 2 ≤ 1 / 2) (hb : b ^ 2 ≤ 1 / 2)
    (h : ¬ a ^ 2 + b ^ 2 < 1) : a * b ≠ 0 := fun h0 => by
  rcases mul_eq_zero.1 h0 with h0 | h0 <;> subst h0 <;> linarith

/-- With four or more cone points the product of the first two quaternions has infinitely many
real parts among the tuples of unit quaternions `X` with `X ^ q = (-1) ^ p` and product
`(-1) ^ b`. -/
theorem infinite_re_mul_of_four_le {L : List (ℕ × ℤ)} (hlen : 4 ≤ L.length)
    (hL : ∀ x ∈ L, 2 ≤ x.1 ∧ IsCoprime x.2 (x.1 : ℤ)) (b : ℤ) :
    {t : ℝ | ∃ Xs : List ℍ[ℝ],
      List.Forall₂ (fun X x => normSq X = 1 ∧ X ^ x.1 = (-1) ^ x.2) Xs L ∧
        Xs.prod = (-1) ^ b ∧ ((Xs.take 2).prod).re = t}.Infinite := by
  obtain ⟨x₀, x₁, x₂, L, rfl, hlenL⟩ :
      ∃ x₀ x₁ x₂ L', L = x₀ :: x₁ :: x₂ :: L' ∧ 1 ≤ L'.length := by
    rcases L with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, L'⟩⟩⟩ <;> simp at hlen
    exact ⟨x₀, x₁, x₂, L', rfl, by omega⟩
  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ((-1 : ℍ[ℝ]) ^ b) = (ε : ℍ[ℝ]) := by
    rcases Int.even_or_odd b with h | h
    · exact ⟨1, Or.inl rfl, by rw [h.neg_one_zpow, coe_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h.neg_one_zpow, coe_neg, coe_one]⟩
  simp only [List.forall_mem_cons] at hL
  obtain ⟨a₀, ha₀, hA₀, hA₀'⟩ := exists_cos_admissible hL.1.1 hL.1.2
  obtain ⟨a₁, ha₁, hA₁, -⟩ := exists_cos_admissible hL.2.1.1 hL.2.1.2
  obtain ⟨a₂, ha₂, hA₂, -⟩ := exists_cos_admissible hL.2.2.1.1 hL.2.2.1.2
  have hcos : ∀ x ∈ L, ∃ c : ℝ, c ^ 2 ≤ 1 / 2 ∧
      ∀ X : ℍ[ℝ], normSq X = 1 → X.re = c → X ^ x.1 = (-1) ^ x.2 := fun x hx =>
    let ⟨c, h1, h2, _⟩ := exists_cos_admissible (hL.2.2.2 x hx).1 (hL.2.2.2 x hx).2
    ⟨c, h1, h2⟩
  choose! f hf hfA using hcos
  -- the constraint on `t` from the rest of the polygon, and a cosine for the first side
  obtain ⟨a, ha, hA, u, hu, hev₁, hev₂⟩ : ∃ a : ℝ, a ^ 2 ≤ 1 / 2 ∧
      (∀ X : ℍ[ℝ], normSq X = 1 → X.re = a → X ^ x₀.1 = (-1) ^ x₀.2) ∧
      ∃ u : ℝ, u ≠ 0 ∧
        (∀ᶠ s in 𝓝[>] (0 : ℝ), a ^ 2 + a₁ ^ 2 + (s * u) ^ 2 ≤ 1 + 2 * a * a₁ * (s * u)) ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ R : ℍ[ℝ], normSq R = 1 → R.re = ε * (s * u) →
          ∃ Xs : List ℍ[ℝ],
            List.Forall₂ (fun X c => normSq X = 1 ∧ X.re = c) Xs (a₂ :: L.map f) ∧
              Xs.prod = R := by
    have hmap : ∀ c ∈ a₂ :: L.map f, c ^ 2 ≤ 1 / 2 :=
      List.forall_mem_cons.2 ⟨ha₂, List.forall_mem_map.2 hf⟩
    rcases (show L.length = 1 ∨ 2 ≤ L.length by omega) with h1 | h2
    · obtain ⟨x₃, rfl⟩ := List.length_eq_one_iff.1 h1
      have ha₃ : (f x₃) ^ 2 ≤ 1 / 2 := hf x₃ (by simp)
      -- a pair with both cosines of square `1/2` prescribes the sign of `t`
      obtain ⟨a, ha, hA, u, hu, hu₁, hu₂⟩ : ∃ a : ℝ, a ^ 2 ≤ 1 / 2 ∧
          (∀ X : ℍ[ℝ], normSq X = 1 → X.re = a → X ^ x₀.1 = (-1) ^ x₀.2) ∧
          ∃ u : ℝ, u ≠ 0 ∧ (a ^ 2 + a₁ ^ 2 < 1 ∨ 0 < u * (a * a₁)) ∧
            (a₂ ^ 2 + f x₃ ^ 2 < 1 ∨ 0 < ε * u * (a₂ * f x₃)) := by
        by_cases h01 : a₀ ^ 2 + a₁ ^ 2 < 1
        · by_cases h23 : a₂ ^ 2 + f x₃ ^ 2 < 1
          · exact ⟨a₀, ha₀, hA₀, 1, one_ne_zero, Or.inl h01, Or.inl h23⟩
          · have hne := mul_ne_zero_of_one_le ha₂ ha₃ h23
            have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
            refine ⟨a₀, ha₀, hA₀, ε * (a₂ * f x₃), mul_ne_zero hε0 hne, Or.inl h01, Or.inr ?_⟩
            rw [← mul_assoc ε ε, mul_assoc]
            exact mul_pos (mul_self_pos.2 hε0) (mul_self_pos.2 hne)
        · have h0 : a₀ ^ 2 = 1 / 2 := by linarith
          have hne := mul_ne_zero_of_one_le ha₀ ha₁ h01
          by_cases h23 : a₂ ^ 2 + f x₃ ^ 2 < 1
          · exact ⟨a₀, ha₀, hA₀, a₀ * a₁, hne, Or.inr (mul_self_pos.2 hne), Or.inl h23⟩
          · have hne' : ε * (a₂ * f x₃) ≠ 0 :=
              mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
                (mul_ne_zero_of_one_le ha₂ ha₃ h23)
            rcases lt_or_gt_of_ne (mul_ne_zero hne hne') with hlt | hgt
            · have hA := hA₀'.resolve_left (by linarith)
              refine ⟨-a₀, by rw [neg_sq]; exact ha₀, hA, -(a₀ * a₁), neg_ne_zero.2 hne,
                Or.inr ?_, Or.inr (by linarith)⟩
              rw [neg_mul a₀, neg_mul_neg]
              exact mul_self_pos.2 hne
            · exact ⟨a₀, ha₀, hA₀, a₀ * a₁, hne, Or.inr (mul_self_pos.2 hne), Or.inr (by linarith)⟩
      refine ⟨a, ha, hA, u, hu, eventually_triangle ha ha₁ hu₁, ?_⟩
      filter_upwards [eventually_triangle ha₂ ha₃ hu₂] with s hs R hR hRre
      obtain ⟨X, Y, hX, hXa, hY, hYb, rfl⟩ := exists_mul_eq_of_re hR
        (a := a₂) (b := f x₃) (by linarith) (by rw [hRre]; linarith)
      exact ⟨[X, Y], .cons ⟨hX, hXa⟩ (.cons ⟨hY, hYb⟩ .nil), by simp⟩
    · obtain ⟨u, hu, hu₁⟩ : ∃ u : ℝ, u ≠ 0 ∧ (a₀ ^ 2 + a₁ ^ 2 < 1 ∨ 0 < u * (a₀ * a₁)) := by
        by_cases h01 : a₀ ^ 2 + a₁ ^ 2 < 1
        · exact ⟨1, one_ne_zero, Or.inl h01⟩
        · have hne := mul_ne_zero_of_one_le ha₀ ha₁ h01
          exact ⟨a₀ * a₁, hne, Or.inr (mul_self_pos.2 hne)⟩
      refine ⟨a₀, ha₀, hA₀, u, hu, eventually_triangle ha₀ ha₁ hu₁, ?_⟩
      have hc : Tendsto (fun s : ℝ => (ε * (s * u)) ^ 2) (𝓝 0) (𝓝 0) := by
        have := Continuous.tendsto (f := fun s : ℝ => (ε * (s * u)) ^ 2) (by fun_prop) 0
        simpa using this
      filter_upwards [nhdsWithin_le_nhds (hc.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))]
        with s hs R hR hRre
      exact exists_forall₂_prod_eq _ hmap (by simp; omega) hR
        (Or.inr ⟨by simp; omega, by rw [hRre]; exact hs⟩)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hev₁.and hev₂).and (nhdsWithin_le_nhds
      ((((continuous_id.mul continuous_const).pow 2).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const
        one_pos) : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s * u) ^ 2 < 1))
  refine (((Set.Ioo_infinite hδ).image (f := fun s => s * u)
    (mul_left_injective₀ hu).injOn)).mono ?_
  rintro t ⟨s, hs, rfl⟩
  obtain ⟨⟨h1, h2⟩, ht⟩ := hsub hs
  obtain ⟨Q, hQ, hQre⟩ : ∃ Q : ℍ[ℝ], normSq Q = 1 ∧ Q.re = s * u := by
    obtain ⟨Q, h0, h1', h2', h3'⟩ : ∃ Q : ℍ[ℝ], Q.re = s * u ∧ Q.imI = √(1 - (s * u) ^ 2) ∧
        Q.imJ = 0 ∧ Q.imK = 0 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨Q, ?_, h0⟩
    rw [normSq_def', h0, h1', h2', h3', sq_sqrt (by linarith)]
    ring
  obtain ⟨X₀, X₁, hX₀, hX₀a, hX₁, hX₁a, rfl⟩ := exists_mul_eq_of_re hQ
    (a := a) (b := a₁) (by linarith) (by rw [hQre]; linarith)
  obtain ⟨Xs, hXs, hprod⟩ := h2 (star (X₀ * X₁) * (ε : ℍ[ℝ]))
    (by rcases hε with rfl | rfl <;> simp [hX₀, hX₁])
    (by rw [mul_coe_eq_smul, ← hQre]; simp [mul_comm])
  refine ⟨X₀ :: X₁ :: Xs, .cons ⟨hX₀, hA X₀ hX₀ hX₀a⟩ (.cons ⟨hX₁, hA₁ X₁ hX₁ hX₁a⟩ ?_), ?_, ?_⟩
  · rcases hXs with _ | ⟨hY, hYs⟩
    refine .cons ⟨hY.1, hA₂ _ hY.1 hY.2⟩ ?_
    rw [List.forall₂_map_right_iff] at hYs
    clear hlenL hlen hL hf hev₂ h2 hsub hprod
    induction hYs with
    | nil => exact .nil
    | cons h _ ih =>
      rw [List.forall_mem_cons] at hfA
      exact .cons ⟨h.1, hfA.1 _ h.1 h.2⟩ (ih hfA.2)
  · rw [List.prod_cons, List.prod_cons, hprod, ← mul_assoc, ← mul_assoc,
      Quaternion.self_mul_star, hQ, coe_one, one_mul, hεb]
  · simp [hQre]

end Quaternion
