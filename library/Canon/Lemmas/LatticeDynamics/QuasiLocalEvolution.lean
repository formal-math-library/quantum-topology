/-
Evolutions and commutators spread local elements polynomially.
-/
import Canon.Lemmas.LatticeDynamics.DecayingInteraction

/-!
# Spreading of evolutions and of commutators

For a family of terms whose pair sums are dominated by the decay weights, conjugation by its
propagator over a bounded time, its Heisenberg evolution with polynomially
growing constants in time, and the commutator with its sum all spread local elements polynomially, with constants
that are explicit in the growth of balls and in the bounds of the terms.

* `LatticeDynamics.isSpreading_propagator`: conjugation by the propagator.
* `LatticeDynamics.isSpreading_heisenberg`: the Heisenberg evolution, at each time.
* `LatticeDynamics.isSpreading_commutator`: the commutator with the sum.
-/

open MeasureTheory Real Finset

namespace LatticeDynamics

/-- The constant of the weights between a ball and far sites. -/
noncomputable def crossConst (growth : ℝ) (dim j : ℕ) : ℝ :=
  growth ^ 2 * inverseSquareSum * 2 ^ (j + dim)

/-- The spreading constants of propagators over times at most `T`. -/
noncomputable def evolutionSpread (growth : ℝ) (dim : ℕ) (K : ℕ → ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  2 * 2 ^ k + 2 * exp (2 * K k * convConst growth (dim + 2 + (k + dim)) * T)
    / convConst growth (dim + 2 + (k + dim)) * crossConst growth dim k

/-- The velocity of the Heisenberg evolution. -/
noncomputable def spreadVelocity (growth : ℝ) (dim : ℕ) (K : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * K k * convConst growth (dim + 2 + (k + dim)) + 1

/-- The spreading constants of Heisenberg evolutions, per unit of `(1 + |t|) ^ k`. -/
noncomputable def heisenbergSpread (growth : ℝ) (dim : ℕ) (K : ℕ → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  2 * 2 ^ k * (1 + 4 * spreadVelocity growth dim K k / α) ^ k
    + 2 / convConst growth (dim + 2 + (k + dim)) * crossConst growth dim k

/-- The spreading constants of commutators with a sum of terms. -/
noncomputable def commutatorSpread (growth : ℝ) (dim : ℕ) (K : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * 2 ^ k * growth * K 0 + 4 * K k * crossConst growth dim k

variable {V : Type*} {A : Type*} [CStarAlgebra A]

/-- The cross constant is nonnegative. -/
theorem crossConst_nonneg (growth : ℝ) (dim j : ℕ) :
    0 ≤ crossConst growth dim j := by
  have := inverseSquareSum_nonneg
  unfold crossConst; positivity

/-- Enlarging the constants of a spreading bound. -/
theorem spread_bound_le {x M na y den r : ℝ} (hx : 0 ≤ x) (h : x ≤ M) (hy : 1 ≤ y) (ha : 0 ≤ na)
    (hden : 0 < den) (hr : 0 ≤ r) : x * na * 1 / den * r ≤ M * na * y / den * r := by
  have := hx.trans h
  gcongr

/-- The crude bound of a commutator for radii less than twice the radius of the element. -/
theorem norm_commutator_le_of_lt {a b : A} {M : ℝ} (hM : ‖a‖ ≤ M) {k R m : ℕ} (h : R < 2 * m) :
    ‖a * b - b * a‖ ≤ 2 * 2 ^ k * M * (1 + m : ℝ) ^ k / (1 + R : ℝ) ^ k * ‖b‖ := by
  have hR : (R : ℝ) ≤ 2 * m := by exact_mod_cast h.le
  have h1 : (1 : ℝ) ≤ 2 ^ k * (1 + m : ℝ) ^ k / (1 + R : ℝ) ^ k := by
    rw [le_div_iff₀ (by positivity), one_mul, ← mul_pow]
    gcongr; linarith
  have hM0 : 0 ≤ M := (norm_nonneg a).trans hM
  calc ‖a * b - b * a‖ ≤ 2 * M * ‖b‖ * 1 := by
        rw [mul_one]; exact (norm_commutator_le a b).trans (by gcongr)
    _ ≤ 2 * M * ‖b‖ * (2 ^ k * (1 + m : ℝ) ^ k / (1 + R : ℝ) ^ k) := by gcongr
    _ = _ := by ring

section

variable [DecidableEq V] {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P)
  (G : SiteGeometry V) {ι : Type*} [Fintype ι] {S : ι → Finset V} {b : ℕ → ι → ℝ} {K : ℕ → ℝ}
  (hK : ∀ k, 0 ≤ K k)

include hP hK

/-- **Propagators over bounded times spread local elements polynomially.** -/
theorem isSpreading_propagator {Φ : ι → ℝ → A} (hmem : ∀ i r, Φ i r ∈ P (S i))
    (hsa : ∀ i r, IsSelfAdjoint (Φ i r)) (hcont : ∀ i, Continuous (Φ i))
    (hb : ∀ k i r, ‖Φ i r‖ ≤ b k i)
    (hpair : ∀ k x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b k i
      ≤ K k * decayWeight G 0 (G.dim + 2 + (k + G.dim)) x y)
    {U : ℝ → A} {s t T : ℝ} (hU1 : U s = 1) (hUu : ∀ r, U r ∈ unitary A)
    (hU : ∀ r, HasDerivAt U (generatorField (fun q => ∑ i, Φ i q) r (U r)) r)
    (ht : |t - s| ≤ T) (u : V) :
    IsSpreading P G u (fun a => star (U t) * a * U t) (evolutionSpread G.growth G.dim K T)
      fun k => k := by
  intro m a ha
  have hcv : ∀ k : ℕ, 0 < convConst G.growth (G.dim + 2 + (k + G.dim)) :=
    fun k => convConst_pos G.growth_nonneg _
  have hM : ∀ k, 2 * 2 ^ k ≤ evolutionSpread G.growth G.dim K T k := fun k =>
    le_add_of_nonneg_right (mul_nonneg (div_nonneg (by positivity) (hcv k).le)
      (crossConst_nonneg G.growth _ _))
  have hn := norm_star_mul_mul_le (hUu t) a
  refine ⟨?_, fun k R Y hY B hB => ?_⟩
  · have h2 : (1 : ℝ) ≤ evolutionSpread G.growth G.dim K T 0 :=
      le_trans (by norm_num) (hM 0)
    simpa using hn.trans (le_mul_of_one_le_left (norm_nonneg a) h2)
  rcases lt_or_ge R (2 * m) with hR | hR
  · refine (norm_commutator_le_of_lt hn (k := k) hR).trans ?_
    gcongr
    exact hM k
  have hdisj : Disjoint (G.ball u m) Y := disjoint_left.2 fun z hz hzY => by
    have := (G.mem_ball u m z).1 hz; have := hY z hzY; omega
  have hlr := norm_commutator_evolution_le hP.commute hmem hsa hcont (hb k) hU1 hUu hU
    (fun z y => decayWeight_nonneg G 0 (G.dim + 2 + (k + G.dim)) z y) (hcv k)
    (sum_decayWeight_mul_le G le_rfl (by omega)) (hK k) (hpair k) hdisj ha hB t
  have hsum := sum_decayWeight_ball_le G le_rfl k (X := G.ball u m) (Y := Y) Finset.Subset.rfl hR hY
  simp only [zero_mul, zero_div, neg_zero, exp_zero, mul_one] at hsum
  refine hlr.trans ?_
  have h0 : 0 ≤ ∑ z ∈ G.ball u m, ∑ y ∈ Y, decayWeight G 0 (G.dim + 2 + (k + G.dim)) z y :=
    sum_nonneg fun z _ => sum_nonneg fun y _ => decayWeight_nonneg G 0 _ z y
  set Cv := convConst G.growth (G.dim + 2 + (k + G.dim))
  have hCv := hcv k
  have hE : (exp (2 * K k * Cv * |t - s|) - 1) / Cv ≤ exp (2 * K k * Cv * T) / Cv :=
    div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans (exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht (by have := hK k; positivity)))) (hcv k).le
  calc 2 * ‖a‖ * ‖B‖ * _
      ≤ 2 * ‖a‖ * ‖B‖ * (exp (2 * K k * Cv * T) / Cv
          * (crossConst G.growth G.dim k / (1 + R : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hE (by simpa [crossConst] using hsum) h0
          (by positivity)) (by positivity)
    _ = (2 * exp (2 * K k * Cv * T) / Cv * crossConst G.growth G.dim k) * ‖a‖ * 1
          / (1 + R : ℝ) ^ k * ‖B‖ := by ring
    _ ≤ _ := spread_bound_le (mul_nonneg (div_nonneg (by positivity) hCv.le)
        (crossConst_nonneg G.growth _ _)) (le_add_of_nonneg_left (by positivity))
        (one_le_pow₀ (by simp)) (norm_nonneg a) (by positivity) (norm_nonneg B)

/-- **Heisenberg evolutions spread local elements polynomially in the radius and in time.** -/
theorem isSpreading_heisenberg {h : ι → A} (hmem : ∀ i, h i ∈ P (S i))
    (hsa : ∀ i, IsSelfAdjoint (h i)) (hb : ∀ k i, ‖h i‖ ≤ b k i) {α : ℝ} (hα : 0 < α)
    (hpair : ∀ k x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b k i
      ≤ K k * decayWeight G α (G.dim + 2 + (k + G.dim)) x y)
    (t : ℝ) (u : V) :
    IsSpreading P G u (heisenberg (∑ i, h i) t)
      (fun k => (1 + |t|) ^ k * heisenbergSpread G.growth G.dim K α k) fun k => k := by
  intro m a ha
  set H := ∑ i, h i
  have hH : IsSelfAdjoint H := by simp [H, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hn := norm_heisenberg_le hH t a
  have hcv : ∀ k : ℕ, 0 < convConst G.growth (G.dim + 2 + (k + G.dim)) :=
    fun k => convConst_pos G.growth_nonneg _
  have hv : ∀ k, 0 < spreadVelocity G.growth G.dim K k := fun k => by
    have := hK k; have := hcv k; unfold spreadVelocity; positivity
  have hM : ∀ k : ℕ, 2 * 2 ^ k * (1 + 4 * spreadVelocity G.growth G.dim K k / α) ^ k
      ≤ heisenbergSpread G.growth G.dim K α k := fun k =>
    le_add_of_nonneg_right (mul_nonneg (div_nonneg two_pos.le (hcv k).le)
      (crossConst_nonneg G.growth _ _))
  refine ⟨?_, fun k R Y hY B hB => ?_⟩
  · have h2 : (1 : ℝ) ≤ heisenbergSpread G.growth G.dim K α 0 := le_trans (by norm_num) (hM 0)
    simpa using hn.trans (le_mul_of_one_le_left (norm_nonneg a) h2)
  set v := spreadVelocity G.growth G.dim K k
  set c := 4 * v / α
  have hc : 0 ≤ c := div_nonneg (by have := hv k; positivity) hα.le
  have hM0 : 0 ≤ heisenbergSpread G.growth G.dim K α k :=
    le_trans (by positivity) (hM k)
  rcases lt_or_ge (R : ℝ) ((1 + 2 * m) * (1 + c * |t|) - 1) with hR | hR
  · have h1 : (1 + R : ℝ) ^ k ≤ 2 ^ k * (1 + c) ^ k * (1 + |t|) ^ k * (1 + m : ℝ) ^ k := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have h2 : 1 + c * |t| ≤ (1 + c) * (1 + |t|) := by nlinarith [abs_nonneg t]
      have h3 : (1 + 2 * m : ℝ) ≤ 2 * (1 + m) := by linarith
      nlinarith [mul_le_mul h3 h2 (by positivity) (by positivity)]
    calc ‖heisenberg H t a * B - B * heisenberg H t a‖ ≤ 2 * ‖a‖ * ‖B‖ * 1 := by
          rw [mul_one]; exact (norm_commutator_le _ _).trans (by gcongr)
      _ ≤ 2 * ‖a‖ * ‖B‖
          * (2 ^ k * (1 + c) ^ k * (1 + |t|) ^ k * (1 + m : ℝ) ^ k / (1 + R : ℝ) ^ k) := by
          gcongr
          rwa [le_div_iff₀ (by positivity), one_mul]
      _ = (1 + |t|) ^ k * (2 * 2 ^ k * (1 + c) ^ k) * ‖a‖ * (1 + m : ℝ) ^ k
            / (1 + R : ℝ) ^ k * ‖B‖ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM k) (by positivity))
              (norm_nonneg a)) (by positivity)) (by positivity)) (norm_nonneg B)
  have hm : 2 * m ≤ R := by
    have h1 : (2 * m : ℝ) ≤ R := by nlinarith [abs_nonneg t, mul_nonneg hc (abs_nonneg t)]
    exact_mod_cast h1
  have hct : c * |t| ≤ R := by nlinarith [mul_nonneg hc (abs_nonneg t)]
  set Cv := convConst G.growth (G.dim + 2 + (k + G.dim))
  have hCv : 0 < Cv := hcv k
  set cc := crossConst G.growth G.dim k
  have hcc : 0 ≤ cc := crossConst_nonneg G.growth G.dim k
  have hdisj : Disjoint (G.ball u m) Y := disjoint_left.2 fun z hz hzY => by
    have := (G.mem_ball u m z).1 hz; have := hY z hzY; omega
  have hlr := norm_commutator_evolution_le hP.commute (S := S) (Φ := fun i _ => h i)
    (fun i _ => hmem i) (fun i _ => hsa i) (fun i => continuous_const) (fun i _ => hb k i)
    (U := expPropagator H) (s := 0) (expPropagator_zero _)
    (fun q => expPropagator_mem_unitary hH q) (fun q => hasDerivAt_expPropagator _ q)
    (fun z y => decayWeight_nonneg G α (G.dim + 2 + (k + G.dim)) z y) hCv
    (sum_decayWeight_mul_le G hα.le (by omega)) (hK k) (hpair k) hdisj ha hB t
  rw [← heisenberg_eq_conj hH, sub_zero] at hlr
  refine hlr.trans ?_
  have hsum := sum_decayWeight_ball_le G hα.le k (X := G.ball u m) (Y := Y) Finset.Subset.rfl hm hY
  have hexp : exp (2 * K k * Cv * |t|) * exp (-(α * (R : ℝ) / 2)) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]
    have h1 : 4 * v * |t| ≤ α * R := by
      have := mul_le_mul_of_nonneg_left hct hα.le
      rwa [← mul_assoc, show α * c = 4 * v by simp only [c]; field_simp] at this
    have h2 : 2 * K k * Cv * |t| ≤ v * |t| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)
    nlinarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) R)]
  calc 2 * ‖a‖ * ‖B‖ * _
      ≤ 2 * ‖a‖ * ‖B‖ * (exp (2 * K k * Cv * |t|) / Cv
          * (cc * exp (-(α * (R : ℝ) / 2)) / (1 + R : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hCv.le) hsum
          (sum_nonneg fun z _ => sum_nonneg fun y _ => decayWeight_nonneg G α _ z y)
          (by positivity)) (by positivity)
    _ = 2 / Cv * cc * (exp (2 * K k * Cv * |t|) * exp (-(α * (R : ℝ) / 2))) * ‖a‖ * 1
          / (1 + R : ℝ) ^ k * ‖B‖ := by ring
    _ ≤ 1 * (2 / Cv * cc * 1) * ‖a‖ * 1 / (1 + R : ℝ) ^ k * ‖B‖ := by rw [one_mul]; gcongr
    _ ≤ _ := spread_bound_le (by positivity)
        (mul_le_mul (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))
          (by rw [mul_one]; exact le_add_of_nonneg_left (by positivity)) (by positivity)
          (by positivity))
        (one_le_pow₀ (by simp)) (norm_nonneg a) (by positivity) (norm_nonneg B)

/-- **Commutators with a sum of decaying terms spread local elements polynomially.** -/
theorem isSpreading_commutator {h : ι → A} (hmem : ∀ i, h i ∈ P (S i))
    (hb : ∀ k i, ‖h i‖ ≤ b k i)
    (hpair : ∀ k x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b k i
      ≤ K k * decayWeight G 0 (G.dim + 2 + (k + G.dim)) x y) (u : V) :
    IsSpreading P G u (fun a => (∑ i, h i) * a - a * ∑ i, h i)
      (commutatorSpread G.growth G.dim K) fun k => k + G.dim := by
  intro m a ha
  classical
  set I := univ.filter fun i => (S i ∩ G.ball u m).Nonempty
  have hg := G.growth_nonneg
  have hb0 : ∀ k i, 0 ≤ b k i := fun k i => (norm_nonneg _).trans (hb k i)
  have hred : (∑ i, h i) * a - a * ∑ i, h i = ∑ i ∈ I, (h i * a - a * h i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
    refine (sum_subset (subset_univ I) fun i _ hi => ?_).symm
    rw [sub_eq_zero]
    refine (hP.commute ?_ (h i) (hmem i) a ha).eq
    simpa [I, Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty] using hi
  have hIsum : ∑ i ∈ I, b 0 i ≤ G.growth * (1 + m : ℝ) ^ G.dim * K 0 := by
    calc ∑ i ∈ I, b 0 i ≤ ∑ i, ∑ z ∈ G.ball u m, if z ∈ S i ∧ z ∈ S i then b 0 i else 0 := by
          rw [sum_filter]
          refine sum_le_sum fun i _ => ?_
          split_ifs with hi
          · obtain ⟨z, hz⟩ := hi
            rw [Finset.mem_inter] at hz
            refine le_trans (le_of_eq ?_) (single_le_sum (f := fun z => if z ∈ S i ∧ z ∈ S i then
              b 0 i else 0) (fun w _ => by split_ifs <;> first | exact hb0 0 i | exact le_rfl) hz.2)
            rw [if_pos ⟨hz.1, hz.1⟩]
          · exact sum_nonneg fun w _ => by split_ifs <;> first | exact hb0 0 i | exact le_rfl
      _ ≤ ∑ _z ∈ G.ball u m, K 0 := by
          rw [sum_comm]
          refine sum_le_sum fun z _ => ?_
          rw [← sum_filter]
          simpa [decayWeight_self] using hpair 0 z z
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (G.card_ball_le u m) (hK 0)
  have hn : ‖∑ i ∈ I, (h i * a - a * h i)‖ ≤ 2 * G.growth * K 0 * ‖a‖ * (1 + m : ℝ) ^ G.dim := by
    refine (norm_sum_le_of_le _ fun i _ => (norm_commutator_le (h i) a).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb 0 i) two_pos.le)
        (norm_nonneg a))).trans ?_
    rw [← sum_mul, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_right hIsum (norm_nonneg a)]
  have hC : ∀ k, 4 * 2 ^ k * G.growth * K 0 ≤ commutatorSpread G.growth G.dim K k := fun k =>
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (hK k))
      (crossConst_nonneg G.growth _ _))
  refine ⟨?_, fun k R Y hY B hB => ?_⟩
  · simp only [hred]
    refine hn.trans ?_
    simp only [zero_add] at hC ⊢
    have := hC 0
    have hpos : 0 ≤ ‖a‖ * (1 + m : ℝ) ^ G.dim := by positivity
    nlinarith [mul_nonneg (mul_nonneg hg (hK 0)) hpos, mul_le_mul_of_nonneg_right this hpos]
  simp only [hred]
  rcases lt_or_ge R (2 * m) with hR | hR
  · refine (norm_commutator_le_of_lt hn (k := k) hR).trans ?_
    rw [show 2 * 2 ^ k * (2 * G.growth * K 0 * ‖a‖ * (1 + m : ℝ) ^ G.dim) * (1 + m : ℝ) ^ k
      = 4 * 2 ^ k * G.growth * K 0 * ‖a‖ * (1 + m : ℝ) ^ (k + G.dim) by rw [pow_add]; ring]
    gcongr
    exact hC k
  have hdisj : Disjoint (G.ball u m) Y := disjoint_left.2 fun z hz hzY => by
    have := (G.mem_ball u m z).1 hz; have := hY z hzY; omega
  have hterm : ∀ i ∈ I, ‖(h i * a - a * h i) * B - B * (h i * a - a * h i)‖
      ≤ 4 * ‖a‖ * ‖B‖ * if (S i ∩ Y).Nonempty then b k i else 0 := by
    intro i _
    split_ifs with hi
    · refine (norm_commutator_le _ _).trans ?_
      have h1 : ‖h i * a - a * h i‖ ≤ 2 * b k i * ‖a‖ :=
        (norm_commutator_le (h i) a).trans (by gcongr; exact hb k i)
      nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg B)]
    · have hd : Disjoint (S i) Y := by
        rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hi
      have h1 : Commute (h i) B := hP.commute hd (h i) (hmem i) B hB
      have h2 : Commute a B := hP.commute hdisj a ha B hB
      rw [((h1.mul_left h2).sub_left (h2.mul_left h1)).eq, sub_self, norm_zero, mul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [← mul_sum]
  have hsum : ∑ i ∈ I, (if (S i ∩ Y).Nonempty then b k i else 0)
      ≤ K k * (crossConst G.growth G.dim k / (1 + R : ℝ) ^ k) := by
    calc ∑ i ∈ I, (if (S i ∩ Y).Nonempty then b k i else 0)
        ≤ ∑ i, ∑ z ∈ G.ball u m, ∑ y ∈ Y, if z ∈ S i ∧ y ∈ S i then b k i else 0 := by
          rw [sum_filter]
          refine sum_le_sum fun i _ => ?_
          have hnn : ∀ z, 0 ≤ ∑ y ∈ Y, if z ∈ S i ∧ y ∈ S i then b k i else 0 := fun z =>
            sum_nonneg fun y _ => by split_ifs <;> first | exact hb0 k i | exact le_rfl
          split_ifs with h1 h2
          · obtain ⟨z, hz⟩ := h1
            obtain ⟨y, hy⟩ := h2
            rw [Finset.mem_inter] at hz hy
            refine le_trans (le_trans (le_of_eq ?_) (single_le_sum (f := fun y =>
              if z ∈ S i ∧ y ∈ S i then b k i else 0)
              (fun w _ => by split_ifs <;> first | exact hb0 k i | exact le_rfl) hy.2))
              (single_le_sum (f := fun z => ∑ y ∈ Y, if z ∈ S i ∧ y ∈ S i then b k i else 0)
                (fun z _ => hnn z) hz.2)
            rw [if_pos ⟨hz.1, hy.1⟩]
          · exact sum_nonneg fun z _ => hnn z
          · exact sum_nonneg fun z _ => hnn z
      _ ≤ ∑ z ∈ G.ball u m, ∑ y ∈ Y, K k * decayWeight G 0 (G.dim + 2 + (k + G.dim)) z y := by
          rw [sum_comm]
          refine sum_le_sum fun z _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun y _ => ?_
          rw [← sum_filter]
          exact hpair k z y
      _ ≤ _ := by
          simp only [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hK k)
          simpa [crossConst] using
            sum_decayWeight_ball_le G le_rfl k (X := G.ball u m) (Y := Y) Finset.Subset.rfl hR hY
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [show 4 * ‖a‖ * ‖B‖ * (K k * (crossConst G.growth G.dim k / (1 + R : ℝ) ^ k))
    = 4 * K k * crossConst G.growth G.dim k * ‖a‖ * 1 / (1 + R : ℝ) ^ k * ‖B‖ by ring]
  have := hK k
  have := crossConst_nonneg G.growth G.dim k
  have := hK 0
  exact spread_bound_le (by positivity) (le_add_of_nonneg_left (by positivity))
    (one_le_pow₀ (by simp)) (norm_nonneg a) (by positivity) (norm_nonneg B)

end

end LatticeDynamics
