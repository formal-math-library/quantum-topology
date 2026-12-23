/-
Combinations of the peak functions of all charts of an atlas with potentials.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Gauge

/-!
# Combinations of peak functions

The peak functions of the points of a net in all charts of an atlas with potentials, with
coefficients.

## Main definitions

* `FurtherProofs.ContactClass.Stein.IsNet R N`: a net of the unit ball of mesh `1 / R`.
* `FurtherProofs.ContactClass.Stein.combination A R T q`: the combination with coefficients `q`.

## Main results

* `FurtherProofs.ContactClass.Stein.exists_hasGauge_combination`: the size of a combination.
* `FurtherProofs.ContactClass.Stein.exists_hasGauge_combination_of_far`: the size near a point of
  a combination of the terms with distant centres.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook Finset

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- A net of the unit ball of mesh `1 / R` with few points in each ball. -/
structure IsNet (R : ℝ) (N : Finset (ℂ × ℂ)) : Prop where
  /-- The points are in the unit ball. -/
  norm_le : ∀ a ∈ N, ‖a‖ ≤ 1
  /-- Each point of the unit ball is near to a point of the net. -/
  exists_near : ∀ b : ℂ × ℂ, ‖b‖ ≤ 1 → ∃ a ∈ N, ‖b - a‖ ≤ 1 / R
  /-- There are few points in each ball. -/
  card_le : ∀ (b : ℂ × ℂ) (t : ℝ), 1 ≤ t → (#{a ∈ N | ‖b - a‖ ≤ t / R} : ℝ) ≤ (8 * t) ^ 4

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {N : Finset (ℂ × ℂ)} {R : ℝ}

/-- The number of points of a net. -/
theorem IsNet.card_le_pow (hN : IsNet R N) (hR : 1 ≤ R) : (N.card : ℝ) ≤ (8 * R) ^ 4 := by
  have h := hN.card_le 0 R hR
  rwa [Finset.filter_true_of_mem fun a ha => by
    rw [zero_sub, norm_neg, div_self ((zero_lt_one.trans_le hR).ne')]; exact hN.norm_le a ha] at h

/-- The combination of the peak functions with the coefficients `q`. -/
def combination (A : PotentialAtlas ρ c) (R T : ℝ) (q : Fin A.card × N → Fin 3 → ℂ) (x : V) : ℂ :=
  ∑ j, spread (A.chart j) T (peakSum R (A.convexPart j) (A.pot j) fun a => q (j, a)) x

/-- A single term, as a function on the surface. -/
def basicTerm (A : PotentialAtlas ρ c) (R T : ℝ) (p : Fin A.card × N) (d : Fin 3 → ℂ) (x : V) : ℂ :=
  spread (A.chart p.1) T (peakTerm R (A.convexPart p.1) (A.pot p.1) p.2 d) x

variable {A : PotentialAtlas ρ c} {T : ℝ} {q : Fin A.card × N → Fin 3 → ℂ} {x : V}

/-- A combination is the sum of its terms. -/
theorem combination_eq_sum : combination A R T q x = ∑ p, basicTerm A R T p (q p) x := by
  rw [Fintype.sum_prod_type, combination]
  exact Finset.sum_congr rfl fun j _ => spread_sum _ _

/-- A term is linear in its coefficients. -/
theorem basicTerm_eq_sum (p : Fin A.card × N) (d : Fin 3 → ℂ) :
    basicTerm A R T p d x = ∑ m, d m * basicTerm A R T p (Pi.single m 1) x := by
  simp only [basicTerm, ← spread_const_mul, ← spread_sum]
  congr 1
  funext b
  rw [Fin.sum_univ_three]
  simp [peakTerm]
  ring

/-- The local forms of a sum. -/
theorem HasGauge.sum {ι : Type*} {s : Finset ι} {F : ι → V → ℂ} {M ε : ι → ℝ} {i : Fin A.card}
    {b : ℂ × ℂ} (h : ∀ k ∈ s, HasGauge A R (M k) (ε k) i b (F k)) :
    HasGauge A R (∑ k ∈ s, M k) (∑ k ∈ s, ε k) i b fun x => ∑ k ∈ s, F k x := by
  classical
  choose! g e hg hM hε hF using h
  refine ⟨fun z => ∑ k ∈ s, g k z, fun z => ∑ k ∈ s, e k z, DifferentiableOn.fun_sum hg,
    IsScaledBound.sum isOpen_ball s hM, IsScaledBound.sum isOpen_ball s hε, fun z hz => ?_⟩
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => hF k hk z hz

/-- The bounds of a local form can be enlarged. -/
theorem HasGauge.mono {F : V → ℂ} {M M' ε ε' : ℝ} {i : Fin A.card} {b : ℂ × ℂ}
    (h : HasGauge A R M ε i b F) (hM : M ≤ M') (hε : ε ≤ ε') : HasGauge A R M' ε' i b F := by
  obtain ⟨g, e, hg, h1, h2, hF⟩ := h
  exact ⟨g, e, hg, h1.mono hM, h2.mono hε, hF⟩

/-- The weight of a peak sum. -/
theorem exp_weight (j : Fin A.card) {y : V} (hy : y ∈ (A.chart j).source) :
    2 * (A.pot j (A.chart j y)).re + A.convexPart j (A.chart j y) = ρ y := by
  rw [PotentialAtlas.convexPart, (A.chart j).left_inv hy]
  exact add_sub_cancel _ _

section Smooth

variable (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
include hρ

variable (A) in
/-- The local form of a combination from a bound for the sums in the charts. -/
theorem exists_hasGauge_combination_of_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ {R T m M : ℝ}
    {N : Finset (ℂ × ℂ)}, C ≤ R → 4 ≤ T → 0 ≤ m → 0 ≤ M → IsNet R N →
    ∀ {q : Fin A.card × N → Fin 3 → ℂ}, (∀ p, ‖q p‖ ≤ m) →
    ∀ (i : Fin A.card) {x : V}, x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
    (∀ (j : Fin A.card) (b : ℂ × ℂ), x ∈ (A.chart j).source → ‖b‖ ≤ 3 →
      ‖b - A.chart j x‖ ≤ 4 * A.bound / R →
      ‖peakSum R (A.convexPart j) (A.pot j) (fun a => q (j, a)) b‖ ≤
        M * Real.exp (R ^ 2 / 2 * (2 * (A.pot j b).re + A.convexPart j b))) →
    HasGauge A R (C * M) (C * (T ^ 2 * (m * (R ^ 4 * Real.exp (-(R / 5)))))) i (A.chart i x)
      (combination A R T q) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_hasGauge_spread (A := A) hρ
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := zero_lt_one.trans_le hB
  refine ⟨A.card * C₀ * 8 ^ 4 + C₀ + 100 * A.bound, ?_, ?_⟩
  · have : 0 ≤ A.card * C₀ * 8 ^ 4 := by positivity
    linarith
  intro R T m M N hR hT hm hM hN q hq i x hxi hx1 hbd
  have hcard : 0 ≤ A.card * C₀ * 8 ^ 4 := by positivity
  have hRB : 100 * A.bound ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  set ε : ℝ := m * (N.card * Real.exp (-(R / 5))) with hε
  have hmain : ∀ j ∈ (Finset.univ : Finset (Fin A.card)), HasGauge A R (C₀ * M) (C₀ * T ^ 2 * ε) i
      (A.chart i x) (spread (A.chart j) T
        (peakSum R (A.convexPart j) (A.pot j) fun a => q (j, a))) := fun j _ => by
    refine h (by linarith) hT hM (by positivity) i j hxi hx1
      (differentiable_peakSum (A.differentiable_pot j)) fun z hz hzj hz3 => ?_
    have hz' : ‖z - A.chart i x‖ ≤ 4 / R := (mem_ball_iff_norm.1 hz).le
    have h4R : 4 / R ≤ A.bound⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hR0 hB0]
      linarith
    have h4R1 : 4 / R ≤ 1 := by
      rw [div_le_one hR0]
      linarith
    have hz2 : ‖z‖ ≤ 2 := by
      have h := norm_le_norm_add_norm_sub' z (A.chart i x)
      linarith
    have hzt : z ∈ (A.chart i).target := A.subset_target i (mem_closedBall_zero_iff.2
        (hz2.trans (by norm_num)))
    set b := A.chart j ((A.chart i).symm z) with hb
    have hw : 2 * (A.pot j b).re + A.convexPart j b = ρ ((A.chart i).symm z) := exp_weight j hzj
    obtain ⟨h4, h5, -⟩ := A.transition i j _ ((A.chart i).map_target hzt) hzj
      (by rw [(A.chart i).right_inv hzt]; exact hz2.trans (by norm_num)) hz3 (A.chart i x) (by
        rw [(A.chart i).right_inv hzt, mem_closedBall_iff_norm, norm_sub_rev]
        linarith)
    rw [(A.chart i).right_inv hzt, (A.chart i).left_inv hxi] at h5
    rw [(A.chart i).left_inv hxi] at h4
    refine ⟨?_, fun hsq => ?_⟩
    · rw [← hw]
      refine hbd j b h4 hz3 ?_
      rw [norm_sub_rev, mul_comm 4, mul_div_assoc]
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ hB0.le)
      rwa [norm_sub_rev]
    · have hb1 : 6 / 5 ≤ ‖b‖ := by
        nlinarith [sqNorm_le b, norm_nonneg b]
      rw [← hw]
      refine norm_peakSum_le_of_far hR0.le (inv_pos.2 hB0) ?_ (fun a ha => ?_) (fun a => hq _)
        fun a ha => ?_
      · rw [div_inv_eq_mul]
        linarith
      · exact (remainder_convexPart_mem_Icc hρ j (mem_closedBall_zero_iff.2
          ((hN.norm_le a ha).trans (by norm_num)))
              (mem_closedBall_zero_iff.2 (hz3.trans (by norm_num)))).1
      · exfalso
        have h6 := hN.norm_le a a.2
        have h7 := norm_sub_norm_le b a
        nlinarith
  refine (HasGauge.sum hmain).mono ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hM
    have : A.card * C₀ * 1 ≤ A.card * C₀ * 8 ^ 4 := by gcongr; norm_num
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (A.card : ℝ) * (C₀ * T ^ 2 * ε)
        ≤ A.card * (C₀ * T ^ 2 * (m * ((8 * R) ^ 4 * Real.exp (-(R / 5))))) := by
          rw [hε]
          gcongr
          exact hN.card_le_pow hR1
      _ = A.card * C₀ * 8 ^ 4 * (T ^ 2 * (m * (R ^ 4 * Real.exp (-(R / 5))))) := by ring
      _ ≤ _ := by gcongr; linarith

variable (A) in
/-- **The size of a combination.** -/
theorem exists_hasGauge_combination : ∃ C : ℝ, 1 ≤ C ∧ ∀ {R T m t : ℝ} {N : Finset (ℂ × ℂ)},
    C ≤ R → 4 ≤ T → 0 ≤ m → C ≤ t → IsNet R N →
    ∀ {q : Fin A.card × N → Fin 3 → ℂ}, (∀ p, ‖q p‖ ≤ m) →
    ∀ (i : Fin A.card) {x : V}, x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
    HasGauge A R (C * (m * (t ^ 5 + R ^ 4 * Real.exp (-t))))
      (C * (T ^ 2 * (m * (R ^ 4 * Real.exp (-(R / 5)))))) i (A.chart i x)
      (combination A R T q) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_hasGauge_combination_of_bound A hρ
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := by linarith
  refine ⟨C₀ * (3 * 8 ^ 4) + 12 * A.bound, by linarith, ?_⟩
  intro R T m t N hR hT hm ht hN q hq i x hxi hx1
  have hR1 : 1 ≤ R := by linarith
  have ht1 : 1 ≤ t := by linarith
  refine (h (M := m * ((8 * t) ^ 4 * (1 + 2 * t) + N.card * Real.exp (-t))) (by linarith) hT hm
    (by positivity) hN hq i hxi hx1 fun j b _ hb _ => norm_peakSum_le (by linarith) (inv_pos.2 hB0)
      (by rw [div_inv_eq_mul]; linarith) ht1 (hN.card_le b t ht1) (fun a ha =>
        (remainder_convexPart_mem_Icc hρ j (mem_closedBall_zero_iff.2
          (by linarith [hN.norm_le a ha])) (mem_closedBall_zero_iff.2 (by linarith))).1) hm
      fun a => hq _).mono ?_ ?_
  · have h1 : (8 * t) ^ 4 * (1 + 2 * t) ≤ 3 * 8 ^ 4 * t ^ 5 := by
      have : 0 ≤ t ^ 4 * (t - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have h2 : N.card * Real.exp (-t) ≤ 3 * 8 ^ 4 * (R ^ 4 * Real.exp (-t)) := by
      calc N.card * Real.exp (-t) ≤ (8 * R) ^ 4 * Real.exp (-t) := by
            gcongr; exact hN.card_le_pow hR1
        _ ≤ _ := by nlinarith [show 0 ≤ R ^ 4 * Real.exp (-t) by positivity]
    calc C₀ * (m * ((8 * t) ^ 4 * (1 + 2 * t) + N.card * Real.exp (-t)))
        ≤ C₀ * (m * (3 * 8 ^ 4 * t ^ 5 + 3 * 8 ^ 4 * (R ^ 4 * Real.exp (-t)))) := by gcongr
      _ = C₀ * (3 * 8 ^ 4) * (m * (t ^ 5 + R ^ 4 * Real.exp (-t))) := by ring
      _ ≤ _ := by gcongr; linarith
  · gcongr
    linarith

variable (A) in
/-- **The terms with distant centres.** -/
theorem exists_hasGauge_combination_of_far : ∃ C : ℝ, 1 ≤ C ∧ ∀ {R T m t : ℝ}
    {N : Finset (ℂ × ℂ)}, C ≤ R → 4 ≤ T → 0 ≤ m → C ≤ t → IsNet R N →
    ∀ {q : Fin A.card × N → Fin 3 → ℂ}, (∀ p, ‖q p‖ ≤ m) →
    ∀ (i : Fin A.card) {x : V}, x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
    (∀ (j : Fin A.card) (a : N), x ∈ (A.chart j).source → ‖A.chart j x - a‖ ≤ t / R →
      q (j, a) = 0) →
    HasGauge A R (C * (m * (R ^ 4 * Real.exp (-t))))
      (C * (T ^ 2 * (m * (R ^ 4 * Real.exp (-(R / 5)))))) i (A.chart i x)
      (combination A R T q) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_hasGauge_combination_of_bound A hρ
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := by linarith
  set E := Real.exp (4 * A.bound) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hCE : C₀ ≤ C₀ * E * 8 ^ 4 := by nlinarith
  refine ⟨C₀ * E * 8 ^ 4 + 16 * A.bound, by linarith, ?_⟩
  intro R T m t N hR hT hm ht hN q hq i x hxi hx1 hfar
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  refine (h (M := m * (N.card * Real.exp (-(t - 4 * A.bound)))) (by linarith) hT hm
    (by positivity) hN hq i hxi hx1 fun j b hxj hb hbx => norm_peakSum_le_of_far hR0.le
      (inv_pos.2 hB0) (by rw [div_inv_eq_mul]; linarith) (fun a ha =>
        (remainder_convexPart_mem_Icc hρ j (mem_closedBall_zero_iff.2
          (by linarith [hN.norm_le a ha])) (mem_closedBall_zero_iff.2 (by linarith))).1)
      (fun a => hq _) fun a ha => hfar j a hxj ?_).mono ?_ ?_
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (A.chart j x) b (a : ℂ × ℂ)
    rw [norm_sub_rev] at hbx
    rw [le_div_iff₀ hR0] at hbx ⊢
    nlinarith
  · have h2 : Real.exp (-(t - 4 * A.bound)) = E * Real.exp (-t) := by
      rw [hE, ← Real.exp_add]; ring_nf
    rw [h2]
    calc C₀ * (m * (N.card * (E * Real.exp (-t))))
        ≤ C₀ * (m * ((8 * R) ^ 4 * (E * Real.exp (-t)))) := by
          gcongr; exact hN.card_le_pow hR1
      _ = C₀ * E * 8 ^ 4 * (m * (R ^ 4 * Real.exp (-t))) := by ring
      _ ≤ _ := by gcongr; linarith
  · gcongr
    linarith

end Smooth

end FurtherProofs.ContactClass.Stein
