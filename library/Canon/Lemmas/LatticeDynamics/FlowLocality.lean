/-
Lieb–Robinson bound for the spectral flow.
-/
import Canon.Lemmas.LatticeDynamics.FilterDecay
import Canon.Lemmas.LatticeDynamics.Generator

/-!
# Quasi-locality of the spectral flow

When the weight `W` decays like a stretched exponential, the pieces of the generator form an
interaction with stretched-exponential decay, uniformly in the volume, and so the flow that it
generates has a Lieb–Robinson bound with the same kind of decay.

* `LatticeDynamics.exists_pieceBound_le_exp`: the decay of the pieces.
* `LatticeDynamics.tendsto_pow_mul_pieceBound`: their decay for a weight with all moments.
* `LatticeDynamics.exists_norm_commutator_flow_le`: the bound for the flow.
-/

open MeasureTheory Real Finset Filter
open scoped Topology

namespace LatticeDynamics

/-- For a weight with stretched-exponential decay the piece bound has stretched-exponential
decay. -/
theorem exists_pieceBound_le_exp {W : ℝ → ℝ} {K η v : ℝ} (hη : 0 < η) (hv : 0 < v)
    (hW : Integrable W) (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      pieceBound W v n ≤ C * exp (-(c * logDampedExponent n)) := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_setIntegral_abs_gt_le_exp hη hW.1 hdec
  set l := min 1 (1 / (2 * v))
  have hl : 0 < l := lt_min one_pos (by positivity)
  set c := min (η / 2 * l) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  set L := ∫ t, |W t|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  refine ⟨c, (C₁ + L + 2) * exp 1, hc, by positivity, fun n => ?_⟩
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
  rcases n with _ | k
  · rw [Nat.cast_zero, show logDampedExponent 0 = 0 by simp [logDampedExponent], mul_zero,
      neg_zero, exp_zero, mul_one]
    have h1 : exp (-(((0 : ℕ) : ℝ) - 1) / 2) ≤ exp 1 := exp_le_exp.2 (by norm_num)
    have h2 : ∫ t in {t | (((0 : ℕ) : ℝ) - 1) / (2 * v) < |t|}, |W t| ≤ L :=
      setIntegral_le_integral hW.abs (.of_forall fun _ => abs_nonneg _)
    have h3 : (1 : ℝ) ≤ exp 1 := one_le_exp zero_le_one
    simp only [pieceBound, neg_div] at *
    nlinarith
  · have hk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
    rw [pieceBound, hk]
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    set u := logDampedExponent k
    have hu : 0 ≤ u := logDampedExponent_nonneg hk0
    have hsucc : logDampedExponent ((k + 1 : ℕ) : ℝ) ≤ u + 1 := by
      push_cast
      refine (logDampedExponent_add_le hk0 zero_le_one).trans ?_
      have := logDampedExponent_le_self (zero_le_one (α := ℝ))
      linarith
    have hT : l * u ≤ logDampedExponent ((k : ℝ) / (2 * v)) := by
      have h := logDampedExponent_mul_ge (show (0 : ℝ) ≤ 1 / (2 * v) by positivity) hk0
      rwa [one_div_mul_eq_div] at h
    have hmain : exp (-(c * u)) ≤ exp 1 * exp (-(c * logDampedExponent ((k + 1 : ℕ) : ℝ))) := by
      rw [← exp_add, exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hsucc hc.le]
    calc _ ≤ C₁ * exp (-(c * u)) + exp (-(c * u)) := by
          refine add_le_add ((htail _ (by positivity)).trans
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₁.le)) (exp_le_exp.2 ?_)
          · have h1 : c * u ≤ η / 2 * (l * u) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hu
            nlinarith [mul_le_mul_of_nonneg_left hT (half_pos hη).le]
          · have h1 := logDampedExponent_le_self hk0
            have h2 : c ≤ 1 / 2 := min_le_right _ _
            nlinarith [mul_le_mul h2 h1 hu (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ = (C₁ + 1) * exp (-(c * u)) := by ring
      _ ≤ (C₁ + L + 2) * (exp 1 * exp (-(c * logDampedExponent ((k + 1 : ℕ) : ℝ)))) := by
          refine mul_le_mul (by linarith) hmain (exp_pos _).le (by positivity)
      _ = _ := by ring

/-- For a weight with all moments the piece bound decays faster than every power. -/
theorem tendsto_pow_mul_pieceBound {W : ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (hmom : ∀ k : ℕ, Integrable fun t => |t| ^ k * |W t|) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * pieceBound W v n) atTop (𝓝 0) := by
  set B := ∫ t, |t| ^ (k + 1) * |W t|
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hW : Integrable fun t => |W t| := by simpa using hmom 0
  have htail : Tendsto (fun n : ℕ => (4 * v) ^ (k + 1) * B / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hexp : Tendsto (fun n : ℕ => exp (1 / 2) * (2 ^ k * (((n : ℝ) / 2) ^ k * exp (-((n : ℝ) / 2)))))
      atTop (𝓝 0) := by
    simpa using (((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)).const_mul (2 ^ k)).const_mul
        (exp (1 / 2))
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity) (pieceBound_nonneg W v n))
    ?_ (by simpa using htail.add hexp)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : (n : ℝ) / (4 * v) ≤ ((n : ℝ) - 1) / (2 * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hT0 : 0 < (n : ℝ) / (4 * v) := by positivity
  rw [pieceBound, mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · have hms : MeasurableSet {t : ℝ | ((n : ℝ) - 1) / (2 * v) < |t|} :=
      measurableSet_lt measurable_const measurable_norm
    have h1 : ((n : ℝ) / (4 * v)) ^ (k + 1) * ∫ t in {t | ((n : ℝ) - 1) / (2 * v) < |t|}, |W t|
        ≤ B := by
      rw [← integral_const_mul]
      refine le_trans ?_ (setIntegral_le_integral (s := {t | ((n : ℝ) - 1) / (2 * v) < |t|})
        (hmom (k + 1)) (.of_forall fun _ => by positivity))
      refine setIntegral_mono_on (hW.const_mul _).integrableOn (hmom (k + 1)).integrableOn hms
        fun t ht => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0.le (hT.trans
          (le_of_lt (show _ < |t| from ht))) _) (abs_nonneg _)
    have hn0 : (0 : ℝ) < n := by linarith
    rw [le_div_iff₀ hn0]
    calc (n : ℝ) ^ k * (∫ t in {t | ((n : ℝ) - 1) / (2 * v) < |t|}, |W t|) * n
        = (4 * v) ^ (k + 1) * (((n : ℝ) / (4 * v)) ^ (k + 1) *
            ∫ t in {t | ((n : ℝ) - 1) / (2 * v) < |t|}, |W t|) := by
          rw [← mul_assoc ((4 * v) ^ (k + 1)), ← mul_pow, mul_div_cancel₀ _ (by positivity)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [div_pow, show -(((n : ℝ) - 1) / 2) = 1 / 2 + -((n : ℝ) / 2) by ring, exp_add]
    field_simp

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- The decay weight of an interaction with stretched-exponential decay. -/
noncomputable def flowWeight (c : ℝ) (x y : V) : ℝ :=
  exp (-(c * logDampedExponent (G.dist x y))) / (1 + G.dist x y : ℝ) ^ (G.dim + 2)

/-- Stretched-exponentially small terms on balls have stretched-exponential pair sums. -/
theorem exists_sum_ball_pair_le {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ c' K, 0 < c' ∧ 0 < K ∧ ∀ (Λ : Finset V) (N : ℕ) (x y : V),
      ∑ i ∈ (univ : Finset (Λ × Fin (N + 1))).filter (fun i : Λ × Fin (N + 1) =>
          x ∈ Λ ∩ G.ball i.1 i.2 ∧ y ∈ Λ ∩ G.ball i.1 i.2),
        C * exp (-(c * logDampedExponent ((i.2 : ℕ) : ℝ))) ≤ K * flowWeight G c' x y := by
  obtain ⟨A₁, hA₁, hp₁⟩ := exists_one_add_pow_mul_exp_neg_le (G.dim + 2) (half_pos hc)
  obtain ⟨A₂, hA₂, hp₂⟩ :=
    exists_one_add_pow_mul_exp_neg_le (G.dim + 2) (show 0 < c / 8 by positivity)
  have hsum : Summable fun n : ℕ => ((1 + n : ℝ) ^ 2)⁻¹ := by
    simpa [add_comm] using
      (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two)
  have ht : 0 ≤ ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹ := tsum_nonneg fun _ => by positivity
  refine ⟨c / 8, C * G.growth * A₁ * A₂ * ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹ + 1, by positivity,
    by have := G.growth_nonneg; positivity, fun Λ N x y => ?_⟩
  have hg := G.growth_nonneg
  set D := (G.dist x y : ℝ) with hD
  set s := fun n : Fin (N + 1) =>
    Λ.filter fun z => x ∈ Λ ∩ G.ball z n ∧ y ∈ Λ ∩ G.ball z n with hs
  have hterm : ∀ n : Fin (N + 1), ((s n).card : ℝ) * (C * exp (-(c * logDampedExponent (n : ℕ))))
      ≤ C * G.growth * A₁ * A₂ * flowWeight G (c / 8) x y * ((1 + (n : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro n
    have hW0 : 0 ≤ flowWeight G (c / 8) x y := by unfold flowWeight; positivity
    rcases (s n).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he, card_empty, Nat.cast_zero, zero_mul]; positivity
    simp only [hs, Finset.mem_filter, Finset.mem_inter] at hz
    have hcard : ((s n).card : ℝ) ≤ G.growth * (1 + (n : ℕ) : ℝ) ^ G.dim :=
      G.card_le x n _ fun w hw => by
        simp only [hs, Finset.mem_filter, Finset.mem_inter] at hw
        rw [G.dist_comm]
        exact (G.mem_ball _ _ _).1 hw.2.1.2
    have hdn : D ≤ 2 * (n : ℕ) := by
      have h1 := G.dist_triangle x y z
      have h2 := G.dist_comm x z
      have h3 := (G.mem_ball z n x).1 hz.2.1.2
      have h4 := (G.mem_ball z n y).1 hz.2.2.2
      rw [hD]; exact_mod_cast (show G.dist x y ≤ 2 * (n : ℕ) by omega)
    have hu : logDampedExponent D ≤ 2 * logDampedExponent (n : ℕ) := by
      refine (logDampedExponent_le_logDampedExponent (Nat.cast_nonneg _) hdn).trans ?_
      rw [two_mul, two_mul]
      exact logDampedExponent_add_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsplit : exp (-(c * logDampedExponent (n : ℕ))) ≤
        exp (-(c / 2 * logDampedExponent (n : ℕ))) *
          (exp (-(c / 8 * logDampedExponent D)) * exp (-(c / 8 * logDampedExponent D))) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      nlinarith
    have h5 : exp (-(c / 8 * logDampedExponent D)) * exp (-(c / 8 * logDampedExponent D))
        ≤ A₂ * flowWeight G (c / 8) x y := by
      rw [flowWeight, mul_div_assoc', le_div_iff₀ (by positivity), mul_assoc, mul_comm A₂]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [mul_comm]
      exact hp₂ D (Nat.cast_nonneg _)
    have h6 : (1 + (n : ℕ) : ℝ) ^ G.dim * exp (-(c / 2 * logDampedExponent (n : ℕ)))
        ≤ A₁ * ((1 + (n : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
      exact hp₁ _ (Nat.cast_nonneg _)
    calc ((s n).card : ℝ) * (C * exp (-(c * logDampedExponent (n : ℕ))))
        ≤ G.growth * (1 + (n : ℕ) : ℝ) ^ G.dim * (C * (exp (-(c / 2 * logDampedExponent (n : ℕ))) *
            (A₂ * flowWeight G (c / 8) x y))) := by
          refine mul_le_mul hcard (mul_le_mul_of_nonneg_left ?_ hC) (by positivity) (by positivity)
          exact hsplit.trans (mul_le_mul_of_nonneg_left h5 (exp_pos _).le)
      _ = C * G.growth * A₂ * flowWeight G (c / 8) x y *
            ((1 + (n : ℕ) : ℝ) ^ G.dim * exp (-(c / 2 * logDampedExponent (n : ℕ)))) := by ring
      _ ≤ C * G.growth * A₂ * flowWeight G (c / 8) x y * (A₁ * ((1 + (n : ℕ) : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  calc _ = ∑ n : Fin (N + 1), ((s n).card : ℝ) * (C * exp (-(c * logDampedExponent (n : ℕ)))) := by
        rw [sum_filter, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [← nsmul_eq_mul, ← sum_const, sum_coe_sort Λ (fun z => if x ∈ Λ ∩ G.ball z n ∧
          y ∈ Λ ∩ G.ball z n then C * exp (-(c * logDampedExponent (n : ℕ))) else 0), ← sum_filter]
    _ ≤ ∑ n : Fin (N + 1), C * G.growth * A₁ * A₂ * flowWeight G (c / 8) x y *
          ((1 + (n : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum fun n _ => hterm n
    _ ≤ _ := by
        rw [← mul_sum, add_mul, one_mul, mul_right_comm _ (∑' n : ℕ, _)]
        refine le_add_of_le_of_nonneg ?_ (by unfold flowWeight; positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by unfold flowWeight; positivity)
        rw [Fin.sum_univ_eq_sum_range fun n : ℕ => ((1 + n : ℝ) ^ 2)⁻¹]
        exact hsum.sum_le_tsum _ fun _ _ => by positivity

/-- **Lieb–Robinson bound of the spectral flow.**  The constants depend only on the geometry, the
range, the number of terms at a site, their bound and the weight. -/
theorem exists_norm_commutator_flow_le (R Q : ℕ) {M : ℝ} (hM : 0 ≤ M) {W : ℝ → ℝ} {K η : ℝ}
    (hη : 0 < η) (hW : Integrable W)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A},
      IsLocalNet P → ∀ {ι : Type*} [Fintype ι] (S : ι → Finset V) (anchor : ι → V)
      (h a : ι → ℝ → A) (Λ : Finset V),
      (∀ i, S i ⊆ G.ball (anchor i) R) → (∀ i, S i ⊆ Λ) → (∀ i, anchor i ∈ Λ) →
      (∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i r, h i r ∈ P (S i)) → (∀ i r, IsSelfAdjoint (h i r)) → (∀ i r, ‖h i r‖ ≤ M) →
      (∀ i r, a i r ∈ P (S i)) → (∀ i r, IsSelfAdjoint (a i r)) → (∀ i r, ‖a i r‖ ≤ M) →
      (∀ i, Continuous (h i)) → (∀ i, Continuous (a i)) →
      ∀ (U : ℝ → A) (s : ℝ), U s = 1 → (∀ r, U r ∈ unitary A) →
      (∀ r, HasDerivAt U (generatorField
        (fun r => smearedEvolution W (∑ i, h i r) (∑ i, a i r)) r (U r)) r) →
      ∀ (X Y : Finset V), ∀ b ∈ P X, ∀ B ∈ P Y, ∀ t, |t - s| ≤ 1 →
        ‖(star (U t) * b * U t) * B - B * (star (U t) * b * U t)‖ ≤
          C * ‖b‖ * ‖B‖ * ∑ x ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist x y))) := by
  classical
  obtain ⟨v, Cp, hv, hCp, hpiece⟩ := exists_norm_generatorPiece_le G R Q hM hW
  obtain ⟨c₁, C₁, hc₁, hC₁, hdecay⟩ := exists_pieceBound_le_exp hη hv hW hdec
  obtain ⟨c, Kp, hc, hKp, hpair⟩ := exists_sum_ball_pair_le G hc₁ (mul_nonneg hCp.le hC₁.le)
  obtain ⟨Cv, hCv, hconv⟩ := exists_sum_weight_mul_weight_le G.growth_nonneg G.card_le
    (le_refl (G.dim + 2)) hc.le G.dist_comm G.dist_triangle
  refine ⟨c, 2 * ((exp (2 * Kp * Cv) - 1) / Cv) + 2, hc, ?_, ?_⟩
  · have : 0 ≤ (exp (2 * Kp * Cv) - 1) / Cv :=
      div_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) hCv.le
    linarith
  intro A _ P hP ι _ S anchor h a Λ hS hSΛ hanc hQ hmem hsa hnorm hamem hasa hanorm hhc hac
    U s hU1 hUu hU X Y b hb B hB t ht
  have hexp0 : 0 ≤ (exp (2 * Kp * Cv) - 1) / Cv :=
    div_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) hCv.le
  set E := ∑ x ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist x y))) with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
  by_cases hXY : Disjoint X Y
  swap
  · obtain ⟨x, hx, hxY⟩ := not_disjoint_iff.1 hXY
    have h1 : 1 ≤ E := by
      have h0 : (1 : ℝ) = exp (-(c * logDampedExponent (G.dist x x))) := by
        simp [G.dist_self, logDampedExponent]
      rw [h0]
      exact (single_le_sum (f := fun y => exp (-(c * logDampedExponent (G.dist x y))))
        (fun _ _ => (exp_pos _).le) hxY).trans
        (single_le_sum (f := fun x => ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist x y))))
          (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) hx)
    refine (norm_commutator_le _ _).trans ?_
    have hb' := norm_star_mul_mul_le (hUu t) b
    calc 2 * ‖star (U t) * b * U t‖ * ‖B‖ ≤ 2 * ‖b‖ * ‖B‖ * 1 := by rw [mul_one]; gcongr
      _ ≤ (2 * ((exp (2 * Kp * Cv) - 1) / Cv) + 2) * ‖b‖ * ‖B‖ * E := by
          refine mul_le_mul ?_ h1 zero_le_one (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            (norm_nonneg _)
          linarith
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ Λ, Λ ⊆ G.ball x N :=
    ⟨Λ.sup fun x => Λ.sup (G.dist x), fun x hx z hz => (G.mem_ball _ _ _).2
      ((le_sup (f := G.dist x) hz).trans (le_sup (f := fun x => Λ.sup (G.dist x)) hx))⟩
  have hHsa : ∀ r, IsSelfAdjoint (∑ i, h i r) := fun r => by
    simp [isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq]
  have hHc : Continuous fun r => ∑ i, h i r := continuous_finsetSum _ fun i _ => hhc i
  set Φ : Λ × Fin (N + 1) → ℝ → A := fun i r =>
    generatorPiece G hP W Λ anchor (∑ j, h j r) (fun j => a j r) i.1 i.2 with hΦ
  have hgen : ∀ r, ∑ i, Φ i r = smearedEvolution W (∑ i, h i r) (∑ i, a i r) := fun r => by
    rw [← sum_generatorPiece G (hP := hP) hW (hHsa r) (a := fun j => a j r) hanc hN,
      Fintype.sum_prod_type, ← sum_coe_sort Λ]
    exact sum_congr rfl fun x _ => Fin.sum_univ_eq_sum_range
      (fun n => generatorPiece G hP W Λ anchor (∑ j, h j r) (fun j => a j r) x n) _
  have hΦc : ∀ i, Continuous (Φ i) := by
    intro i
    simp only [hΦ, generatorPiece]
    refine continuous_finsetSum _ fun j _ => ?_
    have hs := continuous_smearedEvolution hW hHc hHsa (hac j)
    generalize (i.2 : ℕ) = m
    cases m with
    | zero => exact (hP.expect _).continuous.comp hs
    | succ n => exact ((hP.expect _).continuous.comp hs).sub ((hP.expect _).continuous.comp hs)
  have hlr := norm_commutator_evolution_le hP.commute (S := fun i => Λ ∩ G.ball i.1 i.2) (Φ := Φ)
    (fun i r => generatorPiece_mem G hW (hHsa r)
      (sum_mem fun j _ => hP.mono (hSΛ j) (hmem j r))
      (fun j => hP.mono (hSΛ j) (hamem j r)) _ _)
    (fun i r => isSelfAdjoint_generatorPiece G (hHsa r) (fun j => hasa j r) _ _) hΦc
    (b := fun i => Cp * C₁ * exp (-(c₁ * logDampedExponent ((i.2 : ℕ) : ℝ))))
    (fun i r => (hpiece hP S anchor (fun j => h j r) (fun j => a j r) Λ hS hQ (fun j => hmem j r)
      (fun j => hsa j r) (fun j => hnorm j r) (fun j => hamem j r) (fun j => hanorm j r) _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdecay _) hCp.le))
    hU1 hUu (fun r => by simpa only [hgen] using hU r)
    (F := flowWeight G c) (fun _ _ => by unfold flowWeight; positivity) hCv hconv hKp.le
    (fun x y => hpair Λ N x y) hXY hb hB t
  refine hlr.trans ?_
  have hF : ∑ x ∈ X, ∑ y ∈ Y, flowWeight G c x y ≤ E :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => div_le_self (exp_pos _).le (one_le_pow₀ (by simp))
  have hgrow : (exp (2 * Kp * Cv * |t - s|) - 1) / Cv ≤ (exp (2 * Kp * Cv) - 1) / Cv :=
    div_le_div_of_nonneg_right (sub_le_sub_right
      (exp_le_exp.2 (mul_le_of_le_one_right (by positivity) ht)) 1) hCv.le
  calc _ ≤ 2 * ‖b‖ * ‖B‖ * ((exp (2 * Kp * Cv) - 1) / Cv * E) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hgrow hF
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) hexp0) (by positivity)
        unfold flowWeight; positivity
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg B)) hE0]

end LatticeDynamics
