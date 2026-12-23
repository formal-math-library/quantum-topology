/-
Partitions of unity on a solid torus by functions with small supports.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisAverage

/-!
# Partitions of unity with small supports

The points `(t, y)` with `t` between zero and five times `π` and `y` in the unit disc have
partitions of unity by functions with supports in balls of any given radius.  The number of the
functions and their derivatives are bounded by powers of the inverse of the radius.

## Main result

* `FurtherProofs.InstantonKnot.exists_small_partition`.
-/

open scoped ContDiff NNReal
open Set Metric GaugeAnalysis.TorusTrajectory

namespace FurtherProofs.InstantonKnot

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The bump `S (t + 1) - S t`, `S` the smooth transition. -/
private noncomputable def unitBump (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) - Real.smoothTransition t

/-- The bump is smooth. -/
private theorem contDiff_unitBump : ContDiff ℝ ∞ unitBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub Real.smoothTransition.contDiff

/-- The bump is supported in `[-1, 1]`. -/
private theorem unitBump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : unitBump t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [unitBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1),
      Real.smoothTransition.one_of_one_le h, sub_self]
  · rw [unitBump, Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0), sub_self]

/-- The translates of the bump by the integers have the sum one. -/
theorem sum_unitBump {M : ℕ} {x : ℝ} (h : |x| ≤ M) :
    ∑ a : Fin (2 * M + 1), unitBump (x - (a - M)) = 1 := by
  have h' := abs_le.1 h
  rw [← Finset.sum_range fun a : ℕ => unitBump (x - (a - M))]
  have e (a : ℕ) : unitBump (x - (a - M)) = Real.smoothTransition (x - (a - M) + 1) -
      Real.smoothTransition (x - ((a + 1 : ℕ) - M) + 1) := by
    rw [unitBump]
    congr 2
    push_cast
    ring
  simp only [e]
  rw [Finset.sum_range_sub' fun a : ℕ => Real.smoothTransition (x - (a - M) + 1),
    Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos, sub_zero]
  · push_cast
    linarith [h'.2]
  · push_cast
    linarith [h'.1]

/-- The product of three bumps. -/
noncomputable def cubeBump (z : ℝ × E2) : ℝ := unitBump z.1 * unitBump (z.2 0) * unitBump (z.2 1)

/-- The product is smooth. -/
theorem contDiff_cubeBump : ContDiff ℝ ∞ cubeBump := by
  have h (i : Fin 2) : ContDiff ℝ ∞ fun z : ℝ × E2 => unitBump (z.2 i) :=
    contDiff_unitBump.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)
  exact ((contDiff_unitBump.comp contDiff_fst).mul (h 0)).mul (h 1)

/-- The product vanishes away from zero. -/
theorem tsupport_cubeBump_subset : tsupport cubeBump ⊆ closedBall 0 2 := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  have h {x : ℝ} (hx : unitBump x ≠ 0) : |x| ≤ 1 := (not_le.1 fun h => hx (unitBump_eq_zero h)).le
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hz)
  obtain ⟨h₀, h₁⟩ := mul_ne_zero_iff.1 h₁
  have e₁ := abs_le.1 (h h₁)
  have e₂ := abs_le.1 (h h₂)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ((h h₀).trans one_le_two) (abs_le_of_sq_le_sq' ?_ zero_le_two).2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith

/-- The derivatives of the product are bounded. -/
theorem exists_norm_iteratedFDeriv_cubeBump_le (m : ℕ) :
    ∃ C : ℝ≥0, ∀ z, ‖iteratedFDeriv ℝ m cubeBump z‖₊ ≤ C := by
  have h : HasCompactSupport cubeBump :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) tsupport_cubeBump_subset
  obtain ⟨C, hC⟩ := (contDiff_cubeBump.continuous_iteratedFDeriv
    (mod_cast le_top)).bounded_above_of_compact_support (h.iteratedFDeriv m)
  exact ⟨C.toNNReal, fun z => NNReal.coe_le_coe.1 ((hC z).trans (Real.le_coe_toNNReal C))⟩

/-- **Partitions of unity with small supports.** -/
theorem exists_small_partition : ∃ C : ℕ → ℝ≥0, ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 →
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℝ × EuclideanSpace ℝ (Fin 2))
      (e : κ → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ), Fintype.card κ * δ ^ 3 ≤ C 0 ∧
      (∀ i, ContDiff ℝ ∞ (e i) ∧ tsupport (e i) ⊆ ball (c i) δ) ∧
      (∀ i m z, ‖iteratedFDeriv ℝ m (e i) z‖₊ * δ ^ m ≤ C m) ∧
      ∀ z ∈ Icc 0 (5 * Real.pi) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∑ i, e i z = 1 := by
  choose B hB using exists_norm_iteratedFDeriv_cubeBump_le
  refine ⟨fun m => max (170 ^ 3) ((4 : ℝ≥0) ^ m * B m), fun δ hδ hδ1 => ?_⟩
  have hδ' : (0 : ℝ) < δ := hδ
  let M := ⌈20 * Real.pi / δ⌉₊
  let c : Fin (2 * M + 1) × Fin (2 * M + 1) × Fin (2 * M + 1) → ℝ × E2 := fun i =>
    ((δ / 4) * (i.1 - M), !₂[(δ / 4) * (i.2.1 - M), (δ / 4) * (i.2.2 - M)])
  let e := fun i z => cubeBump ((4 / (δ : ℝ)) • (z - c i))
  refine ⟨_, inferInstance, c, e, ?_, fun i => ⟨?_, ?_⟩, fun i m z => ?_, fun z hz => ?_⟩
  · refine le_max_of_le_left ?_
    have h₁ : ((2 * M + 1 : ℕ) : ℝ≥0) * δ ≤ 170 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have h₂ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * Real.pi / δ)).le
      have h₃ : (M : ℝ) * δ ≤ 20 * Real.pi + δ := by
        calc (M : ℝ) * δ ≤ (20 * Real.pi / δ + 1) * δ := by gcongr
          _ = _ := by field_simp
      have h₄ : (δ : ℝ) ≤ 1 := hδ1
      linarith [Real.pi_le_four]
    calc (Fintype.card _ : ℝ≥0) * δ ^ 3 = (((2 * M + 1 : ℕ) : ℝ≥0) * δ) ^ 3 := by
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
      _ ≤ 170 ^ 3 := by gcongr
  · exact contDiff_cubeBump.comp (by fun_prop)
  · refine (closure_minimal (fun z hz => ?_) (isClosed_closedBall (x := c i) (ε := δ / 2))).trans
      (closedBall_subset_ball (half_lt_self hδ'))
    have h := mem_closedBall_zero_iff.1 (tsupport_cubeBump_subset (subset_tsupport _ hz))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hδ'] at h
    rw [mem_closedBall, dist_eq_norm]
    linarith
  · refine le_max_of_le_right ?_
    have h₁ : iteratedFDeriv ℝ m (e i) z =
        (4 / (δ : ℝ)) ^ m • iteratedFDeriv ℝ m cubeBump ((4 / (δ : ℝ)) • (z - c i)) := by
      rw [iteratedFDeriv_comp_sub m (c i) z (f := fun z => cubeBump ((4 / (δ : ℝ)) • z)),
        iteratedFDeriv_comp_const_smul _ (contDiff_cubeBump.of_le (mod_cast le_top))]
    rw [h₁, ← NNReal.coe_le_coe]
    push_cast
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (by positivity), div_pow]
    calc 4 ^ m / (δ : ℝ) ^ m * ‖iteratedFDeriv ℝ m cubeBump ((4 / (δ : ℝ)) • (z - c i))‖ * δ ^ m
        = 4 ^ m * ‖iteratedFDeriv ℝ m cubeBump ((4 / (δ : ℝ)) • (z - c i))‖ := by field_simp
      _ ≤ _ := by
        gcongr
        exact hB m _
  · have hM : 20 * Real.pi / δ ≤ M := Nat.le_ceil _
    have h₀ (i) : e i z = unitBump (4 / δ * z.1 - (i.1 - M)) *
        (unitBump (4 / δ * z.2 0 - (i.2.1 - M)) * unitBump (4 / δ * z.2 1 - (i.2.2 - M))) := by
      have h (x y : ℝ) : 4 / (δ : ℝ) * (x - δ / 4 * y) = 4 / δ * x - y := by field_simp
      simp [e, c, cubeBump, h, mul_assoc]
    have h {x : ℝ} (hx : |x| ≤ 5 * Real.pi) : |4 / δ * x| ≤ M := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 4 / (δ : ℝ) * |x| ≤ 4 / δ * (5 * Real.pi) := by gcongr
        _ = 20 * Real.pi / δ := by ring
        _ ≤ M := hM
    have h₁ (i) : |z.2 i| ≤ 5 * Real.pi := by
      have h₂ : ‖z.2 i‖ ≤ 1 := (PiLp.norm_apply_le z.2 i).trans (mem_closedBall_zero_iff.1 hz.2)
      exact h₂.trans (by linarith [Real.two_le_pi])
    simp only [h₀, Fintype.sum_prod_type, ← Finset.mul_sum, sum_unitBump (h (h₁ _)), mul_one]
    exact sum_unitBump (h ((abs_of_nonneg hz.1.1).trans_le hz.1.2))

end FurtherProofs.InstantonKnot
