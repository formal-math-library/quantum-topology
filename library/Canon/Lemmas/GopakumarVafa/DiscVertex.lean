/-
The framed vertex with a single row in the series of disc amplitudes.
-/
import Canon.Lemmas.GopakumarVafa.DiscSeries
import Canon.Lemmas.Homfly.TorusKnot.InsertionBase
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The one-part framed vertex

The framed product with one part `d`, evaluated at the power sums `p_k = 1 / ς(k)` of `q ^ ρ`, is
the value of the complete function `h_d` at `p_k = ς(k τ d) / ς(k)` divided by `ς(τ d)`.  The
complete function factors by the hook and content formula, so the amplitude is
`d⁻¹ ∏ (d τ + a) / a · x⁻¹` times the framed disc series.

* `GopakumarVafa.completeOfPowerSum_varsigma`: the complete functions at `ς(k a) / ς(k)`.
* `GopakumarVafa.eval_framedProduct_singleton`: the amplitude.
* `GopakumarVafa.coeff_eval_framedProduct_singleton`: its coefficients.
-/

noncomputable section

namespace GopakumarVafa

open Homfly.TorusKnot SymmetricFunction Finset

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- `ς(c)` is `c x` times `sinh (c x / 2) / (c x / 2)`. -/
theorem varsigma_eq_single_mul (c : F) :
    varsigma c = HahnSeries.single 1 c *
      ((PowerSeries.rescale c (sinhc F) : PowerSeries F) : LaurentSeries F) := by
  have hexp : ∀ r : ℚ, PowerSeries.map (algebraMap ℚ F) (PowerSeries.rescale r (PowerSeries.exp ℚ)) =
      PowerSeries.rescale (algebraMap ℚ F r) (PowerSeries.exp F) := fun r => by
    rw [← PowerSeries.rescale_map, PowerSeries.map_exp]
  have h := congrArg (fun s => PowerSeries.rescale c (PowerSeries.map (algebraMap ℚ F) s))
    X_mul_expand_halfSinhc
  simp only [map_mul, map_sub, PowerSeries.map_X, hexp, PowerSeries.rescale_rescale,
    PowerSeries.rescale_X] at h
  rw [one_div, map_neg, neg_mul] at h
  rw [varsigma, expPow, expPow, ← map_sub, Algebra.smul_def, ← h, map_mul, map_mul,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rfl

/-- The complete functions at the power sums `ς(k a) / ς(k)`. -/
theorem completeOfPowerSum_varsigma (a : F) (d : ℕ) :
    completeOfPowerSum (fun k => varsigma ((k : F) * a) / varsigma (k : F)) d =
      ∏ j ∈ range d, varsigma (a + (j : F)) / varsigma ((j + 1 : ℕ) : F) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  cases d with
  | zero => rw [completeOfPowerSum, prod_range_zero]
  | succ n =>
  let u : (LaurentSeries F)ˣ :=
    ⟨halfPow 1, halfPow (-1), halfPow_mul_neg 1, by rw [mul_comm, halfPow_mul_neg]⟩
  let L : (LaurentSeries F)ˣ :=
    ⟨halfPow a, halfPow (-a), halfPow_mul_neg a, by rw [mul_comm, halfPow_mul_neg]⟩
  have hz : ∀ (v : (LaurentSeries F)ˣ) (b : F), (v : LaurentSeries F) = halfPow b →
      ((v⁻¹ : (LaurentSeries F)ˣ) : LaurentSeries F) = halfPow (-b) → ∀ m : ℤ,
      ((v ^ m : (LaurentSeries F)ˣ) : LaurentSeries F) = halfPow ((m : F) * b) := by
    intro v b hv hv' m
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, hv, halfPow_pow, Int.cast_natCast]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hv', halfPow_pow,
        Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul]
  have hu : ∀ m : ℤ, ((u ^ m : (LaurentSeries F)ˣ) : LaurentSeries F) = halfPow ((m : F) * 1) :=
    hz u 1 rfl rfl
  have hL : ∀ m : ℤ, ((L ^ m : (LaurentSeries F)ˣ) : LaurentSeries F) = halfPow ((m : F) * a) :=
    hz L a rfl rfl
  have hbu : ∀ m : ℤ, bracket u m = varsigma (m : F) := fun m => by
    rw [bracket, hu, hu, varsigma_eq_halfPow, Int.cast_neg, mul_one, mul_one]
  have hbL : ∀ m : ℤ, bracket L m = varsigma ((m : F) * a) := fun m => by
    rw [bracket, hL, hL, varsigma_eq_halfPow, Int.cast_neg, neg_mul]
  have hinf : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1 := fun m hm h => by
    refine varsigma_ne_zero (R := F) (a := (m : F)) (Int.cast_ne_zero.2 hm) ?_
    rw [← hbu, bracket, h, zpow_neg, h, inv_one, sub_self]
  set μ := YoungDiagram.ofRowLens [n + 1] (List.pairwise_singleton _ _).sortedGE with hμ
  have hc : μ.colLen 0 = 1 := SmallDiagrams.colLen_eq fun i => by
    rcases i with _ | i <;> simp [hμ, YoungDiagram.mem_ofRowLens]
  have hr : μ.rowLen 0 = n + 1 := SmallDiagrams.rowLen_eq fun j => by
    simp [hμ, YoungDiagram.mem_ofRowLens]
  have h := specializePowerSum_schur_hookContent hinf μ L
  rw [SmallDiagrams.schur_row_eq_X ℚ hc hr, specializePowerSum, MvPolynomial.aeval_X,
    μ.prod_cells_eq_prod_rows hc.le, prod_range_one, hr, prod_div_distrib] at h
  simp only [hbu, hbL, Int.cast_natCast] at h
  rw [h, prod_div_distrib]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [bracket, mul_zpow, mul_zpow, Units.val_mul, Units.val_mul, ← zpow_mul, ← zpow_mul, hL, hL,
      hu, hu, ← halfPow_add, ← halfPow_add, varsigma_eq_halfPow]
    congr 2 <;> push_cast <;> ring
  · rw [← prod_range_reflect (fun j => varsigma ((j + 1 : ℕ) : F))]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < μ.rowLen 0 := hr.symm ▸ mem_range.1 hj
    have hcol : μ.colLen j = 1 := le_antisymm ((μ.colLen_anti 0 j j.zero_le).trans hc.le)
      (YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 hj'))
    rw [YoungDiagram.hookLength, hr, hcol]
    congr 2
    have := mem_range.1 hj
    dsimp only
    omega

/-- **The one-part amplitude of the framed vertex.** -/
theorem eval_framedProduct_singleton {τ : F} (hτ : τ ≠ 0) {d : ℕ} (hd : 0 < d) :
    MvPolynomial.eval (fun j : ℕ => (varsigma ((j + 1 : ℕ) : F))⁻¹)
        (framedProduct τ [(d : ℤ)]) =
      HahnSeries.single (-1 : ℤ)
          ((d : F)⁻¹ * ∏ a ∈ Ico 1 d, ((d : F) * τ + (a : F)) / (a : F)) *
        ((discSeries τ d : PowerSeries F) : LaurentSeries F) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  have hd' : (d : F) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [framedProduct, framedProduct, Int.cast_natCast, vertexOp_apply_one, map_mul,
    MvPolynomial.eval_C, vertexCoeffInt, if_pos (Int.natCast_nonneg d), Int.toNat_natCast,
    vertexCoeff, ringHom_completeOfPowerSum, completeOfPowerSum_congr (p' := fun k =>
      varsigma ((k : F) * (τ * d)) / varsigma (k : F)) (fun k hk => ?_),
    completeOfPowerSum_varsigma]
  swap
  · rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, div_eq_mul_inv,
      Nat.sub_add_cancel hk]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hd
  have hne : ∀ m : ℕ, m ≠ 0 → varsigma (m : F) ≠ 0 := fun m hm =>
    varsigma_ne_zero (Nat.cast_ne_zero.2 hm)
  set N : F := ((n + 1 : ℕ) : F) with hN
  have hone : ∀ c : F, HahnSeries.ofPowerSeries ℤ F (PowerSeries.rescale c (sinhcInv F)) *
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.rescale c (sinhc F)) = 1 := fun c => by
    rw [← map_mul, ← map_mul, mul_comm, sinhc_mul_sinhcInv, map_one, map_one]
  have hfac : ∀ j ∈ range n, varsigma (τ * N + ((j + 1 : ℕ) : F)) /
        varsigma ((j + 1 : ℕ) : F) =
      HahnSeries.C ((N * τ + ((1 + j : ℕ) : F)) / ((1 + j : ℕ) : F)) *
        HahnSeries.ofPowerSeries ℤ F
          (PowerSeries.rescale (N * τ + ((1 + j : ℕ) : F)) (sinhc F) *
            PowerSeries.rescale ((1 + j : ℕ) : F) (sinhcInv F)) := fun j _ => by
    rw [div_eq_iff (hne _ j.succ_ne_zero), mul_comm τ, Nat.add_comm 1 j, varsigma_eq_single_mul,
      varsigma_eq_single_mul ((j + 1 : ℕ) : F), HahnSeries.C_apply]
    rw [map_mul (HahnSeries.ofPowerSeries ℤ F), mul_mul_mul_comm, HahnSeries.single_mul_single,
      zero_add, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), mul_assoc _ _
        (HahnSeries.ofPowerSeries ℤ F (PowerSeries.rescale _ (sinhc F))), hone, mul_one]
  have hlast : (varsigma N)⁻¹ = HahnSeries.single (-1 : ℤ) N⁻¹ *
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.rescale N (sinhcInv F)) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [varsigma_eq_single_mul, mul_mul_mul_comm, HahnSeries.single_mul_single, neg_add_cancel,
      inv_mul_cancel₀ hd', hone, mul_one]
    rfl
  rw [prod_div_distrib, prod_range_succ', prod_range_succ (fun j => varsigma ((j + 1 : ℕ) : F)),
    Nat.cast_zero, add_zero, mul_div_mul_comm, ← prod_div_distrib, prod_congr rfl hfac,
    prod_mul_distrib, div_eq_mul_inv, hlast, ← map_prod (HahnSeries.C : F →+* LaurentSeries F),
    ← map_prod (HahnSeries.ofPowerSeries ℤ F), discSeries, prod_Ico_eq_prod_range,
    prod_Ico_eq_prod_range, Nat.add_sub_cancel, map_mul (HahnSeries.ofPowerSeries ℤ F)]
  set P := ∏ j ∈ range n, (N * τ + ((1 + j : ℕ) : F)) / ((1 + j : ℕ) : F)
  rw [show HahnSeries.single (-1 : ℤ) (N⁻¹ * P) =
      HahnSeries.single (-1 : ℤ) N⁻¹ * HahnSeries.C P by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero]]
  field_simp [varsigma_ne_zero (mul_ne_zero hτ hd')]
  rw [hN]
  ring

/-- The coefficient of `x ^ (n - 1)` of the one-part amplitude, as a polynomial in the part. -/
theorem coeff_eval_framedProduct_singleton {τ : F} (hτ : τ ≠ 0) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (MvPolynomial.eval (fun j : ℕ => (varsigma ((j + 1 : ℕ) : F))⁻¹)
        (framedProduct τ [(d : ℤ)])).coeff ((n : ℤ) - 1) =
      ((d : F)⁻¹ * ∏ a ∈ Ico 1 d, ((d : F) * τ + (a : F)) / (a : F)) *
        (discPoly τ n).eval (d : F) := by
  rw [eval_framedProduct_singleton hτ hd, HahnSeries.coeff_single_mul,
    show (n : ℤ) - 1 - -1 = (n : ℤ) by ring, LaurentSeries.coeff_coe_powerSeries,
    coeff_discSeries]

end GopakumarVafa
