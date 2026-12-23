/-
All derivatives of the solutions near a connection over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.StripOrders

/-!
# All derivatives of solutions near a connection

Let `A` be a connection over the cylinder of a closed three-manifold, with bounded derivatives of
all orders.  The bounded solutions of the equation near `A` have bounded derivatives of all orders
too, with bounds that depend on those of `A` and on the bound of the solution alone.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_orderSize_le_of_isNearSolution`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Bounds of the derivatives of lower order and of the highest one, in one inequality. -/
private theorem exists_root (m : ℕ) (b : ℝ≥0) : ∃ R : ℝ≥0, 1 ≤ R ∧ R ^ m ≤ 1 + b ∧
    ∀ (K : ℝ≥0) (g : ℕ → ℝ≥0∞), 1 ≤ K → (∀ i < m, g i ≤ K) → g 0 ≤ K → g m ≤ b →
      ∀ i ≤ m, g i ≤ K * R ^ i := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, le_rfl, by simp, fun K g _ _ h0 _ i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    simpa using h0
  have h1 : (b ^ (m⁻¹ : ℝ)) ^ m = b := NNReal.rpow_inv_natCast_pow b hm
  refine ⟨max 1 (b ^ (m⁻¹ : ℝ)), le_max_left _ _, ?_, fun K g hK h _ hb i hi => ?_⟩
  · rcases max_choice (1 : ℝ≥0) (b ^ (m⁻¹ : ℝ)) with h | h <;> rw [h]
    · simp
    · rw [h1]
      exact le_add_self
  · rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
    rcases hi.lt_or_eq with hi | rfl
    · exact (h i hi).trans (ENNReal.coe_le_coe.2
        (le_mul_of_one_le_right' (one_le_pow₀ (le_max_left _ _))))
    · have h2 := pow_le_pow_left' (le_max_right (1 : ℝ≥0) (b ^ (i⁻¹ : ℝ))) i
      rw [h1] at h2
      exact hb.trans (ENNReal.coe_le_coe.2 (h2.trans (le_mul_of_one_le_left' hK)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

variable [I.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
private theorem isParallel_headForm_values (F : QuaternionBundle T) :
    IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
  F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm

variable (S : SliceTerm F)

/-- **Slice terms**: their derivatives on a slice. -/
private theorem exists_orderSize_slice_le (m : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ B,
    F.cylinder.IsConnection B → ∀ (t : ℝ) (R : ℝ≥0), 1 ≤ R →
      (∀ i ≤ m, ∀ y, F.cylinder.forms.orderSize i B (t, y) ≤ K * R ^ i) → ∀ y,
        F.cylinder.values.orderSize m
          (fun p => headForm 3 ℍ[ℝ] (S.toFun (timeSlice B p.1) p.2)) (t, y) ≤ C * R ^ m := by
  obtain ⟨C, hC⟩ := S.orderSize_le m
  set L := max 1 (K * S.bound)
  refine ⟨C * L ^ m, fun B hB t R hR h y => ?_⟩
  have hB' := hB.isConnectionPath_timeSlice
  refine ((isParallel_headForm_values F).orderSize_le (fun v => (norm_headForm v).le) m
    (S.isConnectionPath hB').isSmooth (t, y)).trans
      ((hC _ t y (L * R) hB' (one_le_mul (le_max_left _ _) hR) fun i hi him => ?_).trans_eq ?_)
  · refine (S.majorant_le (c := K * R ^ i) (fun z => ?_) y).trans ?_
    · refine (F.toMetricBundle.isParallel_tailForm.orderSize_le norm_tailForm_le i hB.1
        (t, z)).trans ((h i him z).trans_eq ?_)
      push_cast
      rfl
    · rw [← ENNReal.coe_mul, ← ENNReal.coe_pow, ENNReal.coe_le_coe, mul_right_comm, mul_pow]
      exact mul_le_mul' ((le_max_right _ _).trans
        (le_self_pow (le_max_left _ _) (by omega))) le_rfl
  · push_cast
    ring

/-- **One order of the equation**: its terms are bounded by the derivatives of the solution. -/
private theorem exists_orderSize_equation_le (m : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ A a,
    F.cylinder.IsConnection A → S.IsNearSolution A a → ∀ (t : ℝ) (b : ℝ≥0),
      (∀ i ≤ m, ∀ y, F.cylinder.forms.orderSize i A (t, y) ≤ K) →
      (∀ i < m, ∀ y, F.cylinder.forms.orderSize i a (t, y) ≤ K) →
      (∀ y, F.cylinder.forms.orderSize 0 a (t, y) ≤ K) →
      (∀ y, F.cylinder.forms.orderSize m a (t, y) ≤ b) → ∀ y, F.cylinder.values.orderSize m
        (fun p => ∑ j, valueSymbol ℍ[ℝ] j (F.cylinder.forms.deriv j a p)) (t, y) ≤
          C * (1 + b) := by
  set L := max 1 K
  obtain ⟨C, hC⟩ := F.cylinder.isParallelPairing_formBracket.exists_orderSize_le m
  obtain ⟨D, hD⟩ := exists_orderSize_slice_le S m (2 * L)
  refine ⟨2 * (C * L * L) + 2 * D, fun A a hA ha t b hAK haK ha0 hab y => ?_⟩
  obtain ⟨R, hR, hRb, hRK⟩ := exists_root m b
  have hKL : (K : ℝ≥0∞) ≤ L := ENNReal.coe_le_coe.2 (le_max_right _ _)
  have hR' : (1 : ℝ≥0∞) ≤ R := ENNReal.one_le_coe_iff.2 hR
  have h1 (z : N) (i : ℕ) (hi : i ≤ m) : F.cylinder.forms.orderSize i a (t, z) ≤ L * R ^ i :=
    hRK L (fun i => F.cylinder.forms.orderSize i a (t, z)) (le_max_left _ _)
      (fun i hi => (haK i hi z).trans hKL) ((ha0 z).trans hKL) (hab z) i hi
  have h2 (z : N) (i : ℕ) (hi : i ≤ m) : F.cylinder.forms.orderSize i A (t, z) ≤ L * R ^ i :=
    ((hAK i hi z).trans hKL).trans (le_mul_of_one_le_right' (one_le_pow₀ hR'))
  have hAa := hA.add ha.isConnection
  have h3 := hC A a hA.1 ha.isConnection.1 (t, y) R L L hR' (h2 y) (h1 y)
  have h4 := hC a a ha.isConnection.1 ha.isConnection.1 (t, y) R L L hR' (h1 y) (h1 y)
  have h5 := hD A hA t R hR (fun i hi z => (h2 z i hi).trans ?_) y
  have h6 := hD (A + a) hAa t R hR (fun i hi z => (MetricBundle.orderSize_add_le i hA.1
    ha.isConnection.1 (t, z)).trans ((add_le_add (h2 z i hi) (h1 z i hi)).trans_eq ?_)) y
  rotate_left
  · push_cast
    ring
  · rw [ENNReal.coe_mul, mul_assoc]
    exact le_mul_of_one_le_left' (by norm_num)
  have hs := F.cylinder.isParallelPairing_formBracket
  have hX : F.cylinder.values.IsSmooth fun p => formBracket (A p) (a p) :=
    hs.isSmooth hA.1 ha.isConnection.1
  have hY : F.cylinder.values.IsSmooth fun p => formBracket (a p) (a p) :=
    hs.isSmooth ha.isConnection.1 ha.isConnection.1
  have hZ (B : ℝ × N → FormSpace) (hB : F.cylinder.IsConnection B) :=
    (isParallel_headForm_values F).isSmooth
      (S.isConnectionPath hB.isConnectionPath_timeSlice).isSmooth
  have h7 : (fun p => ∑ j, valueSymbol ℍ[ℝ] j (F.cylinder.forms.deriv j a p)) = fun p =>
      (-1 : ℝ) • ((formBracket (A p) (a p) + (1 / 2 : ℝ) • formBracket (a p) (a p)) +
        (headForm 3 ℍ[ℝ] (S.toFun (timeSlice (A + a) p.1) p.2) +
          (-1 : ℝ) • headForm 3 ℍ[ℝ] (S.toFun (timeSlice A p.1) p.2))) := funext fun p => by
    rw [ha.sum_deriv_eq, map_sub, neg_one_smul, neg_one_smul, sub_eq_add_neg]
  have h8 : ‖(-1 : ℝ)‖ₑ = 1 := by simp
  have h9 : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    norm_num
  rw [h7, MetricBundle.orderSize_const_smul m
    ((hX.add (hY.const_smul _)).add ((hZ _ hAa).add ((hZ A hA).const_smul _))), h8, one_mul]
  refine (MetricBundle.orderSize_add_le m (hX.add (hY.const_smul _))
    ((hZ _ hAa).add ((hZ A hA).const_smul _)) _).trans ((add_le_add
      (MetricBundle.orderSize_add_le m hX (hY.const_smul _) _)
      (MetricBundle.orderSize_add_le m (hZ _ hAa) ((hZ A hA).const_smul _) _)).trans ?_)
  rw [MetricBundle.orderSize_const_smul m hY, MetricBundle.orderSize_const_smul m (hZ A hA), h8,
    one_mul]
  refine (add_le_add (add_le_add h3 ((mul_le_of_le_one_left' h9).trans h4))
    (add_le_add h6 h5)).trans ?_
  rw [← two_mul, ← two_mul]
  have h10 : (R : ℝ≥0∞) ^ m ≤ 1 + b := by exact_mod_cast hRb
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h10)
  push_cast
  ring

/-- **All derivatives of solutions near a connection** with bounded derivatives. -/
theorem SliceTerm.exists_orderSize_le_of_isNearSolution [T2Space N] [CompactSpace N] (m : ℕ)
    (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ A a, F.cylinder.IsConnection A →
      (∀ i ≤ m, ∀ p, F.cylinder.forms.orderSize i A p ≤ K) → S.IsNearSolution A a →
        (∀ p, ‖a p‖ ≤ K) → ∀ p, F.cylinder.forms.orderSize m a p ≤ C := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    choose! C hC using ih
    set L := K + ∑ i ∈ Finset.range m, C i
    choose D hD using fun i => exists_orderSize_equation_le S i L
    set M := ∑ i ∈ Finset.range (m + 1), D i
    obtain ⟨B, hB⟩ := F.toMetricBundle.exists_orderSize_le_strip m M
    set v : ℝ := K ^ 2 * (2 * T.volume.real univ)
    have hv (t : ℝ) : T.cylinder.volume (Ioo (t - 1) (t + 1) ×ˢ univ) = 2 * T.volume univ := by
      rw [T.volume_cylinder, Measure.prod_prod, Real.volume_Ioo, add_sub_sub_cancel,
        one_add_one_eq_two, ENNReal.ofReal_ofNat]
    refine ⟨B * (M + (√v).toNNReal), fun A a hA hAK ha haK p => ?_⟩
    have ha0 (p : ℝ × N) : F.cylinder.forms.orderSize 0 a p ≤ K := by
      rw [MetricBundle.orderSize_zero, ← ofReal_norm]
      exact ENNReal.ofReal_le_of_le_toReal (haK p)
    rw [ENNReal.coe_mul]
    refine hB a p.1 _ ha.isConnection.1 (fun i hi s _ b hb y => ?_) ?_ p.2
    · have hiM : D i ≤ M := Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have hKL : (K : ℝ≥0∞) ≤ L := ENNReal.coe_le_coe.2 le_self_add
      refine (hD i A a hA ha s b (fun j hj z => (hAK j (hj.trans hi) _).trans hKL)
        (fun j hj z => ?_) (fun z => (ha0 _).trans hKL) hb y).trans ?_
      · have hj' := hj.trans_le hi
        refine (hC j hj' A a hA (fun k hk => hAK k (hk.trans hj'.le)) ha haK _).trans
          (ENNReal.coe_le_coe.2 ?_)
        exact (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_range.2 hj')).trans
          le_add_self
      · rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
          ← ENNReal.coe_add, ENNReal.coe_le_coe, mul_add, mul_one, add_comm]
        exact add_le_add (mul_le_mul' hiM le_rfl) (hiM.trans le_self_add)
    · refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := K ^ 2) ?_
        fun q _ => ?_).trans ?_)
      · rw [hv]
        exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _)
      · rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (haK q) 2
      · have h1 : (K : ℝ) ^ 2 * T.cylinder.volume.real (Ioo (p.1 - 1) (p.1 + 1) ×ˢ univ) = v := by
          rw [measureReal_def, hv, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
          rfl
        rw [h1, NNReal.coe_add, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
        exact (Real.sq_sqrt (by positivity)).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left M.coe_nonneg) 2)

end FurtherProofs.InstantonKnot
