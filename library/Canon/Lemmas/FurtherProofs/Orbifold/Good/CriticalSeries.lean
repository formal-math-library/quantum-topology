/-
Small series of directions do not change the critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CriticalSet
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Series

/-!
# The critical connections for a series of directions

Let all critical connections of a perturbed Chern-Simons function be regular.  If a series of terms
which vanish near them is added to the perturbation, and its coefficients are small, then the
critical connections are the same, and they are still regular.  The neighbourhoods where the terms
vanish may shrink.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_forall_isSeries`: small coefficients.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S Q W : SliceTerm F} {R : ℕ → SliceTerm F} {c : ℕ → ℝ}
  {A X a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [I.Boundaryless] [T2Space N] in
/-- The derivative of a direction vanishes at the critical connections. -/
theorem IsDirection.deriv_eq_zero (hQ : S.IsDirection Q) (hX : S.IsCritical X)
    (ha : F.IsConnection a) : Q.deriv X a = 0 := by
  obtain ⟨r, hr, h⟩ := hQ.exists_toFun_eq_zero
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  simp only [norm_norm] at hK
  have hc : Continuous fun s : ℝ => |s| * K := by fun_prop
  funext x
  refine (Q.hasDerivAt_line hX.1 ha x).unique
    ((hasDerivAt_const (0 : ℝ) (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).congr_of_eventuallyEq ?_)
  filter_upwards [(hc.tendsto 0).eventually_le_const (by simpa using hr)] with s hs
  rw [h X _ hX (hX.1.add (ha.const_smul s)) fun y => ?_, Pi.zero_apply]
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hK y (mem_univ y)) (norm_nonneg s)).trans hs

omit [T2Space N] in
/-- The extended Hessian at the critical connections stays the same. -/
private theorem hessian_add_series (hW : IsSeries R c W) (hR : ∀ i, S.IsDirection (R i))
    (hX : S.IsCritical X) : (S + W).hessian hX.1 = S.hessian hX.1 :=
  hessian_congr hX.1 fun u => add_eq_left.2 (funext fun x =>
    (hW.hasSum_deriv x hX.1 (isConnection_snd u)).unique
      (by simp [(hR _).deriv_eq_zero hX (isConnection_snd u), hasSum_zero]))

/-- **Small series of directions** do not change the critical connections, and these stay
regular. -/
theorem IsRegular.exists_forall_isSeries [ConnectedSpace N] (hS : S.IsRegular)
    (hR : ∀ i, S.IsDirection (R i)) : ∃ B : ℕ → ℝ≥0, ∀ (c : ℕ → ℝ) (W : SliceTerm F),
      IsSeries R c W → ∑' i, ‖c i‖ₑ * B i ≤ 1 →
        (S + W).IsRegular ∧ ∀ X, (S + W).IsCritical X ↔ S.IsCritical X := by
  choose r hr0 hr using fun i => (hR i).exists_toFun_eq_zero
  obtain ⟨δ, hδ, C, hC, h⟩ := S.exists_norm_sub_le_gradient hS
  refine ⟨fun i => (R i).bound * (δ⁻¹ + 2 * C / r i).toNNReal, fun c W hW hc => ?_⟩
  -- sizes of the new term
  have hle {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) {m : ℝ} (hm : 0 ≤ m)
      (h1 : ∀ i x, ‖(R i).toFun A x‖ ≤ m * ((R i).bound * (δ⁻¹ + 2 * C / r i))) (x : N) :
      ‖W.toFun A x‖ ≤ m := by
    have h2 : ‖W.toFun A x‖ₑ ≤ ENNReal.ofReal m := by
      rw [← (hW.hasSum_toFun x hA).tsum_eq]
      refine enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum fun i => ?_).trans
        ((ENNReal.tsum_mul_left (a := ENNReal.ofReal m)).trans_le (mul_le_of_le_one_right' hc)))
      rw [enorm_smul, mul_left_comm]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_norm, ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal (p := (R i).bound),
        ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm]
      exact ENNReal.ofReal_le_ofReal (h1 i x)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hm] at h2
  have hb {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (i : ℕ) (x : N) :
      ‖(R i).toFun A x‖ ≤ (R i).bound := NNReal.coe_le_coe.2 (enorm_le_coe.1 ((R i).enorm_le x hA))
  have h3 (X) (hX : (S + W).IsCritical X) : S.IsCritical X := by
    have h5 (x : N) : S.gradient X x = -W.toFun X x := PiLp.ext fun i => by
      rw [gradient_apply, PiLp.neg_apply, eq_neg_iff_add_eq_zero, add_assoc]
      exact hX.2 i x
    have h6 (k : ℕ) (x : N) : ‖S.gradient X x‖ ≤ δ * (1 / 2) ^ k := by
      induction k generalizing x with
      | zero =>
        rw [h5, norm_neg, pow_zero, mul_one]
        refine hle hX.1 hδ.le (fun i x => (hb hX.1 i x).trans ?_) x
        have h7 : 0 ≤ δ * ((R i).bound * (2 * C / r i)) := by
          have := hr0 i
          positivity
        calc ((R i).bound : ℝ) = δ * ((R i).bound * δ⁻¹) := by field_simp
          _ ≤ _ := by nlinarith
      | succ k ih =>
        have hk : δ * (1 / 2) ^ k ≤ δ :=
          mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
        obtain ⟨Y, hY, g, hg, hXY⟩ := h X hX.1 _ hk ih
        rw [h5, norm_neg]
        refine hle hX.1 (by positivity) (fun i x => ?_) x
        rcases le_or_gt (C * (δ * (1 / 2) ^ k)) (r i) with h7 | h7
        · rw [toFun_eq_zero_of_gaugeTransform hX.1 hg
            (hr i Y _ hY (hX.1.gaugeTransform hg) fun x => (hXY x).trans h7), Pi.zero_apply,
            norm_zero]
          have := hr0 i
          positivity
        · refine (hb hX.1 i x).trans ?_
          have h8 : 1 ≤ C * (δ * (1 / 2) ^ k) / r i := (one_le_div (hr0 i)).2 h7.le
          have h9 : 0 ≤ δ * (1 / 2) ^ (k + 1) * ((R i).bound * δ⁻¹) := by positivity
          calc ((R i).bound : ℝ) ≤ (R i).bound * (C * (δ * (1 / 2) ^ k) / r i) :=
                le_mul_of_one_le_right (NNReal.coe_nonneg _) h8
            _ = δ * (1 / 2) ^ (k + 1) * ((R i).bound * (2 * C / r i)) := by ring
            _ ≤ _ := by nlinarith
    have h7 : Tendsto (fun k : ℕ => δ * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul δ
    exact S.isCritical_iff.2 ⟨hX.1, fun x => norm_le_zero_iff.1 (ge_of_tendsto' h7 fun k =>
      h6 k x)⟩
  have h4 (X) (hX : S.IsCritical X) : W.toFun X = 0 := hW.toFun_eq_zero hX.1 fun i =>
    hr i X X hX hX.1 fun x => by simp [(hr0 i).le]
  refine ⟨fun X hX u hu => hS X (h3 X hX) u
    ((LinearMap.congr_fun (hessian_add_series hW hR (h3 X hX)) u).symm.trans hu),
    fun X => ⟨h3 X, fun hX => ⟨hX.1, fun i x => ?_⟩⟩⟩
  have h5 : (S + W).toFun X = S.toFun X := (congrArg (S.toFun X + ·) (h4 X hX)).trans (add_zero _)
  rw [h5]
  exact hX.2 i x

end FurtherProofs.Orbifold.SliceTerm
