/-
A priori bounds in `L⁴` for quadratic equations with an operator of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Cutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Local.DerivativeBound
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.MorreyGauge
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Fourth powers of the derivatives

A function on Euclidean four-space which is small in `L⁵` and satisfies a quadratic inequality for
an operator of Dirac type has derivatives in `L⁴` on smaller balls.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_twenty_le`: an inequality of Sobolev.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_eLpNorm_sqrt_gradSq_le`: the bound in `L⁴`.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The length of the derivative is at most the sum of the lengths of the partial derivatives. -/
theorem sqrt_gradSq_le (a : E₄ → V) (x : E₄) : √(gradSq a x) ≤ ∑ j, ‖pd j a x‖ := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  simp only [gradSq, Fin.sum_univ_four]
  have h (j) := norm_nonneg (pd j a x)
  nlinarith [mul_nonneg (h 0) (h 1), mul_nonneg (h 0) (h 2), mul_nonneg (h 0) (h 3),
    mul_nonneg (h 1) (h 2), mul_nonneg (h 1) (h 3), mul_nonneg (h 2) (h 3)]

/-- **Sobolev's inequality** for functions with support in a ball and derivatives in `L⁴`. -/
theorem exists_eLpNorm_twenty_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) : ∃ S : ℝ≥0, ∀ b : E₄ → V, ContDiff ℝ 1 b → tsupport b ⊆ ball 0 R →
      eLpNorm b 20 volume ≤ S * eLpNorm (fun x => √(gradSq b x)) 4 volume := by
  set v : ℝ≥0 := (volume (ball (0 : E₄) R)).toNNReal ^ (1 / 20 : ℝ) with hv
  refine ⟨eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E₄) (10 / 3 : ℝ≥0) * v,
    fun b hb hbs => ?_⟩
  have hc : HasCompactSupport b := (isCompact_closedBall (0 : E₄) R).of_isClosed_subset
    (isClosed_tsupport b) (hbs.trans ball_subset_closedBall)
  have h103 : (1 : ℝ≥0) ≤ 10 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E₄) hb hc
    (p := 10 / 3) (p' := 20) h103 (by simp) (by simp; norm_num)
  set g : E₄ → ℝ := fun x => √(gradSq b x)
  have h2 : eLpNorm g (10 / 3 : ℝ≥0) volume ≤ v * eLpNorm g 4 volume := by
    have hs : Function.support g ⊆ ball 0 R := fun x hx => by
      by_contra h
      exact hx (by simp [g, gradSq_eq_zero_of_notMem fun h' => h (hbs h')])
    rw [← eLpNorm_restrict_eq_of_support_subset (p := (10 / 3 : ℝ≥0)) hs,
      ← eLpNorm_restrict_eq_of_support_subset (p := 4) hs, mul_comm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 4) ?_
      (continuous_gradSq hb).sqrt.aestronglyMeasurable).trans_eq ?_
    · rw [← ENNReal.coe_ofNat, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      norm_num
    · rw [Measure.restrict_apply_univ, hv, ENNReal.coe_rpow_of_nonneg _ (by norm_num),
        ENNReal.coe_toNNReal measure_ball_lt_top.ne]
      congr 2
      rw [ENNReal.coe_toReal]
      push_cast
      norm_num
  refine h1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact (eLpNorm_mono_real fun x => Real.le_sqrt_of_sq_le (norm_sq_le_sum_single _)).trans h2

/-- The derivatives of a product with a cut-off function, from the derivatives of the function. -/
theorem mul_sqrt_gradSq_le {χ : E₄ → ℝ} {a : E₄ → V} {x : E₄} {m : ℝ} (hχ : DifferentiableAt ℝ χ x)
    (ha : DifferentiableAt ℝ a x) (h0 : 0 ≤ χ x) (hm : 0 ≤ m) (hχm : gradSq χ x ≤ m ^ 2) :
    χ x * √(gradSq a x) ≤ 2 * √(gradSq (fun y => χ y • a y) x) + 2 * m * ‖a x‖ := by
  set b : E₄ → V := fun y => χ y • a y
  have h1 (i) : χ x ^ 2 * ‖pd i a x‖ ^ 2 ≤
      2 * ‖pd i b x‖ ^ 2 + 2 * (‖pd i χ x‖ ^ 2 * ‖a x‖ ^ 2) := by
    have h2 : χ x • pd i a x = pd i b x - pd i χ x • a x := by
      rw [pd_smul hχ ha, add_sub_cancel_left]
    have h3 := norm_sub_le (pd i b x) (pd i χ x • a x)
    rw [← h2, norm_smul, norm_smul, Real.norm_of_nonneg h0] at h3
    rw [← mul_pow, ← mul_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2,
      sq_nonneg (‖pd i b x‖ - ‖pd i χ x‖ * ‖a x‖)]
  have h2 : (χ x * √(gradSq a x)) ^ 2 ≤ 2 * gradSq b x + 2 * (gradSq χ x * ‖a x‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (gradSq_nonneg a x)]
    simp only [gradSq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h1 i
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h2.trans ?_
  have h3 := Real.sq_sqrt (gradSq_nonneg b x)
  have h4 := mul_le_mul_of_nonneg_right hχm (sq_nonneg ‖a x‖)
  have h5 : 0 ≤ √(gradSq b x) * (m * ‖a x‖) := by positivity
  nlinarith [sq_nonneg (√(gradSq b x)), sq_nonneg (m * ‖a x‖)]

variable [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- **A priori bounds in `L⁴`.**  Let the image of a function under an operator of Dirac type be
bounded, up to a small multiple of its derivatives and up to its square.  If the function is small
in `L⁵`, its derivatives and its square are bounded in `L⁴` on a smaller ball. -/
theorem IsDiracSymbol.exists_eLpNorm_sqrt_gradSq_le (hγ : IsDiracSymbol γ) :
    ∃ δ K : ℝ≥0, 0 < δ ∧ ∀ (a : E₄ → V) (Λ η : ℝ≥0), ContDiffOn ℝ ∞ a (ball 0 1) → η ≤ δ →
      eLpNorm a 5 (volume.restrict (ball 0 (3 / 4))) ≤ η →
      (∀ x ∈ ball (0 : E₄) (3 / 4),
        ‖∑ k, γ k (pd k a x)‖ ≤ Λ + δ * √(gradSq a x) + 12 * ‖a x‖ ^ 2) →
      eLpNorm (fun x => √(gradSq a x) + ‖a x‖ ^ 2) 4 (volume.restrict (ball 0 (1 / 2))) ≤
        K * (Λ + η) := by
  obtain ⟨C, hC⟩ := hγ.exists_eLpNorm_four_le
  obtain ⟨M, hM, hcut⟩ := exists_cutoff (θ := 2 / 3) (by norm_num) (by norm_num)
  obtain ⟨χ, hχ, hχs, hχ01, hχ1, hχB, hχM⟩ := hcut 0 (3 / 4) (by norm_num)
  obtain ⟨S, hS⟩ := exists_eLpNorm_twenty_le V (3 / 4)
  set B : Set E₄ := ball 0 (3 / 4) with hB
  set m : ℝ≥0 := ⟨√(M / (3 / 4) ^ 2), Real.sqrt_nonneg _⟩ with hm
  have hχm (x) : gradSq χ x ≤ m ^ 2 := (hχM x).trans_eq (Real.sq_sqrt (by positivity)).symm
  set v : ℝ≥0 := (volume B).toNNReal ^ (1 / 4 : ℝ) with hv
  set w : ℝ≥0 := (volume B).toNNReal ^ (1 / 20 : ℝ) with hw
  set δ : ℝ≥0 := min 1 (8 * (C + 1) * (2 + 12 * S))⁻¹ with hδ
  refine ⟨δ, (1 + S) * (8 * C * (v + 6 * m * w)), by positivity, fun a Λ η ha hη h5 hD => ?_⟩
  have hBs : B ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hb : ContDiff ℝ ∞ fun x => χ x • a x :=
    contDiff_smul_of_tsupport_subset isOpen_ball hχ hχB (ha.mono hBs)
  set b : E₄ → V := fun x => χ x • a x with hbdef
  have hb0 : tsupport b ⊆ tsupport χ := closure_mono fun x hx h => hx (by simp [hbdef, h])
  have hbs : HasCompactSupport b := hχs.of_isClosed_subset (isClosed_tsupport b) hb0
  set X := eLpNorm (fun x => √(gradSq b x)) 4 volume with hX
  set f : E₄ → ℝ := B.indicator fun x => ‖a x‖ with hf
  have hf0 (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => norm_nonneg _) x
  have hfm : AEStronglyMeasurable f volume := (aestronglyMeasurable_indicator_iff
    measurableSet_ball).2 ((ha.mono hBs).continuousOn.norm.aestronglyMeasurable measurableSet_ball)
  have hf5 : eLpNorm f 5 volume ≤ η := by
    rwa [hf, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball, eLpNorm_norm]
  have hf4 : eLpNorm f 4 volume ≤ w * η := by
    rw [hf, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball, eLpNorm_norm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 5) (by norm_num)
      ((ha.mono hBs).continuousOn.aestronglyMeasurable measurableSet_ball)).trans ?_
    rw [mul_comm]
    refine mul_le_mul' (le_of_eq ?_) h5
    rw [Measure.restrict_apply_univ, hw, ENNReal.coe_rpow_of_nonneg _ (by norm_num),
      ENNReal.coe_toNNReal measure_ball_lt_top.ne]
    congr 1
    norm_num
  -- the product of the function and its part in the ball
  have hbf : eLpNorm (fun x => ‖b x‖ * f x) 4 volume ≤ S * X * η := by
    have hh : ENNReal.HolderTriple 20 5 4 := ⟨by
      have h (n : ℕ) [n.AtLeastTwo] :
          (OfNat.ofNat n : ℝ≥0∞)⁻¹ = ((OfNat.ofNat n : ℝ≥0)⁻¹ : ℝ≥0) := by
        rw [ENNReal.coe_inv (by simp), ENNReal.coe_ofNat]
      rw [h 20, h 5, h 4, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
      push_cast
      norm_num⟩
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 20) (q := 5)
      hb.continuous.aestronglyMeasurable hfm (fun u s => ‖u‖ * s) 1
      (ae_of_all _ fun x => by simp)).trans ?_
    rw [ENNReal.coe_one, one_mul]
    exact mul_le_mul' (hS b (hb.of_le (by simp)) (hb0.trans hχB)) hf5
  -- the pointwise bound
  have hpt (x) : ‖∑ k, γ k (pd k b x)‖ ≤ B.indicator (fun _ => (Λ : ℝ)) x +
      2 * δ * √(gradSq b x) + 12 * (‖b x‖ * f x) + 6 * m * f x := by
    by_cases hx : x ∈ B
    · have hxa : DifferentiableAt ℝ a x :=
        (ha.contDiffAt (isOpen_ball.mem_nhds (hBs hx))).differentiableAt (by simp)
      have hxχ : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
      have h1 : ∑ k, γ k (pd k b x) =
          ∑ k, pd k χ x • γ k (a x) + χ x • ∑ k, γ k (pd k a x) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [pd_smul hxχ hxa, map_add, map_smul, map_smul]
      have h2 : ‖∑ k, pd k χ x • γ k (a x)‖ ≤ 4 * m * ‖a x‖ := by
        have h3 (k) : ‖pd k χ x‖ ≤ m := abs_le_of_sq_le_sq'
          ((Finset.single_le_sum (f := fun k => ‖pd k χ x‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ k)).trans (hχm x)) m.2 |>.2
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
          (show ∑ _k : Fin 4, (m : ℝ) * ‖a x‖ = _ by simp [mul_assoc]))
        rw [norm_smul, hγ.norm_map]
        exact mul_le_mul_of_nonneg_right (h3 k) (norm_nonneg _)
      have h3 := mul_sqrt_gradSq_le hxχ hxa (hχ01 x).1 m.2 (hχm x)
      have h4 := mul_le_mul_of_nonneg_left (hD x hx) (hχ01 x).1
      have h5 : ‖b x‖ = χ x * ‖a x‖ := by
        rw [hbdef, norm_smul, Real.norm_of_nonneg (hχ01 x).1]
      have h6 : f x = ‖a x‖ := indicator_of_mem hx _
      have h7 : (δ : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
      rw [h1, h6, h5, indicator_of_mem hx]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hχ01 x).1]
      have h8 := mul_le_mul_of_nonneg_left h3 δ.2
      have h9 := mul_le_mul_of_nonneg_right (hχ01 x).2 Λ.2
      have h10 := mul_le_mul_of_nonneg_right h7 (mul_nonneg m.2 (norm_nonneg (a x)))
      simp only [NNReal.val_eq_coe] at h8 h9 h10
      nlinarith
    · have h1 (k) : pd k b x = 0 := pd_eq_zero_of_notMem (fun h => hx (hχB (hb0 h))) k
      simp only [h1, map_zero, Finset.sum_const_zero, norm_zero]
      have h2 : 0 ≤ B.indicator (fun _ => (Λ : ℝ)) x := indicator_nonneg (fun _ _ => Λ.2) x
      have h3 := hf0 x
      positivity
  have hDb : eLpNorm (fun x => ∑ k, γ k (pd k b x)) 4 volume ≤
      v * Λ + 2 * δ * X + 12 * (S * X * η) + 6 * m * (w * η) := by
    have hmul (c : ℝ≥0) (g : E₄ → ℝ) :
        eLpNorm (fun x => (c : ℝ) * g x) 4 volume = c * eLpNorm g 4 volume := by
      exact (eLpNorm_const_smul (c : ℝ) g 4 (volume : Measure E₄)).trans (by simp)
    have hg : AEStronglyMeasurable (fun x => √(gradSq b x)) volume :=
      (continuous_gradSq (hb.of_le (by simp))).sqrt.aestronglyMeasurable
    have hbfm : AEStronglyMeasurable (fun x => ‖b x‖ * f x) volume :=
      hb.continuous.norm.aestronglyMeasurable.mul hfm
    have h1 : AEStronglyMeasurable (B.indicator fun _ => (Λ : ℝ)) volume :=
      aestronglyMeasurable_const.indicator measurableSet_ball
    have h2 := eLpNorm_indicator_const_le (μ := (volume : Measure E₄)) (s := B) (Λ : ℝ) 4
    refine (eLpNorm_mono_real hpt).trans ?_
    refine (eLpNorm_add_le ((h1.add (hg.const_mul _)).add (hbfm.const_mul _)) (hfm.const_mul _)
      (by norm_num)).trans (add_le_add ((eLpNorm_add_le (h1.add (hg.const_mul _))
        (hbfm.const_mul _) (by norm_num)).trans (add_le_add ((eLpNorm_add_le h1 (hg.const_mul _)
          (by norm_num)).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · refine h2.trans_eq ?_
      rw [mul_comm, hv, ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_toNNReal hBt]
      simp
    · have h3 := (hmul (2 * δ) fun x => √(gradSq b x)).le
      push_cast at h3
      exact h3
    · exact (hmul 12 _).le.trans (mul_le_mul' le_rfl hbf)
    · have h3 := (hmul (6 * m) f).le
      push_cast at h3
      exact h3.trans (mul_le_mul' le_rfl hf4)
  have hpc (j) : Continuous (pd j b) := continuous_pd (hb.of_le (by simp)) j
  have hXle : X ≤ 4 * C * eLpNorm (fun x => ∑ k, γ k (pd k b x)) 4 volume := by
    calc X ≤ eLpNorm (∑ j, fun x => ‖pd j b x‖) 4 volume := eLpNorm_mono_real fun x => by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Finset.sum_apply]
          exact sqrt_gradSq_le b x
      _ ≤ ∑ j, eLpNorm (fun x => ‖pd j b x‖) 4 volume :=
          eLpNorm_sum_le (fun j _ => (hpc j).norm.aestronglyMeasurable) (by norm_num)
      _ ≤ ∑ _j : Fin 4, C * eLpNorm (fun x => ∑ k, γ k (pd k b x)) 4 volume :=
          Finset.sum_le_sum fun j _ => (eLpNorm_norm _).trans_le (hC b hb hbs j)
      _ = _ := by simp [mul_assoc]
  have hXt : X ≠ ⊤ := ((continuous_gradSq (hb.of_le (by simp))).sqrt.memLp_of_hasCompactSupport
    (HasCompactSupport.intro hbs fun x hx => by
      rw [gradSq_eq_zero_of_notMem hx, Real.sqrt_zero])).eLpNorm_ne_top
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hXle' : X ≤ 8 * C * (v + 6 * m * w) * (Λ + η) := by
    have h1 := hXle.trans (mul_le_mul' le_rfl hDb)
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ≥0, (Y : ℝ≥0∞) = X := ⟨_, ENNReal.coe_toNNReal hXt⟩
    rw [← hY] at h1 ⊢
    norm_cast at h1 ⊢
    have h2 : δ * (8 * (C + 1) * (2 + 12 * S)) ≤ 1 := by
      rw [← le_inv_mul_iff₀' (by positivity), mul_one]
      exact min_le_right _ _
    rw [← NNReal.coe_le_coe] at h1 h2 hη ⊢
    push_cast at h1 h2 ⊢
    have h3 : (C : ℝ) * (2 * δ + 12 * S * η) ≤ 1 / 8 := by
      have h4 : (C : ℝ) * (12 * S * η) ≤ C * (12 * S * δ) := by gcongr
      have h5 : 0 ≤ (δ : ℝ) * (2 + 12 * S) := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 Y.2
    have h5 : 0 ≤ (C : ℝ) * (v * η + 6 * m * w * Λ) := by positivity
    simp only [NNReal.val_eq_coe] at h4
    nlinarith
  have hsub : ball (0 : E₄) (1 / 2) ⊆ B := ball_subset_ball (by norm_num)
  have hba : EqOn b a (ball 0 (1 / 2)) := fun x hx => by
    show χ x • a x = a x
    rw [hχ1 x (by convert hx using 2; norm_num), one_smul]
  calc eLpNorm (fun x => √(gradSq a x) + ‖a x‖ ^ 2) 4 (volume.restrict (ball 0 (1 / 2)))
      = eLpNorm ((fun x => √(gradSq b x)) + fun x => ‖b x‖ * f x) 4
          (volume.restrict (ball 0 (1 / 2))) := eLpNorm_congr_ae
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
          have h1 : gradSq b x = gradSq a x := by
            simp only [gradSq, pd, (hba.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq]
          show √(gradSq a x) + ‖a x‖ ^ 2 = √(gradSq b x) + ‖b x‖ * f x
          rw [h1, hba hx, hf, indicator_of_mem (hsub hx), pow_two])
    _ ≤ X + S * X * η := (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((eLpNorm_add_le (continuous_gradSq (hb.of_le (by simp))).sqrt.aestronglyMeasurable
          (hb.continuous.norm.aestronglyMeasurable.mul hfm) (by norm_num)).trans
            (add_le_add le_rfl hbf))
    _ ≤ X + S * X * 1 := by
        gcongr
        exact_mod_cast hη.trans hδ1
    _ = (1 + S) * X := by ring
    _ ≤ (1 + S) * (8 * C * (v + 6 * m * w) * (Λ + η)) := by gcongr
    _ = _ := by
        push_cast
        ring

end FurtherProofs.PropertyP
