/-
Limits of sections of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.ExpDecays
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.CauchyLimits

/-!
# Limits of sections of a cylinder

If the derivative of a section of a cylinder in the direction of the line decays exponentially with
all its derivatives, then the section tends to a smooth section over the slice, and the difference
decays exponentially with all its derivatives.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_expDecays_sub`.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ExpDecays)

/-- The integral of an exponential function from a time on. -/
private theorem lintegral_exp_le {δ ε : ℝ} (hδ : 0 < δ) (hε : |ε| = 1) (s : ℝ) :
    ∫⁻ r in {r | s ≤ ε * r}, ENNReal.ofReal (Real.exp (-δ * (ε * r))) =
      ENNReal.ofReal (Real.exp (-δ * s) / δ) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simp only [one_mul]
    change ∫⁻ r in Ici s, _ = _
    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hδ) s) (ae_of_all _ fun r => (Real.exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.2 hδ), div_neg, neg_div, neg_neg]
  · have h1 : {r : ℝ | s ≤ -1 * r} = Iic (-s) := by ext r; simp [le_neg]
    have h2 (r : ℝ) : -δ * (-1 * r) = δ * r := by ring
    rw [h1]
    simp only [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hδ (-s))
      (ae_of_all _ fun r => (Real.exp_pos _).le), integral_exp_mul_Iic hδ, mul_neg, neg_mul]

namespace MetricBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V}
  {f : ℝ × N → V} {δ ε : ℝ}

/-- The change of the section after a late time. -/
private theorem exists_orderSize_sub_le (hδ : 0 < δ) (hε : |ε| = 1) (hf : G.cylinder.IsSmooth f)
    {m : ℕ} (h : ExpDecays δ fun s => ⨆ x, G.cylinder.orderSize m
      (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (ε * s, x)) :
    ∃ (C : ℝ≥0) (s₀ : ℝ), ∀ p : ℝ × N, s₀ ≤ ε * p.1 → ∀ c, 0 ≤ ε * c →
      G.cylinder.orderSize m (fun q => f (q.1 + c, q.2) - f q) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * (ε * p.1))) := by
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> norm_num
  obtain ⟨C, hC⟩ := h
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 hC
  refine ⟨C * (δ⁻¹).toNNReal, s₀, fun p hp c hc =>
    (G.orderSize_sub_cylinder_le m hf c p.1 p.2).trans ?_⟩
  have h1 : ∀ r ∈ {r | ε * p.1 ≤ ε * r}, G.cylinder.orderSize m
      (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (r, p.2) ≤
        C * ENNReal.ofReal (Real.exp (-δ * (ε * r))) := fun r hr => by
    have h2 := (le_iSup _ p.2).trans (hs (ε * r) (hp.trans hr))
    rwa [← mul_assoc, hε2, one_mul] at h2
  refine (lintegral_mono_set (t := {r | ε * p.1 ≤ ε * r}) fun r hr => ?_).trans
    ((setLIntegral_mono' ?_ h1).trans ?_)
  · rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · rw [uIoc_of_le (by linarith)] at hr
      simpa using hr.1.le
    · rw [uIoc_of_ge (by linarith)] at hr
      simpa using hr.2
  · exact measurableSet_le measurable_const (measurable_const.mul measurable_id)
  · rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_le hδ hε, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), ENNReal.coe_mul, mul_assoc]
    rfl

/-- The translated sections converge. -/
private theorem exists_tendstoSmoothlyAt_translate (hδ : 0 < δ) (hε : |ε| = 1)
    (hf : G.cylinder.IsSmooth f) (h : ∀ m, ExpDecays δ fun s => ⨆ x, G.cylinder.orderSize m
      (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (ε * s, x)) :
    ∃ B, G.cylinder.IsSmooth B ∧ ∀ p, G.cylinder.TendstoSmoothlyAt atTop
      (fun (k : ℕ) q => f (q.1 + ε * k, q.2)) B p := by
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> norm_num
  refine exists_tendstoSmoothlyAt (fun k => hf.comp_add _)
    (C := fun _ k => (Real.exp (-(δ / 2))).toNNReal ^ k) (fun m => ?_) fun m p => ?_
  · simp only [ENNReal.coe_pow]
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (ENNReal.coe_lt_one_iff.2
      (Real.toNNReal_lt_one.2 (by simpa using hδ)))).ne'
  · obtain ⟨C, s₀, hC⟩ := exists_orderSize_sub_le hδ hε hf (h m)
    have h1 : Tendsto (fun k : ℕ => Real.exp (δ / 2 * k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hδ))
    refine ⟨{q | ε * p.1 - 1 < ε * q.1}, (isOpen_lt continuous_const
      (continuous_const.mul continuous_fst)).mem_nhds (sub_one_lt (ε * p.1)), ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (s₀ - ε * p.1 + 1),
      h1.eventually_ge_atTop (C * Real.exp (-δ * (ε * p.1 - 1)))] with k hk hk' q hq
    have h2 : ε * (q.1 + ε * k) = ε * q.1 + k := by rw [mul_add, ← mul_assoc, hε2, one_mul]
    have h3 := hC (q.1 + ε * k, q.2) (by rw [h2]; linarith [show _ < _ from hq]) ε
      (by rw [hε2]; simp)
    rw [← orderSize_comp_add ((hf.comp_add ε).sub hf), h2] at h3
    have h4 (z : ℝ × N) : z.1 + ε * (k + 1 : ℕ) = z.1 + ε * k + ε := by push_cast; ring
    simp only [h4]
    refine h3.trans ?_
    rw [← Real.toNNReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C * Real.exp (-δ * (ε * q.1 + k))
        ≤ C * Real.exp (-δ * (ε * p.1 - 1)) * Real.exp (-δ * k) := by
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C.coe_nonneg
          nlinarith [show _ < _ from hq]
      _ ≤ Real.exp (δ / 2 * k) * Real.exp (-δ * k) :=
          mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le
      _ = Real.exp (k * -(δ / 2)) := by
          rw [← Real.exp_add]
          ring_nf

/-- **Sections whose derivative in the direction of the line decays exponentially** have a limit. -/
theorem exists_expDecays_sub (hδ : 0 < δ) (hε : |ε| = 1) (hf : G.cylinder.IsSmooth f)
    (h : ∀ m, ExpDecays δ fun s => ⨆ x, G.cylinder.orderSize m
      (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (ε * s, x)) :
    ∃ X, G.IsSmooth X ∧ ∀ m, ExpDecays δ fun s => ⨆ x, G.cylinder.orderSize m
      (fun p => f p - X p.2) (ε * s, x) := by
  obtain ⟨B, hB, hlim⟩ := exists_tendstoSmoothlyAt_translate hδ hε hf h
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> norm_num
  have h0 (t c : ℝ) (hc : 0 ≤ ε * c) (x : N) : B (t + c, x) = B (t, x) := by
    obtain ⟨C, s₀, hC⟩ := exists_orderSize_sub_le hδ hε hf (h 0)
    have h2 : Tendsto (fun k : ℕ => f (t + c + ε * k, x) - f (t + ε * k, x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k : ℕ => C * Real.exp (-δ * (ε * t + k))) ?_ ?_
      · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (s₀ - ε * t)] with k hk
        have h3 : ε * (t + ε * k) = ε * t + k := by rw [mul_add, ← mul_assoc, hε2, one_mul]
        have h4 := hC (t + ε * k, x) (by rw [h3]; linarith) c hc
        rw [orderSize_zero, h3, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
          ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
        rwa [add_right_comm]
      · refine (Real.tendsto_exp_atBot.comp ?_).const_mul (C : ℝ) |>.trans (by simp)
        exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
          (neg_lt_zero.2 hδ)
    exact sub_eq_zero.1 (tendsto_nhds_unique
      ((hlim (t + c, x)).tendsto_apply.sub (hlim (t, x)).tendsto_apply) h2)
  have h1 (t : ℝ) (x : N) : B (t, x) = B (0, x) := by
    rcases le_total 0 (ε * t) with ht | ht
    · simpa using h0 0 t ht x
    · simpa using (h0 t (-t) (by linarith) x).symm
  refine ⟨fun x => B (0, x), hB.slice 0, fun m => ?_⟩
  obtain ⟨C, s₀, hC⟩ := exists_orderSize_sub_le hδ hε hf (h m)
  refine ⟨C, (eventually_ge_atTop s₀).mono fun s hs => iSup_le fun x => ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_
  obtain ⟨O, hO, hlim'⟩ := (hlim (ε * s, x)).exists_orderSize_le m (ENNReal.coe_pos.2 hr)
  obtain ⟨k, hk⟩ := hlim'.exists
  have h3 := hk _ (mem_of_mem_nhds hO)
  have h4 := hC (ε * s, x) (by rwa [← mul_assoc, hε2, one_mul]) (ε * k) (by
    rw [← mul_assoc, hε2, one_mul]; positivity)
  rw [show ε * (ε * s, x).1 = s by rw [← mul_assoc, hε2, one_mul]] at h4
  have hu := hf.comp_add (ε * k)
  have h5 := orderSize_add_le m ((hu.sub hf).const_smul (-1)) (hu.sub hB) (ε * s, x)
  rw [orderSize_const_smul m (hu.sub hf), enorm_neg, enorm_one, one_mul] at h5
  refine le_trans (le_of_eq ?_) (h5.trans (add_le_add h4 h3))
  refine congrArg (G.cylinder.orderSize m · _) (funext fun p => ?_)
  change f p - B (0, p.2) = _
  rw [← h1 p.1 p.2, neg_one_smul]
  abel

end MetricBundle

end FurtherProofs.Orbifold
