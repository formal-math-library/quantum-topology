/-
Sobolev inequalities for integrals over the loops of a solid torus.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Sobolev inequalities for loop integrals

Let `a` be a function on `ℝ × ℝ²`, and let `u i y` be the integral over `[-T, T] × {y}` of the norm
of its `i`-th derivative.  The `L^p` norms over `[-T, T] × D²` of the derivatives of order at most
`m`, with `p ≥ 2` and `m p > 2`, control the supremum of `u 0` on a smaller disc, and the integral
there of `u i ^ (m p / i)` for `1 ≤ i ≤ m`.

The plane inequality used is elementary: for a function `v` of compact support the integral of
`‖v‖ ^ p` over the loop is bounded both by a function of the first and by a function of the second
coordinate, which gives `L^(2p)` from one derivative; one more derivative and averaging over a
small disc along the segments from its centre gives the supremum.

## Main result

* `InstantonFloer.Closed.exists_loopSobolev`.
-/

open Set MeasureTheory Metric Topology
open scoped ContDiff Pointwise

noncomputable section

namespace InstantonFloer.Closed.LoopSobolev

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y]

/-- The two iterated integrals of a continuous function over a product of compact sets agree. -/
theorem setIntegral_swap [OpensMeasurableSpace (X × Y)] [T2Space (X × Y)]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    [IsFiniteMeasureOnCompacts (μ.prod ν)] {G : X → Y → ℝ} (hG : Continuous (Function.uncurry G))
    {s : Set X} {t : Set Y} (hs : IsCompact s) (ht : IsCompact t) :
    ∫ x in s, ∫ y in t, G x y ∂ν ∂μ = ∫ y in t, ∫ x in s, G x y ∂μ ∂ν := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact hG.continuousOn.integrableOn_compact (hs.prod ht)

/-- An integral of a non-negative function over a set of finite measure is controlled by the
integral of a power of it: `g ≤ t + g ^ p / t ^ (p - 1)`. -/
theorem setIntegral_le_of_pow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {g : α → ℝ} {p : ℕ} (hp : 1 ≤ p) (hg0 : ∀ x, 0 ≤ g x) (hs : μ s ≠ ⊤) (hg : IntegrableOn g s μ)
    (hgp : IntegrableOn (fun x => g x ^ p) s μ) {t K : ℝ} (ht : 0 < t)
    (h : ∫ x in s, g x ^ p ∂μ ≤ K * t ^ p) : ∫ x in s, g x ∂μ ≤ (μ.real s + K) * t := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have key : ∀ x, g x ≤ t + g x ^ (q + 1) / t ^ q := fun x => by
    rcases le_total (g x) t with hx | hx
    · have h1 : 0 ≤ g x ^ (q + 1) / t ^ q := div_nonneg (pow_nonneg (hg0 x) _) (by positivity)
      linarith
    · have h1 : g x ≤ g x ^ (q + 1) / t ^ q := by
        rw [le_div_iff₀ (by positivity), pow_succ' (g x) q]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hx q) (hg0 x)
      linarith
  have hc : IntegrableOn (fun _ : α => t) s μ := integrableOn_const hs
  calc ∫ x in s, g x ∂μ ≤ ∫ x in s, (t + g x ^ (q + 1) / t ^ q) ∂μ :=
        integral_mono hg (hc.add (hgp.div_const _)) key
    _ = μ.real s * t + (∫ x in s, g x ^ (q + 1) ∂μ) / t ^ q := by
        rw [integral_add hc (hgp.div_const _), setIntegral_const, integral_div, smul_eq_mul]
    _ ≤ μ.real s * t + K * t ^ (q + 1) / t ^ q := by gcongr
    _ = (μ.real s + K) * t := by rw [pow_succ]; field_simp

/-- A power of an integral over a set of finite measure is at most a multiple of the integral of
the power. -/
theorem pow_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {g : α → ℝ} {p : ℕ} (hp : 1 ≤ p) (hg0 : ∀ x, 0 ≤ g x) (hs : μ s ≠ ⊤) (hg : IntegrableOn g s μ)
    (hgp : IntegrableOn (fun x => g x ^ p) s μ) :
    (∫ x in s, g x ∂μ) ^ p ≤ (μ.real s + 1) ^ p * ∫ x in s, g x ^ p ∂μ := by
  set J := ∫ x in s, g x ^ p ∂μ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => pow_nonneg (hg0 x) p
  have hI0 : 0 ≤ ∫ x in s, g x ∂μ := integral_nonneg hg0
  have hc : (0 : ℝ) < μ.real s + 1 := by positivity
  have main : ∀ t : ℝ, 0 < t → J ≤ t ^ p → ∫ x in s, g x ∂μ ≤ (μ.real s + 1) * t :=
    fun t ht h => setIntegral_le_of_pow_le hp hg0 hs hg hgp ht (by rwa [one_mul])
  rcases hJ0.eq_or_lt with h0 | h0
  · have : ∫ x in s, g x ∂μ = 0 := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun d hd => ?_) hI0
      refine (main (d / (μ.real s + 1)) (div_pos hd hc) ?_).trans_eq ?_
      · exact h0.symm.le.trans (pow_pos (div_pos hd hc) p).le
      · field_simp
    rw [this, zero_pow (by omega)]
    positivity
  · have ht : (J ^ ((p : ℝ)⁻¹)) ^ p = J := Real.rpow_inv_natCast_pow hJ0 (by omega)
    calc (∫ x in s, g x ∂μ) ^ p ≤ ((μ.real s + 1) * J ^ ((p : ℝ)⁻¹)) ^ p :=
          pow_le_pow_left₀ hI0 (main _ (Real.rpow_pos_of_pos h0 _) ht.ge) p
      _ = _ := by rw [mul_pow, ht]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Along a line a power of the norm of a compactly supported function is at most the integral of
the derivative of that power. -/
theorem norm_pow_le_integral_line {v : V → F} (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v)
    {p : ℕ} (hp : 1 ≤ p) (x : V) {e : V} (he : ‖e‖ = 1) :
    ‖v x‖ ^ p ≤
      p * ∫ t : ℝ, ‖v (x + t • e)‖ ^ (p - 1) * ‖fderiv ℝ v (x + t • e)‖ := by
  obtain ⟨l, hl, hlx⟩ := exists_dual_vector'' ℝ (v x)
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hline : IsClosedEmbedding fun t : ℝ => x + t • e :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left (𝕜 := ℝ) he0)
  have hd : ∀ t : ℝ, HasDerivAt (fun t => l (v (x + t • e)))
      (l (fderiv ℝ v (x + t • e) e)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact l.hasFDerivAt.comp_hasDerivAt t
      (((hv.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h1)
  set G := fun t : ℝ => l (v (x + t • e)) ^ p with hGdef
  have hlc : ContDiff ℝ 1 fun t : ℝ => l (v (x + t • e)) :=
    l.contDiff.comp (hv.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hG : ContDiff ℝ 1 G := hlc.pow p
  have hGs : HasCompactSupport G :=
    ((hs.comp_left (g := fun w => l w ^ p) (by simp [zero_pow (by omega : p ≠ 0)])).comp_isClosedEmbedding
      hline : _)
  have hint : Integrable fun t : ℝ => ‖v (x + t • e)‖ ^ (p - 1) * ‖fderiv ℝ v (x + t • e)‖ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hv.continuous.norm.pow _).mul (hv.continuous_fderiv (by norm_num)).norm).comp
        hline.continuous
    · exact ((hs.fderiv (𝕜 := ℝ)).norm.mul_left (f := fun y => ‖v y‖ ^ (p - 1))).comp_isClosedEmbedding
        hline
  have hderiv : ∀ t, deriv G t ≤
      p * (‖v (x + t • e)‖ ^ (p - 1) * ‖fderiv ℝ v (x + t • e)‖) := fun t => by
    have h1 : HasDerivAt G (p * l (v (x + t • e)) ^ (p - 1) * l (fderiv ℝ v (x + t • e) e)) t :=
      (hd t).pow p
    rw [h1.deriv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)
    have hlw : ∀ w : F, |l w| ≤ ‖w‖ := fun w => by
      have := l.le_of_opNorm_le hl w
      simpa using this
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hlw _) _) ((hlw _).trans ?_)
      (abs_nonneg _) (by positivity)
    simpa [he] using (fderiv ℝ v (x + t • e)).le_opNorm e
  have h0 : G 0 = ‖v x‖ ^ p := by simp [hGdef, hlx]
  rw [← h0, ← HasCompactSupport.integral_Iic_deriv_eq hG hGs 0]
  calc ∫ t in Iic (0 : ℝ), deriv G t
      ≤ ∫ t in Iic (0 : ℝ), (p : ℝ) * (‖v (x + t • e)‖ ^ (p - 1) * ‖fderiv ℝ v (x + t • e)‖) :=
        setIntegral_mono (((hG.continuous_deriv le_rfl).integrable_of_hasCompactSupport
          hGs.deriv).integrableOn) (hint.const_mul _).integrableOn hderiv
    _ ≤ ∫ t : ℝ, (p : ℝ) * (‖v (x + t • e)‖ ^ (p - 1) * ‖fderiv ℝ v (x + t • e)‖) :=
        setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun t => by positivity)
    _ = _ := integral_const_mul _ _

/-- Sum of powers: `(x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p)` for non-negative numbers. -/
theorem add_pow_le_two_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : (x + y) ^ p ≤ (2 * max x y) ^ p :=
    pow_le_pow_left₀ (by positivity) (by linarith [le_max_left x y, le_max_right x y]) p
  rw [mul_pow] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_cases x y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    linarith [pow_nonneg hx p, pow_nonneg hy p]

/-- A mixed product of powers is at most the sum of the two powers. -/
theorem pow_pred_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℕ} (hp : 1 ≤ p) :
    x ^ (p - 1) * y ≤ x ^ p + y ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases le_total y x with h | h
  · calc x ^ q * y ≤ x ^ q * x := mul_le_mul_of_nonneg_left h (pow_nonneg hx q)
      _ = x ^ (q + 1) := (pow_succ x q).symm
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hy _)
  · calc x ^ q * y ≤ y ^ q * y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h q) hy
      _ = y ^ (q + 1) := (pow_succ y q).symm
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hx _)

/-- The pairs of real numbers are the points of the plane, measures included. -/
theorem measurePreserving_toPlane :
    MeasurePreserving (fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

/-- **The plane inequality.**  A continuous non-negative function of the plane that is at most the
integral of `g` along every line through the point has square integral at most the square of the
integral of `g`. -/
theorem integral_sq_le_sq_integral {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (h : ∀ y e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → f y ≤ ∫ t : ℝ, g (y + t • e)) :
    ∫ y, f y ^ 2 ≤ (∫ y, g y) ^ 2 := by
  have hP := measurePreserving_toPlane
  have hPe : MeasurableEmbedding fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) :=
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).measurableEmbedding
  set Ψ : ℝ × ℝ → ℝ := fun z => g !₂[z.1, z.2] with hΨdef
  have hΨ : Integrable Ψ (volume.prod volume) :=
    (hP.integrable_comp_emb hPe).2 (hg.integrable_of_hasCompactSupport hgs)
  have hA : ∀ x y : ℝ, f !₂[x, y] ≤ ∫ t, Ψ (t, y) := fun x y => by
    refine (h _ (EuclideanSpace.single 0 1) (by simp)).trans_eq ?_
    rw [← integral_add_left_eq_self (fun t => Ψ (t, y)) x]
    refine integral_congr_ae (ae_of_all _ fun t => congrArg g ?_)
    ext i; fin_cases i <;> simp
  have hB : ∀ x y : ℝ, f !₂[x, y] ≤ ∫ t, Ψ (x, t) := fun x y => by
    refine (h _ (EuclideanSpace.single 1 1) (by simp)).trans_eq ?_
    rw [← integral_add_left_eq_self (fun t => Ψ (x, t)) y]
    refine integral_congr_ae (ae_of_all _ fun t => congrArg g ?_)
    ext i; fin_cases i <;> simp
  rw [← hP.integral_comp hPe (g := fun y => f y ^ 2)]
  calc ∫ z : ℝ × ℝ, f !₂[z.1, z.2] ^ 2
      ≤ ∫ z : ℝ × ℝ, (∫ t, Ψ (z.1, t)) * ∫ t, Ψ (t, z.2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
          (hΨ.integral_prod_left.mul_prod hΨ.integral_prod_right) (ae_of_all _ fun z => ?_)
        simp only [sq]
        exact mul_le_mul (hB _ _) (hA _ _) (hf0 _) ((hf0 _).trans (hB z.1 z.2))
    _ = (∫ x, ∫ t, Ψ (x, t)) * ∫ y, ∫ t, Ψ (t, y) :=
        integral_prod_mul (fun x => ∫ t, Ψ (x, t)) fun y => ∫ t, Ψ (t, y)
    _ = _ := by
        rw [← integral_prod _ hΨ, ← integral_prod_symm _ hΨ, sq, ← hP.integral_comp hPe (g := g)]
        rfl

/-- A cut off family: for `R < 1` a function on the solid torus is made to vanish off the
torus of radius one, unchanged over the disc of radius `R`, at a bounded cost in its derivative. -/
theorem exists_cutoff {R : ℝ} (hR : 0 < R) (hR1 : R < 1) {p : ℕ} (hp : 1 ≤ p) :
    ∃ K, 0 ≤ K ∧ ∀ b : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ 1 b →
      ∃ v : ℝ → EuclideanSpace ℝ (Fin 2) → F, (∀ σ, ContDiff ℝ 1 (v σ)) ∧
        (∀ σ, tsupport (v σ) ⊆ closedBall 0 1) ∧ Continuous (Function.uncurry v) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (v z.1) z.2) ∧
        (∀ σ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, v σ y = b (σ, y)) ∧
        ∀ σ y, ‖v σ y‖ ^ (p - 1) * ‖fderiv ℝ (v σ) y‖ ≤
          K * (‖b (σ, y)‖ ^ p + ‖fderiv ℝ b (σ, y)‖ ^ p) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨R, (R + 1) / 2, hR, by linarith⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨L, hL⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv one_ne_zero)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨1 + 2 ^ p * (L ^ p + 1), by positivity, fun b hb => ⟨fun σ y => χ y • b (σ, y), ?_⟩⟩
  have hbσ : ∀ σ, ContDiff ℝ 1 fun y => b (σ, y) := fun σ =>
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hbd : ∀ σ y, fderiv ℝ (fun y => b (σ, y)) y =
      (fderiv ℝ b (σ, y)).comp (ContinuousLinearMap.inr ℝ ℝ _) := fun σ y =>
    (((hb.differentiable one_ne_zero) (σ, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right σ y)).fderiv
  have hdv : ∀ σ y, fderiv ℝ (fun y => χ y • b (σ, y)) y =
      χ y • (fderiv ℝ b (σ, y)).comp (ContinuousLinearMap.inr ℝ ℝ _) +
        (fderiv ℝ χ y).smulRight (b (σ, y)) := fun σ y => by
    rw [fderiv_fun_smul (hχ.differentiable one_ne_zero y) ((hbσ σ).differentiable one_ne_zero y),
      hbd]
  refine ⟨fun σ => hχ.smul (hbσ σ), fun σ => ?_, ?_, ?_, fun σ y hy => ?_, fun σ y => ?_⟩
  · refine (tsupport_smul_subset_left _ _).trans ?_
    rw [χ.tsupport_eq]
    exact closedBall_subset_closedBall (by change (R + 1) / 2 ≤ 1; linarith)
  · exact (χ.continuous.comp continuous_snd).smul hb.continuous
  · simp only [hdv]
    exact ((χ.continuous.comp continuous_snd).smul
      ((hb.continuous_fderiv one_ne_zero).clm_comp continuous_const)).add
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) F).continuous₂.comp
        (((hχ.continuous_fderiv one_ne_zero).comp continuous_snd).prodMk hb.continuous))
  · simp [χ.one_of_mem_closedBall hy]
  · have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [Prod.norm_def]
    have h1 : ‖χ y • b (σ, y)‖ ≤ ‖b (σ, y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have h2 : ‖fderiv ℝ (fun y => χ y • b (σ, y)) y‖ ≤
        L * ‖b (σ, y)‖ + ‖fderiv ℝ b (σ, y)‖ := by
      rw [hdv, add_comm (L * _)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hinr))
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _)
    refine (pow_pred_mul_le (norm_nonneg _) (norm_nonneg _) hp).trans ?_
    have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 p
    have h2' := (pow_le_pow_left₀ (norm_nonneg _) h2 p).trans
      (add_pow_le_two_pow (by positivity) (norm_nonneg _) p)
    rw [mul_pow] at h2'
    have h4 : (0 : ℝ) ≤ 2 ^ p * (L ^ p * ‖fderiv ℝ b (σ, y)‖ ^ p) := by positivity
    have h5 : (0 : ℝ) ≤ 2 ^ p * ‖b (σ, y)‖ ^ p := by positivity
    have h6 : 0 ≤ ‖fderiv ℝ b (σ, y)‖ ^ p := by positivity
    linarith

/-- **Two powers from one derivative.**  On a smaller disc the square of the integral over the
loop of `‖b‖ ^ p` is integrable with a bound by the `p`-th powers of `b` and of its derivative. -/
theorem exists_integral_sq_le (T : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C, 0 ≤ C ∧ ∀ b : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ 1 b →
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          (∫ σ in Icc (-T) T, ‖b (σ, y)‖ ^ p) ^ 2 ≤
        (C * ∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (‖b z‖ ^ p + ‖fderiv ℝ b z‖ ^ p)) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_cutoff (F := F) hR hR1 hp
  refine ⟨p * K, by positivity, fun b hb => ?_⟩
  obtain ⟨v, hv, hsub, hv0, hv1, hveq, hvle⟩ := hK b hb
  set S : Set ℝ := Icc (-T) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  set D : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 with hDdef
  have hD : IsCompact D := isCompact_closedBall _ _
  set H : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun σ y => ‖v σ y‖ ^ (p - 1) * ‖fderiv ℝ (v σ) y‖ with hHdef
  have hH : Continuous (Function.uncurry H) := (hv0.norm.pow _).mul hv1.norm
  have hH0 : ∀ σ, ∀ y ∉ D, H σ y = 0 := fun σ y hy => by
    simp [hHdef, fderiv_of_notMem_tsupport ℝ fun h => hy (hsub σ h)]
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => p * ∫ σ in S, H σ y with hgdef
  have hg : Continuous g := continuous_const.mul (continuous_parametric_integral_of_continuous
    (f := fun y σ => H σ y) (hH.comp continuous_swap) hS)
  have hg0 : ∀ y ∉ D, g y = 0 := fun y hy => by simp [hgdef, hH0 _ y hy]
  have hline : ∀ y e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
      ∫ σ in S, ‖v σ y‖ ^ p ≤ ∫ t : ℝ, g (y + t • e) := fun y e he => by
    set I : Set ℝ := Icc (-(‖y‖ + 1)) (‖y‖ + 1) with hI
    have hout : ∀ t ∉ I, y + t • e ∉ D := fun t ht h => by
      rw [hDdef, mem_closedBall_zero_iff] at h
      have h1 : |t| ≤ ‖y + t • e‖ + ‖y‖ := by
        have := norm_sub_le (y + t • e) y
        rwa [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs] at this
      exact ht (abs_le.1 (by linarith))
    have hG : Continuous (Function.uncurry fun σ (t : ℝ) => H σ (y + t • e)) :=
      hH.comp (continuous_fst.prodMk
        (continuous_const.add (continuous_snd.smul continuous_const)))
    have h1 : ∀ σ, ‖v σ y‖ ^ p ≤ p * ∫ t in I, H σ (y + t • e) := fun σ => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hH0 σ _ (hout t ht)]
      exact norm_pow_le_integral_line (hv σ)
        (HasCompactSupport.of_support_subset_isCompact hD ((subset_tsupport _).trans (hsub σ)))
        hp y he
    have hc1 : Continuous fun σ => ∫ t in I, H σ (y + t • e) :=
      continuous_parametric_integral_of_continuous hG isCompact_Icc
    calc ∫ σ in S, ‖v σ y‖ ^ p ≤ ∫ σ in S, (p : ℝ) * ∫ t in I, H σ (y + t • e) :=
          setIntegral_mono (((hv0.comp (Continuous.prodMk_left y)).norm.pow p).continuousOn
            |>.integrableOn_compact hS)
            ((continuous_const.mul hc1).continuousOn.integrableOn_compact hS) h1
      _ = ∫ t in I, g (y + t • e) := by
          rw [integral_const_mul, setIntegral_swap volume volume hG hS isCompact_Icc,
            ← integral_const_mul]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hg0 _ (hout t ht)
  have hsq := integral_sq_le_sq_integral (fun y => integral_nonneg fun σ => by positivity) hg
    (HasCompactSupport.intro hD hg0) hline
  have hP : Continuous fun z => ‖b z‖ ^ p + ‖fderiv ℝ b z‖ ^ p :=
    (hb.continuous.norm.pow p).add ((hb.continuous_fderiv one_ne_zero).norm.pow p)
  have hfc : Continuous fun y => ∫ σ in S, ‖v σ y‖ ^ p :=
    continuous_parametric_integral_of_continuous (f := fun y σ => ‖v σ y‖ ^ p)
      ((hv0.comp continuous_swap).norm.pow p) hS
  have hg_le : ∫ y, g y ≤ p * K * ∫ z in S ×ˢ D, (‖b z‖ ^ p + ‖fderiv ℝ b z‖ ^ p) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0, hgdef, integral_const_mul,
      ← setIntegral_swap volume volume hH hS hD, mul_assoc, ← integral_const_mul K,
      Measure.volume_eq_prod,
      setIntegral_prod (fun z => K * (‖b z‖ ^ p + ‖fderiv ℝ b z‖ ^ p))
        ((continuous_const.mul hP).continuousOn.integrableOn_compact (hS.prod hD))]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono
      ((continuous_parametric_integral_of_continuous hH hD).continuousOn.integrableOn_compact hS)
      ((continuous_parametric_integral_of_continuous (f := fun σ y =>
        K * (‖b (σ, y)‖ ^ p + ‖fderiv ℝ b (σ, y)‖ ^ p))
        (continuous_const.mul hP) hD).continuousOn.integrableOn_compact hS) fun σ => ?_)
      (Nat.cast_nonneg p)
    exact setIntegral_mono ((hH.comp (Continuous.prodMk_right σ)).continuousOn.integrableOn_compact
      hD) ((continuous_const.mul (hP.comp (Continuous.prodMk_right σ))).continuousOn
        |>.integrableOn_compact hD) (hvle σ)
  calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, (∫ σ in S, ‖b (σ, y)‖ ^ p) ^ 2
      = ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, (∫ σ in S, ‖v σ y‖ ^ p) ^ 2 :=
        setIntegral_congr_fun measurableSet_closedBall fun y hy => by simp only [hveq _ y hy]
    _ ≤ ∫ y, (∫ σ in S, ‖v σ y‖ ^ p) ^ 2 := setIntegral_le_integral
        ((hfc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hD fun y hy => by
          simp [fun σ => image_eq_zero_of_notMem_tsupport fun h => hy (hsub σ h),
            show p ≠ 0 by omega]))
        (ae_of_all _ fun y => sq_nonneg _)
    _ ≤ (∫ y, g y) ^ 2 := hsq
    _ ≤ _ := pow_le_pow_left₀ (integral_nonneg fun y => mul_nonneg (Nat.cast_nonneg p)
          (integral_nonneg fun σ => mul_nonneg (by positivity) (norm_nonneg _))) hg_le 2

/-- Along a segment from `y` of length at most `ρ` the integral over the loop of a function
changes by at most `ρ` times the integral along the segment of that of the derivative. -/
theorem loopIntegral_le_add_segment (T : ℝ) {b : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (hb : ContDiff ℝ 1 b) {ρ : ℝ} (y : EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ≤ ρ) :
    (∫ σ in Icc (-T) T, ‖b (σ, y)‖) ≤ (∫ σ in Icc (-T) T, ‖b (σ, y + z)‖) +
      ρ * ∫ s in Icc (0 : ℝ) 1, ∫ σ in Icc (-T) T, ‖fderiv ℝ b (σ, y + s • z)‖ := by
  set S : Set ℝ := Icc (-T) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  set I : Set ℝ := Icc (0 : ℝ) 1 with hIdef
  have hdc : Continuous fun z => fderiv ℝ b z := hb.continuous_fderiv one_ne_zero
  have hstep : ∀ σ, ‖b (σ, y)‖ ≤
      ‖b (σ, y + z)‖ + ρ * ∫ s in I, ‖fderiv ℝ b (σ, y + s • z)‖ := fun σ => by
    obtain ⟨l, hl, hlx⟩ := exists_dual_vector'' ℝ (b (σ, y))
    have hlw : ∀ w : F, |l w| ≤ ‖w‖ := fun w => by
      have := l.le_of_opNorm_le hl w
      simpa using this
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => l (b (σ, y + s • z)))
        (l (fderiv ℝ b (σ, y + s • z) (0, z))) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => (σ, y + s • z)) (0, z) s :=
        (hasDerivAt_const s σ).prodMk (by simpa using ((hasDerivAt_id s).smul_const z).const_add y)
      exact l.hasFDerivAt.comp_hasDerivAt s
        ((hb.differentiable one_ne_zero (σ, y + s • z)).hasFDerivAt.comp_hasDerivAt s h1)
    have hpath : Continuous fun s : ℝ => (σ, y + s • z) := by fun_prop
    have hc : Continuous fun s : ℝ => l (fderiv ℝ b (σ, y + s • z) (0, z)) :=
      l.continuous.comp ((hdc.comp hpath).clm_apply continuous_const)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero, hlx] at hFTC
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hFTC
    have h2 : -(∫ s in I, l (fderiv ℝ b (σ, y + s • z) (0, z))) ≤
        ∫ s in I, ρ * ‖fderiv ℝ b (σ, y + s • z)‖ := by
      rw [← integral_neg]
      refine setIntegral_mono (hc.neg.continuousOn.integrableOn_compact isCompact_Icc)
        ((continuous_const.mul (hdc.comp hpath).norm).continuousOn.integrableOn_compact
          isCompact_Icc) fun s => ?_
      refine (neg_le_abs _).trans ((hlw _).trans (((fderiv ℝ b _).le_opNorm _).trans ?_))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Prod.norm_def] using hz) (norm_nonneg _)
    rw [integral_const_mul] at h2
    have h3 : l (b (σ, y + z)) ≤ ‖b (σ, y + z)‖ := (le_abs_self _).trans (hlw _)
    simp only [RCLike.ofReal_real_eq_id, id_eq, hIdef] at *
    linarith
  have hG : Continuous (Function.uncurry fun σ (s : ℝ) => ‖fderiv ℝ b (σ, y + s • z)‖) :=
    (hdc.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_snd.smul continuous_const)))).norm
  have hc1 : Continuous fun σ => ρ * ∫ s in I, ‖fderiv ℝ b (σ, y + s • z)‖ :=
    continuous_const.mul (continuous_parametric_integral_of_continuous hG isCompact_Icc)
  have hc0 : ∀ w, Continuous fun σ : ℝ => ‖b (σ, w)‖ := fun w =>
    (hb.continuous.comp (Continuous.prodMk_left w)).norm
  calc ∫ σ in S, ‖b (σ, y)‖ ≤ ∫ σ in S, (‖b (σ, y + z)‖ + ρ * ∫ s in I, ‖fderiv ℝ b (σ, y + s • z)‖) :=
        setIntegral_mono ((hc0 y).continuousOn.integrableOn_compact hS)
          (((hc0 _).add hc1).continuousOn.integrableOn_compact hS) hstep
    _ = _ := by
        rw [integral_add ((hc0 _).continuousOn.integrableOn_compact hS)
          (hc1.continuousOn.integrableOn_compact hS), integral_const_mul,
          setIntegral_swap volume volume hG hS isCompact_Icc]

/-- A function in `L^k` on a disc, `k ≥ 3`, shrunk by factors in `(0, 1]` and integrated over
the disc and the factors. -/
theorem integral_comp_smul_le {ρ : ℝ} {k : ℕ} (hk : 3 ≤ k)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {c t : ℝ}
    (ht : 0 < t) (h : ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, w z ^ k ≤ c * t ^ k) :
    ∫ s in Icc (0 : ℝ) 1, ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, w (s • z) ≤
      (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ) + c) * t *
        ∫ s in Ioc (0 : ℝ) 1, s ^ (-(2 : ℝ) / k) := by
  set B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 ρ with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hinner : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ z in B, w (s • z) ≤ (volume.real B + c) * t * s ^ (-(2 : ℝ) / k) := fun s hs => by
    have hpos : 0 < s ^ (-(2 : ℝ) / k) := Real.rpow_pos_of_pos hs.1 _
    have hcomp : Continuous fun z => w (s • z) := hw.comp (continuous_const_smul s)
    have hsB : s • B ⊆ B := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hBdef, mem_closedBall_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans hz
    have h' : ∫ z in s • B, w z ^ k ≤ c * t ^ k :=
      (setIntegral_mono_set ((hw.pow k).continuousOn.integrableOn_compact hB)
        (ae_of_all _ fun z => pow_nonneg (hw0 z) k) (LE.le.eventuallyLE hsB)).trans h
    have hsk : (s ^ (-(2 : ℝ) / k)) ^ k = (s ^ 2)⁻¹ := by
      rw [← Real.rpow_mul_natCast hs.1.le, div_mul_cancel₀ _ hk0, Real.rpow_neg hs.1.le,
        Real.rpow_two]
    have hscale : ∫ z in B, w (s • z) ^ k ≤ c * (t * s ^ (-(2 : ℝ) / k)) ^ k := by
      rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => w z ^ k) B hs.1,
        finrank_euclideanSpace_fin, mul_pow, hsk, smul_eq_mul,
        show c * (t ^ k * (s ^ 2)⁻¹) = (s ^ 2)⁻¹ * (c * t ^ k) by ring]
      exact mul_le_mul_of_nonneg_left h' (by positivity)
    exact (setIntegral_le_of_pow_le (p := k) (by omega) (fun z => hw0 _) hB.measure_lt_top.ne
      (hcomp.continuousOn.integrableOn_compact hB)
      ((hcomp.pow k).continuousOn.integrableOn_compact hB) (mul_pos ht hpos) hscale).trans_eq
      (by ring)
  have hexp : (-1 : ℝ) < -(2 : ℝ) / k := by
    rw [lt_div_iff₀ (Nat.cast_pos.2 (by omega))]
    have : (3 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
    linarith
  have hint : IntegrableOn (fun s : ℝ => s ^ (-(2 : ℝ) / k)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hexp)
  have hW : Continuous (Function.uncurry fun (s : ℝ) z => w (s • z)) :=
    hw.comp (continuous_fst.smul continuous_snd)
  have hcont : Continuous fun s : ℝ => ∫ z in B, w (s • z) :=
    continuous_parametric_integral_of_continuous hW hB
  rw [integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  exact setIntegral_mono_on ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self) (hint.const_mul _) measurableSet_Ioc hinner

/-- **From the derivative to the supremum.**  If the integral over the loop of the derivative is in
`L^k` on a disc, `k ≥ 3`, the integral over the loop of the function is bounded on a smaller disc. -/
theorem exists_sup_le (T : ℝ) {r R : ℝ} (hr : r < R) {k : ℕ} (hk : 3 ≤ k) (c₀ c₁ : ℝ) :
    ∃ C, ∀ b : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ 1 b → ∀ t : ℝ, 0 < t →
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          ∫ σ in Icc (-T) T, ‖b (σ, y)‖) ≤ c₀ * t →
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          (∫ σ in Icc (-T) T, ‖fderiv ℝ b (σ, y)‖) ^ k) ≤ c₁ * t ^ k →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ∫ σ in Icc (-T) T, ‖b (σ, y)‖ ≤ C * t := by
  set ρ : ℝ := R - r with hρdef
  have hρ : 0 < ρ := sub_pos.2 hr
  set B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 ρ with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  set A := volume.real B with hAdef
  have hA : 0 < A :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hρ).ne' hB.measure_lt_top.ne
  set S : Set ℝ := Icc (-T) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  set I : Set ℝ := Icc (0 : ℝ) 1 with hIdef
  refine ⟨(c₀ + ρ * ((A + c₁) * ∫ s in Ioc (0 : ℝ) 1, s ^ (-(2 : ℝ) / k))) / A,
    fun b hb t ht h0 h1 y hy => ?_⟩
  set u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ∫ σ in S, ‖b (σ, y)‖ with hu
  set u' : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ∫ σ in S, ‖fderiv ℝ b (σ, y)‖ with hu'
  have hdc : Continuous fun z => fderiv ℝ b z := hb.continuous_fderiv one_ne_zero
  have huc : Continuous u := continuous_parametric_integral_of_continuous
    (f := fun y σ => ‖b (σ, y)‖) (hb.continuous.comp continuous_swap).norm hS
  have hu'c : Continuous u' := continuous_parametric_integral_of_continuous
    (f := fun y σ => ‖fderiv ℝ b (σ, y)‖) (hdc.comp continuous_swap).norm hS
  have hu'0 : ∀ y, 0 ≤ u' y := fun y => integral_nonneg fun σ => norm_nonneg _
  have hyR : ∀ z, ‖z - y‖ ≤ ρ → z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun z hz => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    have := norm_add_le (z - y) y
    rw [sub_add_cancel] at this
    linarith
  have hseg : ∀ z ∈ B, u y ≤ u (y + z) + ρ * ∫ s in I, u' (y + s • z) := fun z hz =>
    loopIntegral_le_add_segment T hb y (mem_closedBall_zero_iff.1 hz)
  -- averaged over the disc
  have hW : Continuous (Function.uncurry fun (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) =>
      u' (y + s • z)) :=
    hu'c.comp (continuous_const.add (continuous_snd.smul continuous_fst))
  have hc2 : Continuous fun z => ρ * ∫ s in I, u' (y + s • z) :=
    continuous_const.mul (continuous_parametric_integral_of_continuous hW isCompact_Icc)
  have hc3 : Continuous fun z => u (y + z) := huc.comp (continuous_const.add continuous_id)
  have havg : A * u y ≤ (∫ z in B, u (y + z)) + ρ * ∫ s in I, ∫ z in B, u' (y + s • z) := by
    calc A * u y = ∫ _ in B, u y := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in B, (u (y + z) + ρ * ∫ s in I, u' (y + s • z)) :=
          setIntegral_mono_on (integrableOn_const hB.measure_lt_top.ne)
            ((hc3.add hc2).continuousOn.integrableOn_compact hB) measurableSet_closedBall hseg
      _ = _ := by
          rw [integral_add (hc3.continuousOn.integrableOn_compact hB)
            (hc2.continuousOn.integrableOn_compact hB), integral_const_mul,
            setIntegral_swap volume volume hW hB isCompact_Icc]
  have htr : MeasurableEmbedding fun z : EuclideanSpace ℝ (Fin 2) => y + z :=
    (Homeomorph.addLeft y).measurableEmbedding
  have hsub : closedBall y ρ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun z hz =>
    hyR z (mem_closedBall_iff_norm.1 hz)
  have hu_le : ∫ z in B, u (y + z) ≤ c₀ * t := by
    have hpre : B = (fun z => y + z) ⁻¹' closedBall y ρ := by
      ext z; simp [hBdef]
    rw [hpre, (measurePreserving_add_left volume y).setIntegral_preimage_emb htr u]
    exact (setIntegral_mono_set (huc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (ae_of_all _ fun z => integral_nonneg fun σ => norm_nonneg _)
      (LE.le.eventuallyLE hsub)).trans h0
  have hJ : ∫ s in I, ∫ z in B, u' (y + s • z) ≤
      (A + c₁) * t * ∫ s in Ioc (0 : ℝ) 1, s ^ (-(2 : ℝ) / k) := by
    refine integral_comp_smul_le hk (hu'c.comp (continuous_const.add continuous_id))
      (fun z => hu'0 _) ht ?_
    have hpre : B = (fun z => y + z) ⁻¹' closedBall y ρ := by
      ext z; simp [hBdef]
    simp only [Function.comp_apply, id_eq, Pi.add_apply]
    rw [← hBdef, hpre,
      (measurePreserving_add_left volume y).setIntegral_preimage_emb htr fun z => u' z ^ k]
    exact (setIntegral_mono_set
      ((hu'c.pow k).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (ae_of_all _ fun z => pow_nonneg (hu'0 z) k) (LE.le.eventuallyLE hsub)).trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hA, mul_comm]
  calc A * u y ≤ _ := havg
    _ ≤ c₀ * t + ρ * ((A + c₁) * t * ∫ s in Ioc (0 : ℝ) 1, s ^ (-(2 : ℝ) / k)) :=
        add_le_add hu_le (mul_le_mul_of_nonneg_left hJ hρ.le)
    _ = _ := by ring

/-- An `L^q` norm between two known ones: `u ^ q ≤ τ ^ q + u ^ n * τ ^ (q - n)` for `q ≤ n`. -/
theorem rpow_le_rpow_add_mul {u τ q : ℝ} {n : ℕ} (hu : 0 ≤ u) (hτ : 0 < τ) (hq0 : 0 ≤ q)
    (hq : q ≤ n) : u ^ q ≤ τ ^ q + u ^ n * τ ^ (q - n) := by
  rcases le_or_gt u τ with h | h
  · exact (Real.rpow_le_rpow hu h hq0).trans (le_add_of_nonneg_right (by positivity))
  · have hu' : 0 < u := hτ.trans h
    calc u ^ q = u ^ n * u ^ (q - n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hu', add_sub_cancel]
      _ ≤ u ^ n * τ ^ (q - n) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hτ h.le (by linarith))
            (pow_nonneg hu n)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

omit [NormedSpace ℝ F] in
/-- The `p`-th power of the integral over the loop, integrated over a disc, is bounded by the
`p`-th powers over the solid torus. -/
theorem exists_integral_pow_le (T : ℝ) {R : ℝ} (hR1 : R ≤ 1) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C, 0 ≤ C ∧ ∀ b : ℝ × EuclideanSpace ℝ (Fin 2) → F, Continuous b → ∀ t : ℝ,
      (∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖b z‖ ^ p) ≤ t ^ p →
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          (∫ σ in Icc (-T) T, ‖b (σ, y)‖) ^ p) ≤ C * t ^ p := by
  refine ⟨(volume.real (Icc (-T) T) + 1) ^ p, by positivity, fun b hb t h => ?_⟩
  set S : Set ℝ := Icc (-T) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  have hf : Continuous fun y => ∫ σ in S, ‖b (σ, y)‖ ^ p :=
    continuous_parametric_integral_of_continuous (f := fun y σ => ‖b (σ, y)‖ ^ p)
      ((hb.comp continuous_swap).norm.pow p) hS
  have hu : Continuous fun y => ∫ σ in S, ‖b (σ, y)‖ :=
    continuous_parametric_integral_of_continuous (f := fun y σ => ‖b (σ, y)‖)
      (hb.comp continuous_swap).norm hS
  have hD : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := isCompact_closedBall _ _
  calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, (∫ σ in S, ‖b (σ, y)‖) ^ p
      ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          (volume.real S + 1) ^ p * ∫ σ in S, ‖b (σ, y)‖ ^ p := by
        refine setIntegral_mono ((hu.pow p).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)) ((continuous_const.mul hf).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)) fun y => ?_
        exact pow_setIntegral_le hp (fun σ => norm_nonneg _) hS.measure_lt_top.ne
          ((hb.comp (Continuous.prodMk_left y)).norm.continuousOn.integrableOn_compact hS)
          (((hb.comp (Continuous.prodMk_left y)).norm.pow p).continuousOn.integrableOn_compact hS)
    _ ≤ (volume.real S + 1) ^ p *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ σ in S, ‖b (σ, y)‖ ^ p := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hf.continuousOn.integrableOn_compact
          hD) (ae_of_all _ fun y => integral_nonneg fun σ => by positivity)
          (LE.le.eventuallyLE (closedBall_subset_closedBall hR1))) (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by positivity)
        rw [← setIntegral_swap volume volume (G := fun σ y => ‖b (σ, y)‖ ^ p) (hb.norm.pow p) hS hD,
          Measure.volume_eq_prod, setIntegral_prod (fun z => ‖b z‖ ^ p)
            ((hb.norm.pow p).continuousOn.integrableOn_compact (hS.prod hD))]

/-- The `2 p`-th power of the integral over the loop, integrated over a smaller disc, is bounded by
the `p`-th powers of the function and of its derivative over the solid torus. -/
theorem exists_integral_pow_two_mul_le (T : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) {p : ℕ}
    (hp : 1 ≤ p) :
    ∃ C, 0 ≤ C ∧ ∀ b : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ 1 b → ∀ t : ℝ,
      (∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖b z‖ ^ p) ≤ t ^ p →
      (∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖fderiv ℝ b z‖ ^ p) ≤ t ^ p →
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          (∫ σ in Icc (-T) T, ‖b (σ, y)‖) ^ (2 * p)) ≤ C * t ^ (2 * p) := by
  obtain ⟨C, hC, hC'⟩ := exists_integral_sq_le (F := F) T hR hR1 hp
  refine ⟨((volume.real (Icc (-T) T) + 1) ^ p) ^ 2 * (2 * C) ^ 2, by positivity,
    fun b hb t h0 h1 => ?_⟩
  set S : Set ℝ := Icc (-T) T with hSdef
  have hS : IsCompact S := isCompact_Icc
  set D : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    S ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 with hDdef
  have hD : IsCompact D := hS.prod (isCompact_closedBall _ _)
  have hbc := hb.continuous
  have hf : Continuous fun y => ∫ σ in S, ‖b (σ, y)‖ ^ p :=
    continuous_parametric_integral_of_continuous (f := fun y σ => ‖b (σ, y)‖ ^ p)
      ((hbc.comp continuous_swap).norm.pow p) hS
  have hu : Continuous fun y => ∫ σ in S, ‖b (σ, y)‖ :=
    continuous_parametric_integral_of_continuous (f := fun y σ => ‖b (σ, y)‖)
      (hbc.comp continuous_swap).norm hS
  have hsum : (∫ z in D, (‖b z‖ ^ p + ‖fderiv ℝ b z‖ ^ p)) ≤ 2 * t ^ p := by
    rw [integral_add (f := fun z => ‖b z‖ ^ p) (g := fun z => ‖fderiv ℝ b z‖ ^ p)
      ((hbc.norm.pow p).continuousOn.integrableOn_compact hD)
      (((hb.continuous_fderiv one_ne_zero).norm.pow p).continuousOn.integrableOn_compact hD)]
    linarith
  calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, (∫ σ in S, ‖b (σ, y)‖) ^ (2 * p)
      ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          ((volume.real S + 1) ^ p) ^ 2 * (∫ σ in S, ‖b (σ, y)‖ ^ p) ^ 2 := by
        refine setIntegral_mono ((hu.pow _).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)) ((continuous_const.mul (hf.pow 2)).continuousOn
          |>.integrableOn_compact (isCompact_closedBall _ _)) fun y => ?_
        simp only
        rw [mul_comm 2 p, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (pow_nonneg (integral_nonneg fun σ => norm_nonneg _) p)
          (pow_setIntegral_le hp (fun σ => norm_nonneg _) hS.measure_lt_top.ne
            ((hbc.comp (Continuous.prodMk_left y)).norm.continuousOn.integrableOn_compact hS)
            (((hbc.comp (Continuous.prodMk_left y)).norm.pow p).continuousOn.integrableOn_compact
              hS)) 2
    _ ≤ ((volume.real S + 1) ^ p) ^ 2 * (C * (2 * t ^ p)) ^ 2 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hC' b hb).trans (pow_le_pow_left₀
          (mul_nonneg hC (integral_nonneg fun z => by positivity))
          (mul_le_mul_of_nonneg_left hsum hC) 2)) (by positivity)
    _ = _ := by rw [mul_comm 2 p, pow_mul t]; ring

/-- **The supremum from two derivatives, or from one if `p ≥ 3`.** -/
theorem exists_sup_le_of_order (T : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {m p i : ℕ}
    (hp : 2 ≤ p) (hi : i + 2 ≤ m ∨ (i + 1 ≤ m ∧ 3 ≤ p)) :
    ∃ C, ∀ a : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ ∞ a → ∀ t : ℝ, 0 < t →
      (∀ j ≤ m, (∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖iteratedFDeriv ℝ j a z‖ ^ p) ≤ t ^ p) →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖ ≤ C * t := by
  set R : ℝ := (r + 1) / 2 with hR
  have hR1 : R < 1 := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨C₁, hC₁, hC₁'⟩ :=
    exists_integral_pow_le (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×i]→L[ℝ] F) T hR1.le
      (p := p) (by omega)
  set c₀ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) + C₁ with hc₀
  have hL1 : ∀ a : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ ∞ a → ∀ t : ℝ, 0 < t →
      (∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖iteratedFDeriv ℝ i a z‖ ^ p) ≤ t ^ p →
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        ∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ≤ c₀ * t := fun a ha t ht h => by
    have hc : Continuous (iteratedFDeriv ℝ i a) :=
      ha.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
    have hu : Continuous fun y => ∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖ :=
      continuous_parametric_integral_of_continuous
        (f := fun y σ => ‖iteratedFDeriv ℝ i a (σ, y)‖) (hc.comp continuous_swap).norm isCompact_Icc
    exact setIntegral_le_of_pow_le (p := p) (by omega)
      (fun y => integral_nonneg fun σ => norm_nonneg _) (isCompact_closedBall _ _).measure_lt_top.ne
      (hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      ((hu.pow p).continuousOn.integrableOn_compact (isCompact_closedBall _ _)) ht
      (hC₁' _ hc t h)
  have hd1 : ∀ a : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ ∞ a → ∀ j : ℕ,
      ContDiff ℝ 1 (iteratedFDeriv ℝ j a) := fun a ha j =>
    ha.iteratedFDeriv_right (WithTop.coe_le_coe.2 le_top)
  rcases hi with hi | ⟨hi, hp3⟩
  · obtain ⟨C₂, -, hC₂⟩ := exists_integral_pow_two_mul_le
      (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×(i + 1)]→L[ℝ] F) T hR0 hR1 (p := p) (by omega)
    obtain ⟨C, hC⟩ := exists_sup_le (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×i]→L[ℝ] F) T
      (show r < R by linarith) (k := 2 * p) (by omega) c₀ C₂
    refine ⟨C, fun a ha t ht h => hC _ (hd1 a ha i) t ht (hL1 a ha t ht (h i (by omega))) ?_⟩
    simp only [norm_fderiv_iteratedFDeriv]
    exact hC₂ _ (hd1 a ha (i + 1)) t (h _ (by omega))
      (by simpa only [norm_fderiv_iteratedFDeriv] using h (i + 2) hi)
  · obtain ⟨C₂, -, hC₂⟩ := exists_integral_pow_le
      (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×(i + 1)]→L[ℝ] F) T hR1.le (p := p) (by omega)
    obtain ⟨C, hC⟩ := exists_sup_le (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×i]→L[ℝ] F) T
      (show r < R by linarith) (k := p) hp3 c₀ C₂
    refine ⟨C, fun a ha t ht h => hC _ (hd1 a ha i) t ht (hL1 a ha t ht (h i (by omega))) ?_⟩
    simp only [norm_fderiv_iteratedFDeriv]
    exact hC₂ _ (hd1 a ha (i + 1)).continuous t (h _ hi)

/-- **The inequality for one order `1 ≤ i ≤ m`.** -/
theorem exists_integral_rpow_le (T : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {m p i : ℕ}
    (hp : 2 ≤ p) (hi : 1 ≤ i) (him : i ≤ m) :
    ∃ K, 0 ≤ K ∧ ∀ a : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ ∞ a → ∀ t : ℝ, 0 < t →
      (∀ j ≤ m, (∫ z in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖iteratedFDeriv ℝ j a z‖ ^ p) ≤ t ^ p) →
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          (∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ ((m * p : ℕ) / i : ℝ)) ≤
        K * t ^ ((m * p : ℕ) / i : ℝ) := by
  set q : ℝ := ((m * p : ℕ) : ℝ) / i with hq
  set B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hq0 : 0 ≤ q := by positivity
  have hu : ∀ a : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ ∞ a →
      Continuous fun y => ∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖ := fun a ha =>
    continuous_parametric_integral_of_continuous (f := fun y σ => ‖iteratedFDeriv ℝ i a (σ, y)‖)
      ((ha.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).comp continuous_swap).norm
      isCompact_Icc
  have hu0 : ∀ (a : ℝ × EuclideanSpace ℝ (Fin 2) → F) y,
      0 ≤ ∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖ :=
    fun a y => integral_nonneg fun σ => norm_nonneg _
  rcases (show i + 2 ≤ m ∨ i + 1 = m ∨ i = m by omega) with hlow | hmid | htop
  · obtain ⟨C, hC⟩ := exists_sup_le_of_order (F := F) T hr hr1 hp (.inl hlow)
    refine ⟨volume.real B * |C| ^ q, by positivity, fun a ha t ht h => ?_⟩
    calc ∫ y in B, (∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ q
        ≤ ∫ _ in B, |C| ^ q * t ^ q := by
          refine setIntegral_mono_on (((hu a ha).rpow_const fun y => .inr hq0).continuousOn
            |>.integrableOn_compact hBc) (integrableOn_const hBc.measure_lt_top.ne)
            measurableSet_closedBall fun y hy => ?_
          rw [← Real.mul_rpow (abs_nonneg C) ht.le]
          exact Real.rpow_le_rpow (hu0 a y) ((hC a ha t ht h y hy).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le)) hq0
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_assoc]
  · obtain ⟨C, hC0, hC⟩ := exists_integral_pow_two_mul_le
      (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×i]→L[ℝ] F) T hr hr1 (p := p) (by omega)
    refine ⟨volume.real B + C, by positivity, fun a ha t ht h => ?_⟩
    have hn : q ≤ (2 * p : ℕ) := by
      rw [hq, div_le_iff₀ (Nat.cast_pos.2 (by omega))]
      exact_mod_cast (show m * p ≤ 2 * p * i by subst hmid; nlinarith)
    have h2 := hC _ (ha.iteratedFDeriv_right (m := 1) (WithTop.coe_le_coe.2 le_top)) t (h i him)
      (by simpa only [norm_fderiv_iteratedFDeriv] using h (i + 1) (by omega))
    have hint : IntegrableOn
        (fun y => (∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ (2 * p) *
          t ^ (q - (2 * p : ℕ))) B :=
      (((hu a ha).pow _).mul continuous_const).continuousOn.integrableOn_compact hBc
    calc ∫ y in B, (∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ q
        ≤ ∫ y in B, (t ^ q + (∫ σ in Icc (-T) T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ (2 * p) *
            t ^ (q - (2 * p : ℕ))) :=
          setIntegral_mono (((hu a ha).rpow_const fun y => .inr hq0).continuousOn
            |>.integrableOn_compact hBc) ((integrableOn_const hBc.measure_lt_top.ne).add hint)
            fun y => rpow_le_rpow_add_mul (hu0 a y) ht hq0 hn
      _ = volume.real B * t ^ q + (∫ y in B, (∫ σ in Icc (-T) T,
            ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ (2 * p)) * t ^ (q - (2 * p : ℕ)) := by
          have hcst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => t ^ q) B :=
            integrableOn_const hBc.measure_lt_top.ne
          rw [integral_add hcst hint, setIntegral_const, smul_eq_mul, integral_mul_const]
      _ ≤ volume.real B * t ^ q + C * t ^ (2 * p) * t ^ (q - (2 * p : ℕ)) := by gcongr
      _ = _ := by
          rw [mul_assoc C, ← Real.rpow_natCast t, ← Real.rpow_add ht, add_sub_cancel, add_mul]
  · obtain ⟨C, hC0, hC⟩ := exists_integral_pow_le
      (F := (ℝ × EuclideanSpace ℝ (Fin 2)) [×i]→L[ℝ] F) T hr1.le (p := p) (by omega)
    refine ⟨C, hC0, fun a ha t ht h => ?_⟩
    have hqp : q = (p : ℕ) := by
      rw [hq, htop, Nat.cast_mul, mul_div_cancel_left₀]
      exact Nat.cast_ne_zero.2 (by omega)
    simp only [hqp, Real.rpow_natCast]
    exact hC _ (ha.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)) t (h i him)

end InstantonFloer.Closed.LoopSobolev

namespace InstantonFloer.Closed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open LoopSobolev in
/-- **Sobolev inequalities for loop integrals.**  With `I i y` the integral over `[-T, T] × {y}`
of the norm of the `i`-th derivative of `a`, and `N` the `L^p_m` norm of `a` over the solid torus
`[-T, T] × D²`, on the disc of radius `r < 1` the supremum of `I 0` is at most `C N` and, for
`1 ≤ i ≤ m`, the integral of `I i ^ (m p / i)` is at most `(C N) ^ (m p / i)`. -/
theorem exists_loopSobolev {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hr1 : r < 1) (m p : ℕ)
    (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℝ × EuclideanSpace ℝ (Fin 2) → F, ContDiff ℝ ∞ a →
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ∫ σ in -T..T, ‖iteratedFDeriv ℝ 0 a (σ, y)‖ ≤
          C * (∫ t in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j a t‖ ^ p) ^ (1 / (p : ℝ))) ∧
      ∀ i, 1 ≤ i → i ≤ m →
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
            (∫ σ in -T..T, ‖iteratedFDeriv ℝ i a (σ, y)‖) ^ ((m * p : ℕ) / i : ℝ) ≤
          (C * (∫ t in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j a t‖ ^ p) ^ (1 / (p : ℝ))) ^
              ((m * p : ℕ) / i : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := exists_sup_le_of_order (F := F) T hr hr1 (m := m) (i := 0) hp
    (by rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | h <;> omega)
  choose K hK0 hK using fun i : {i : ℕ // 1 ≤ i ∧ i ≤ m} =>
    exists_integral_rpow_le (F := F) T hr hr1 hp i.2.1 i.2.2
  have hfin : Finite {i : ℕ // 1 ≤ i ∧ i ≤ m} :=
    Set.finite_coe_iff.2 ((Set.finite_Iic m).subset fun i hi => hi.2)
  obtain ⟨Kmax, hKmax⟩ := (Set.finite_range K).bddAbove
  set C : ℝ := max 1 (max C₀ Kmax) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_le_one.trans hC1, fun a ha => ?_⟩
  simp only [intervalIntegral.integral_of_le (neg_le_self hT), ← integral_Icc_eq_integral_Ioc]
  set S := Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 with hSdef
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  set J := ∫ t in S, ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j a t‖ ^ p with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun z => by positivity
  set N := J ^ (1 / (p : ℝ)) with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg hJ0 _
  have hNp : N ^ p = J := by
    rw [hN, one_div, Real.rpow_inv_natCast_pow hJ0 (by omega)]
  have hc : ∀ j, Continuous fun z => ‖iteratedFDeriv ℝ j a z‖ ^ p := fun j =>
    (ha.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).norm.pow p
  have hbound : ∀ t, N < t → ∀ j ≤ m, (∫ z in S, ‖iteratedFDeriv ℝ j a z‖ ^ p) ≤ t ^ p := by
    intro t ht j hj
    refine le_trans ?_ (hNp.symm.le.trans (pow_le_pow_left₀ hN0 ht.le p))
    exact setIntegral_mono ((hc j).continuousOn.integrableOn_compact hS)
      ((continuous_finsetSum _ fun j _ => hc j).continuousOn.integrableOn_compact hS) fun z =>
        Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j a z‖ ^ p)
          (fun j _ => by positivity) (Finset.mem_range.2 (by omega))
  refine ⟨fun y hy => ?_, fun i hi him => ?_⟩
  · have hlim : Filter.Tendsto (fun t => C * t) (𝓝[>] N) (𝓝 (C * N)) :=
      ((continuous_id.tendsto N).const_mul C).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hC₀ a ha t (hN0.trans_lt ht) (hbound t ht) y hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hN0.trans ht.le))
  · set q : ℝ := ((m * p : ℕ) : ℝ) / i with hq
    have hq1 : 1 ≤ q := by
      rw [hq, one_le_div (Nat.cast_pos.2 hi)]
      exact_mod_cast him.trans (Nat.le_mul_of_pos_right m (by omega))
    have hlim : Filter.Tendsto (fun t => (C * t) ^ q) (𝓝[>] N) (𝓝 ((C * N) ^ q)) :=
      (((continuous_id.tendsto N).const_mul C).rpow_const
        (.inr (zero_le_one.trans hq1))).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (hK ⟨i, hi, him⟩ a ha t (hN0.trans_lt ht) (hbound t ht)).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hC1) (hN0.trans ht.le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hN0.trans ht.le) _)
    calc K ⟨i, hi, him⟩ ≤ C := (hKmax (mem_range_self _)).trans ((le_max_right _ _).trans
          (le_max_right _ _))
      _ = C ^ (1 : ℝ) := (Real.rpow_one C).symm
      _ ≤ C ^ q := Real.rpow_le_rpow_of_exponent_le hC1 hq1

end InstantonFloer.Closed
