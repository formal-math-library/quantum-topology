/-
The value of a form at the centre of a ball in a chart.
-/
import Canon.Lemmas.Gauge.RadialGauge.Bounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CentreBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormInCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart

/-!
# Forms on balls in charts

A one-form on a Riemannian four-manifold with values in a bundle is read in a chart adapted to a
gauge.

## Main results

* `FurtherProofs.PropertyP.IsFrameChart.exists_fields`: the frame in an adapted chart.
* `FurtherProofs.InstantonKnot.exists_norm_le_of_chart`: the bound at the centre of a ball.
-/

open Set Metric MeasureTheory Module Manifold
open scoped Manifold ContDiff RealInnerProductSpace NNReal Topology

noncomputable section

namespace FurtherProofs

open InstantonKnot PropertyP

/-- The model space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **The frame in an adapted chart.** -/
theorem PropertyP.IsFrameChart.exists_fields {e : Fin 4 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {p : E₄ → M} {r : M → E₄} {R θ : ℝ}
    (h : IsFrameChart he p r R θ) : ∃ (X : Fin 4 → E₄ → E₄) (c : ℝ) (Λ : ℝ≥0), 0 < c ∧ c ≤ 1 ∧
      IsFieldBound c Λ X (closedBall 0 (R / 2)) ∧
      ∀ y ∈ closedBall (0 : E₄) (R / 2), ∀ j, mfderiv 𝓘(ℝ, E₄) I p y (X j y) = e j (p y) := by
  have hR := h.pos
  have hsub : closedBall (0 : E₄) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hr {y : E₄} (hy : y ∈ ball (0 : E₄) R) : ContMDiffAt I 𝓘(ℝ, E₄) ∞ r (p y) :=
    h.contMDiffOn_inv.contMDiffAt (h.isOpen_image.mem_nhds (mem_image_of_mem p hy))
  have hp {y : E₄} (hy : y ∈ ball (0 : E₄) R) : ContMDiffAt 𝓘(ℝ, E₄) I ∞ p y :=
    h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)
  let X₀ : Fin 4 → E₄ → E₄ := fun j y => frameDeriv e j r (p y)
  have hX₀ (j : Fin 4) : ContDiffOn ℝ ∞ (X₀ j) (ball 0 R) := fun y hy =>
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_frameDeriv
      ((he.contMDiffOn j).contMDiffAt Filter.univ_mem) (hr hy)).comp y (hp hy))).contDiffWithinAt
  have hXp {y : E₄} (hy : y ∈ ball (0 : E₄) R) (j : Fin 4) :
      mfderiv 𝓘(ℝ, E₄) I p y (X₀ j y) = e j (p y) := by
    have h1 : p ∘ r =ᶠ[𝓝 (p y)] id := by
      filter_upwards [h.isOpen_image.mem_nhds (mem_image_of_mem p hy)]
      rintro _ ⟨z, hz, rfl⟩
      exact congrArg p (h.left_inv z hz)
    have h2 := mfderiv_comp (p y) ((hp ((h.left_inv y hy).symm ▸ hy)).mdifferentiableAt (by simp))
      ((hr hy).mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq, mfderiv_id] at h2
    have h3 : (e j (p y) : E) = mfderiv 𝓘(ℝ, E₄) I p (r (p y)) (X₀ j y) :=
      congrArg (fun L : E →L[ℝ] E => L (e j (p y))) h2
    have h4 : ∀ z, z = y → (mfderiv 𝓘(ℝ, E₄) I p z (X₀ j y) : E) =
        mfderiv 𝓘(ℝ, E₄) I p y (X₀ j y) := by
      rintro z rfl
      rfl
    exact (h3.trans (h4 _ (h.left_inv y hy))).symm
  let χ : ContDiffBump (0 : E₄) := ⟨R / 2, 3 / 4 * R, by linarith, by linarith⟩
  have hχ : closedBall (0 : E₄) χ.rOut ⊆ ball 0 R :=
    closedBall_subset_ball (show 3 / 4 * R < R by linarith)
  have hχ1 {y : E₄} (hy : y ∈ closedBall (0 : E₄) (R / 2)) (j : Fin 4) :
      χ y • X₀ j y = X₀ j y := by
    rw [χ.one_of_mem_closedBall hy, one_smul]
  obtain ⟨c, Λ, hc, hc1, hX⟩ := exists_isFieldBound (X := fun j y => χ y • X₀ j y)
    (fun j => (Gauge.RadialGauge.contDiff_bump_smul χ isOpen_ball hχ (hX₀ j)).of_le
      (WithTop.coe_le_coe.2 le_top)) (isCompact_closedBall 0 (R / 2)) fun y hy => by
      simp only [hχ1 hy]
      refine Fintype.linearIndependent_iff.2 fun a ha => ?_
      refine Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ (p y))) a ?_
      have h1 := (map_sum (mfderiv 𝓘(ℝ, E₄) I p y) (fun j => a j • X₀ j y) Finset.univ).symm.trans
        ((congrArg (mfderiv 𝓘(ℝ, E₄) I p y) ha).trans (map_zero (mfderiv 𝓘(ℝ, E₄) I p y)))
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      exact ((map_smul (mfderiv 𝓘(ℝ, E₄) I p y) (a j) (X₀ j y)).trans
        (congrArg (a j • ·) (hXp (hsub hy) j))).symm
  exact ⟨_, c, Λ, hc, hc1, hX, fun y hy j => (congrArg _ (hχ1 hy j)).trans (hXp (hsub hy) j)⟩

namespace InstantonKnot

variable {T : MetricFrame I M 4} {k : T.Index} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature in a gauge is bounded by the curvature. -/
theorem MetricBundle.norm_gaugeCurvature_le [BoundarylessManifold I M] {F : MetricBundle T V}
    {x : M} (hk : x ∈ T.source k) {K : ℝ} (hK : ∀ i j, ‖F.curvatureMap i j x‖ ≤ K) (i j : Fin 4) :
    ‖F.gaugeCurvature k i j x‖ ≤ 16 * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  obtain ⟨p, rfl⟩ := (F.turn k x).surjective q
  rw [← sum_turn_curvatureMap hk, (F.turn k x).norm_map]
  have h1 (a b : Fin 4) : ‖(T.turn k x i a * T.turn k x j b) •
      F.turn k x (F.curvatureMap a b x p)‖ ≤ K * ‖p‖ := by
    rw [norm_smul, norm_mul, (F.turn k x).norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (T.abs_turn_le_one k x i a)
      (norm_nonneg _) (T.abs_turn_le_one k x j b))).trans ?_
    exact ((F.curvatureMap a b x).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (hK a b) (norm_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => h1 a b)).trans_eq ?_)
  simp
  ring

variable (V) in
/-- **The bound at the centre of a ball** in a chart. -/
theorem exists_norm_le_of_chart [BoundarylessManifold I M] {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (Λ : ℝ≥0) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : MetricFrame I M 4) (k : T.Index) (F : MetricBundle T V)
      (a : M → PiLp 2 fun _ : Fin 4 => V) (p : E₄ → T.piece k) (r : T.piece k → E₄)
      (X : Fin 4 → E₄ → E₄) (R θ ρ K m : ℝ),
      IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ → θ ≤ 1 → 0 < ρ → ρ ≤ 1 → ρ < R →
      IsFieldBound c Λ X (ball 0 ρ) →
      (∀ y ∈ ball (0 : E₄) ρ, ∀ j, mfderiv 𝓘(ℝ, E₄) I p y (X j y) = T.gaugeFrame k j (p y)) →
      (∀ y ∈ ball (0 : E₄) ρ, ∀ i j m, |T.leviCivita k i j m (p y)| ≤ L) → F.forms.IsSmooth a →
      (∀ y ∈ ball (0 : E₄) ρ, (∀ i j, ‖F.curvatureMap i j (p y)‖ ≤ K) ∧ ‖a (p y)‖ ≤ m ∧
        ‖∑ i, valueSymbol V i (F.forms.deriv i a (p y))‖ ≤ m) →
      ‖a (p 0)‖ ≤
        C * ((ρ + ρ ^ 2 * K) * m + (ρ ^ 4)⁻¹ * ∫ y in ball (0 : E₄) ρ, ‖a (p y)‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_centre_le_of_potential V hc hc1 Λ
  refine ⟨C * (1024 + 64 * L), by positivity,
    fun T k F a p r X R θ ρ K m h hθ hρ hρ1 hρR hX hpX hT ha hm => ?_⟩
  set he := T.isLocalFrameOn_gaugeFrame k
  have hsub := ball_subset_ball (x := (0 : E₄)) hρR.le
  have h0 := mem_ball_self (x := (0 : E₄)) hρ
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hm 0 h0).1 0 0)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 h0).2.1
  have hp {y : E₄} (hy : y ∈ ball (0 : E₄) R) : MDifferentiableAt 𝓘(ℝ, E₄) I p y :=
    (h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hB (i : Fin 4) : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ fun z : T.piece k => F.gaugeForm k i z :=
    fun z => (F.contMDiffAt_gaugeForm z.2 i).comp z (contMDiff_subtype_val z)
  obtain ⟨A, hA, hAe, hAd⟩ := exists_formPullback he isOpen_ball h.contMDiffOn hB
  have hAX {y : E₄} (hy : y ∈ ball (0 : E₄) ρ) (j : Fin 4) :
      A y (X j y) = F.gaugeForm k j (p y) := by
    rw [hAe, hpX y hy j]
    exact Manifold.ofFrame_apply_frame he (fun i z => F.gaugeForm k i z) j (p y)
  have hskew (i : Fin 4) (z : M) (q q' : V) :
      ⟪F.gaugeForm k i z q, q'⟫ + ⟪q, F.gaugeForm k i z q'⟫ = 0 := by
    simp only [MetricBundle.gaugeForm_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add, F.inner_form, mul_zero,
      Finset.sum_const_zero]
  -- the curvature in coordinates
  have hcurv (x : E₄) (hx : x ∈ ball (0 : E₄) ρ) (i j : Fin 4) :
      ‖fderiv ℝ A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ A x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
          ⁅A x (EuclideanSpace.single i 1), A x (EuclideanSpace.single j 1)⁆‖ ≤ 1024 * K := by
    have h1 : fderiv ℝ A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ A x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
          ⁅A x (EuclideanSpace.single i 1), A x (EuclideanSpace.single j 1)⁆ = ∑ a, ∑ b,
            (frameCoeff he p x a i * frameCoeff he p x b j) • F.gaugeCurvature k a b (p x) := by
      have h3 (a b : Fin 4) :
          frameDeriv (T.gaugeFrame k) a (fun z => F.gaugeForm k b z) (p x) =
            frameDeriv (T.gauge k) a (F.gaugeForm k b) (p x) :=
        (T.frameDeriv_gaugeFrame k
          ((F.contMDiffAt_gaugeForm (p x).2 b).mdifferentiableAt (by simp)) a).trans
          ((map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)).symm
      have h4 : ⁅A x (EuclideanSpace.single i 1), A x (EuclideanSpace.single j 1)⁆ =
          ∑ a, ∑ b, (frameCoeff he p x a i * frameCoeff he p x b j) •
            ⁅F.gaugeForm k a (p x), F.gaugeForm k b (p x)⁆ := by
        rw [hAe, hAe]
        simp only [Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub,
          Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => congrArg (· • _) (mul_comm _ _)))
      rw [hAd x (hsub hx), h4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [h3, T.structureFunction_gaugeFrame, MetricBundle.gaugeCurvature]
      refine (smul_add (frameCoeff he p x a i * frameCoeff he p x b j) _ _).symm.trans
        (congrArg _ ?_)
      abel
    rw [h1]
    have h2 (a i : Fin 4) : |frameCoeff he p x a i| ≤ 2 := by
      have h3 := h.abs_sub_le x (hsub hx) a i
      have h4 : |(1 : Matrix (Fin 4) (Fin 4) ℝ) a i| ≤ 1 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      have h5 := abs_sub_abs_le_abs_sub (frameCoeff he p x a i)
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) a i)
      linarith
    have h3 (a b : Fin 4) : ‖(frameCoeff he p x a i * frameCoeff he p x b j) •
        F.gaugeCurvature k a b (p x)‖ ≤ 2 * 2 * (16 * K) := by
      rw [norm_smul, norm_mul]
      exact mul_le_mul (mul_le_mul (h2 a i) (h2 b j) (norm_nonneg _) zero_le_two)
        (MetricBundle.norm_gaugeCurvature_le (p x).2 (hm x hx).1 a b) (norm_nonneg _) (by norm_num)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => h3 a b)).trans_eq ?_)
    simp
    ring
  -- the equation in coordinates
  have hr : ContMDiff I 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => V) ∞ fun z : T.piece k => F.forms.read k a z :=
    fun z => (ha.contMDiffAt z.2).comp z (contMDiff_subtype_val z)
  have hv : ContDiffOn ℝ 1 (fun y => F.forms.read k a (p y)) (ball 0 R) :=
    (contMDiffOn_iff_contDiffOn.1 (hr.comp_contMDiffOn h.contMDiffOn)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hn (y : E₄) : ‖F.forms.read k a (p y)‖ = ‖a (p y)‖ := (F.forms.turn k (p y)).norm_map _
  have hD (y : E₄) (hy : y ∈ ball (0 : E₄) ρ) : ‖∑ j, valueSymbol V j
      (fderiv ℝ (fun y => F.forms.read k a (p y)) y (X j y) +
        mapForm 4 (A y (X j y) : V →ₗ[ℝ] V) (F.forms.read k a (p y)))‖ ≤ m + 64 * L * m := by
    set x := p y
    set q := F.forms.read k a x with hq
    have hqm : ‖q‖ ≤ m := (hn y).trans_le (hm y hy).2.1
    have h1 (j : Fin 4) : fderiv ℝ (fun y => F.forms.read k a (p y)) y (X j y) =
        frameDeriv (T.gaugeFrame k) j (fun z => F.forms.read k a z) x := by
      have h2 := mfderiv_comp y (hr.mdifferentiable (by simp) (p y)) (hp (hsub hy))
      rw [mfderiv_eq_fderiv] at h2
      refine (DFunLike.congr_fun h2 (X j y)).trans ?_
      exact congrArg (mfderiv I 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => V)
        (fun z : T.piece k => F.forms.read k a z) x) (hpX y hy j)
    have h2 := MetricBundle.turn_sum_deriv (F := F.forms) (F' := F.values) (γ := valueSymbol V)
      (x := x) (fun j b => F.values_turn_valueSymbol k x j b) (ha.isDiffAt _)
    have h3 : ∑ j, valueSymbol V j (fderiv ℝ (fun y => F.forms.read k a (p y)) y (X j y) +
        mapForm 4 (A y (X j y) : V →ₗ[ℝ] V) q) =
        F.values.turn k x (∑ j, valueSymbol V j (F.forms.deriv j a x)) +
          ∑ i, valueSymbol V i (mapForm 4 (F.gaugeForm k i x : V →ₗ[ℝ] V) q -
            F.forms.gaugeForm k i x q) := by
      rw [h2]
      simp only [h1, hAX hy, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    have h4 (i : Fin 4) : ‖mapForm 4 (F.gaugeForm k i x : V →ₗ[ℝ] V) q -
        F.forms.gaugeForm k i x q‖ ≤ 16 * L * m := by
      have h5 (j : Fin 4) : ‖(mapForm 4 (F.gaugeForm k i x : V →ₗ[ℝ] V) q -
          F.forms.gaugeForm k i x q) j‖ ≤ 4 * L * m := by
        rw [PiLp.sub_apply, MetricBundle.forms_gaugeForm_apply, mapForm_apply,
          ContinuousLinearMap.coe_coe, sub_sub_cancel]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans_eq
          (b := ∑ _ : Fin 4, L * m) (by simp; ring))
        rw [norm_smul]
        exact mul_le_mul (hT y hy i j l) ((PiLp.norm_apply_le q l).trans hqm) (norm_nonneg _) hL
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h5 j) 2).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := mul_nonneg hL hm0
      push_cast
      nlinarith [mul_nonneg this this]
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ => ((isDiracSymbol_valueSymbol (V := V)).norm_map i _).trans_le
        (h4 i)).trans_eq (by simp; ring))))
    rw [(F.values.turn k x).norm_map]
    exact (hm y hy).2.2
  have key := hC X A (fun y => F.forms.read k a (p y)) ρ R (1024 * K) m (m + 64 * L * m) hρ hρ1 hρR
    hX hA (fun x _ w q q' => ?_) hcurv hv (fun y hy => (hn y).trans_le (hm y hy).2.1) hD
  · simp only [hn] at key
    refine key.trans ((mul_le_mul_of_nonneg_left ?_ hC0.le).trans_eq (mul_assoc _ _ _).symm)
    have hJ : 0 ≤ (ρ ^ 4)⁻¹ * ∫ y in ball (0 : E₄) ρ, ‖a (p y)‖ := by positivity
    have h1 : 0 ≤ ρ * m := by positivity
    have h2 : 0 ≤ ρ ^ 2 * K * m := by positivity
    nlinarith [mul_nonneg hL hJ, mul_nonneg hL h2]
  · simp only [hAe, _root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add, hskew, mul_zero,
      Finset.sum_const_zero]

end InstantonKnot

end FurtherProofs
