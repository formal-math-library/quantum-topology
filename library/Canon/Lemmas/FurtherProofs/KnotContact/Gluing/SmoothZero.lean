/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Unknowns
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The small solution depends differentiably on the data

A quasilinear map is strictly differentiable where its values are inside the ball of its
coefficients.  So the small solution of a quasilinear equation is a continuously differentiable
function of the values prescribed for it.

## Main results

* `KnotContact.Gluing.hasStrictFDerivAt_op`: quasilinear maps are strictly differentiable.
* `KnotContact.Gluing.exists_smooth_small_solution`: **the small solution.**
* `KnotContact.Gluing.IsTriangular.exists_smooth_small_solution`: the same with unknowns.
-/

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- A map with a strict derivative at each point of an open set is continuously differentiable
there. -/
theorem contDiffOn_one_of_hasStrictFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s)
    (h : ∀ x ∈ s, ∃ f' : E →L[ℝ] F, HasStrictFDerivAt f f' x) : ContDiffOn ℝ 1 f s := by
  have h' : ∀ x ∈ s, HasStrictFDerivAt f (fderiv ℝ f x) x := fun x hx => by
    obtain ⟨f', hf'⟩ := h x hx
    rwa [hf'.hasFDerivAt.fderiv]
  have hc : ContinuousOn (fderiv ℝ f) s := fun x hx => ContinuousAt.continuousWithinAt <| by
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨u, hu, hfu⟩ := (h' x hx).approximates_deriv_on_nhds (c := (ε / 2).toNNReal)
      (Or.inr (Real.toNNReal_pos.2 (half_pos hε)))
    filter_upwards [eventually_mem_nhds_iff.2 hu, hs.mem_nhds hx] with y hy hys
    have h1 : HasFDerivAt (fun z => f z - fderiv ℝ f x z) (fderiv ℝ f y - fderiv ℝ f x) y :=
      (h' y hys).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
    rw [dist_eq_norm]
    refine (h1.le_of_lip' (half_pos hε).le ?_).trans_lt (half_lt_self hε)
    filter_upwards [hy] with z hz
    have h2 := hfu z hz y (mem_of_mem_nhds hy)
    rw [Real.coe_toNNReal _ (half_pos hε).le, map_sub] at h2
    rwa [sub_sub_sub_comm]
  exact fun x hx => (contDiffAt_one_iff.2
    ⟨_, s, hs.mem_nhds hx, hc, fun y hy => (h' y hy).hasFDerivAt⟩).contDiffWithinAt

/-- A linear map near an invertible one is invertible. -/
theorem ContinuousLinearEquiv.exists_eq_of_norm_sub_lt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    {A : E →L[ℝ] F} (h : ‖(e.symm : F →L[ℝ] E)‖ * ‖A - (e : E →L[ℝ] F)‖ < 1) :
    ∃ e' : E ≃L[ℝ] F, (e' : E →L[ℝ] F) = A := by
  set t : E →L[ℝ] E := -((e.symm : F →L[ℝ] E).comp (A - (e : E →L[ℝ] F))) with ht
  have ht1 : ‖t‖ < 1 := by
    rw [ht, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt h
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub t ht1)).trans e, ?_⟩
  ext x
  change e ((1 - t : E →L[ℝ] E) x) = A x
  simp [ht]

namespace KnotContact.Gluing

open FloerAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Type*} [NormedAddCommGroup U]
  [NormedSpace ℝ U] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A quasilinear map is strictly differentiable where the values are inside the ball. -/
theorem hasStrictFDerivAt_op (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V) {w : W} {r : ℝ}
    (hr : r < c.radius) (hw : ∀ᵐ ω ∂μ, ‖J.val w ω‖ ≤ r) (h : c.InBall J w) :
    HasStrictFDerivAt (c.op J) (c.deriv J h) w := by
  have hS := J.supConst_nonneg
  have hC := c.bound_nonneg
  set B : ℝ := c.bound * (J.supConst * ‖J.dt‖ + J.supConst * (J.supConst * ‖J.dt w‖ + ‖J.val‖) +
    J.supConst * ‖J.dt‖) with hB
  have hB0 : 0 ≤ B := by positivity
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  set δ : ℝ := min (ε / (B + 1)) ((c.radius - r) / (J.supConst + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.2 hr) (by positivity))
  have hδ1 : B * δ ≤ ε := by
    have h1 : δ ≤ ε / (B + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδ2 : J.supConst * δ + r ≤ c.radius := by
    have h1 : δ ≤ (c.radius - r) / (J.supConst + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hval : ∀ e : W, ‖e‖ < δ → (∀ᵐ ω ∂μ, ‖J.val e ω‖ ≤ J.supConst * δ) ∧ c.InBall J (w + e) :=
    fun e he => by
      have h1 : ∀ᵐ ω ∂μ, ‖J.val e ω‖ ≤ J.supConst * δ := (J.ae_norm_val_le e).mono fun ω h =>
        h.trans (mul_le_mul_of_nonneg_left he.le hS)
      refine ⟨h1, ?_⟩
      filter_upwards [h1, hw, (J.val.map_add w e) ▸ Lp.coeFn_add (J.val w) (J.val e)]
        with ω h2 h3 h4
      rw [mem_closedBall_zero_iff, h4, Pi.add_apply]
      exact (norm_add_le _ _).trans (by linarith)
  filter_upwards [prod_mem_nhds (ball_mem_nhds w hδ0) (ball_mem_nhds w hδ0)] with x hx
  have h1 : ‖x.1 - w‖ < δ := mem_ball_iff_norm.1 hx.1
  have h2 : ‖x.2 - w‖ < δ := mem_ball_iff_norm.1 hx.2
  have h3 := c.norm_op_sub_sub_deriv_le J (by positivity : 0 ≤ J.supConst * δ) h (hval _ h1).2
    (hval _ h2).2 (hval _ h1).1 (hval _ h2).1
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hδ1) (norm_nonneg _))
  have h4 : ‖J.dt (x.2 - w)‖ ≤ ‖J.dt‖ * δ :=
    (J.dt.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _))
  calc _ ≤ c.bound * (J.supConst * δ * ‖J.dt‖ + J.supConst * δ * (J.supConst * ‖J.dt w‖ + ‖J.val‖) +
        J.supConst * (‖J.dt‖ * δ)) := by gcongr
    _ = B * δ := by rw [hB]; ring

variable [CompleteSpace W] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Q : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] {K : Type*} [NormedAddCommGroup K]
  [NormedSpace ℝ K]

/-- **The small solution depends differentiably on the data.** -/
theorem exists_smooth_small_solution (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V)
    (π : Lp V p μ →L[ℝ] Y) (hπ : ‖π‖ ≤ 1)
    (hker : ∀ w, c.InBall J w → π (c.op J w) = 0 → c.op J w = 0)
    (ℓ : W →L[ℝ] K) {C M L m : ℝ} (hm : 0 < m) (hmr : m < c.radius) (hC : c.bound ≤ C)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (h0 : c.InBall J 0)
    (e : W ≃L[ℝ] Y × K) (he : ∀ w, e w = (π (c.deriv J h0 w), ℓ w))
    (hM : ‖(e.symm : Y × K →L[ℝ] W)‖ ≤ M) (hsmall : 8 * M * C * (1 + L) * m ≤ 1) {s : ℝ}
    (hop : ‖c.op J 0‖ ≤ s) (hs : 2 * M * s * (1 + L) < m) :
    ∃ η : K → W, ContDiffOn ℝ 1 η (ball 0 s) ∧ ∀ y, ‖y‖ ≤ s →
      (‖η y‖ ≤ 2 * M * s ∧ c.op J (η y) = 0 ∧ ℓ (η y) = y ∧ ∀ᵐ ω ∂μ, ‖J.val (η y) ω‖ ≤ m) ∧
      ∀ ζ, c.op J ζ = 0 → ℓ ζ = y → (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = η y := by
  have hS₀ := J.supConst_nonneg
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hL₀ : 0 ≤ L := hS₀.trans hL.2.2
  set ρ : ℝ := m / (1 + L) with hρ
  have hρm : ρ * (1 + L) = m := div_mul_cancel₀ m (by positivity)
  set k : ℝ := 4 * C * (1 + L) * m with hk
  have hk0 : 0 ≤ k := by positivity
  have hMk : M * k ≤ 1 / 2 := by rw [hk]; linarith
  have hapx := (approximatesLinearOn_op J c π hπ ℓ hm hmr.le hC hL h0 e he).mono_set
    ball_subset_closedBall
  set G : W → Y × K := fun w => (π (c.op J w), ℓ w) with hG
  have hk1 : Subsingleton W ∨ k.toNNReal < ‖(e.symm : Y × K →L[ℝ] W)‖₊⁻¹ := by
    refine e.subsingleton_or_nnnorm_symm_pos.imp_right fun h => ?_
    rw [NNReal.lt_inv_iff_mul_lt h.ne', ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm,
      Real.coe_toNNReal _ hk0, NNReal.coe_one, mul_comm]
    exact (mul_le_mul_of_nonneg_right hM hk0).trans_lt (by linarith)
  let Φ := hapx.toOpenPartialHomeomorph G (ball 0 ρ) hk1 isOpen_ball
  have hstrict : ∀ w ∈ ball (0 : W) ρ, ∃ G' : W →L[ℝ] Y × K,
      HasStrictFDerivAt G G' w := fun w hw => by
    have h1 : ∀ᵐ ω ∂μ, ‖J.val w ω‖ ≤ m := by
      filter_upwards [J.ae_norm_val_le w] with ω hω
      refine hω.trans ((mul_le_mul (by linarith [hL.2.2] : J.supConst ≤ 1 + L)
        (mem_ball_zero_iff.1 hw).le (norm_nonneg w) (by positivity)).trans ?_)
      rw [mul_comm, hρm]
    have h2 : c.InBall J w := h1.mono fun ω h => mem_closedBall_zero_iff.2 (h.trans hmr.le)
    exact ⟨_, (π.hasStrictFDerivAt.comp w (hasStrictFDerivAt_op J c hmr h1 h2)).prodMk
      ℓ.hasStrictFDerivAt⟩
  have hsmooth : ContDiffOn ℝ 1 G (ball 0 ρ) :=
    contDiffOn_one_of_hasStrictFDerivAt isOpen_ball hstrict
  have hsol : ∀ y : K, ‖y‖ ≤ s → Φ.symm (0, y) ∈ ball (0 : W) ρ ∧ (0, y) ∈ Φ.target ∧
      (‖Φ.symm (0, y)‖ ≤ 2 * M * s ∧ c.op J (Φ.symm (0, y)) = 0 ∧ ℓ (Φ.symm (0, y)) = y ∧
        ∀ᵐ ω ∂μ, ‖J.val (Φ.symm (0, y)) ω‖ ≤ m) ∧
      ∀ ζ, c.op J ζ = 0 → ℓ ζ = y → (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = Φ.symm (0, y) := fun y hy => by
    obtain ⟨η, h1, ⟨h2, h3, h4⟩, h5⟩ := exists_small_solution J c π hπ hker ℓ hm hmr.le hC hL h0 e
      he hM hsmall hop hy hs.le
    have h6 : η ∈ ball (0 : W) ρ :=
      mem_ball_zero_iff.2 (h1.trans_lt ((lt_div_iff₀ (by positivity)).2 hs))
    have h7 : Φ η = (0, y) := by
      change (π (c.op J η), ℓ η) = _
      rw [h2, h3, map_zero]
    have h8 : Φ.symm (0, y) = η := by rw [← h7]; exact Φ.left_inv h6
    rw [h8]
    exact ⟨h6, h7 ▸ Φ.map_source h6, ⟨h1, h2, h3, h4⟩, h5⟩
  refine ⟨fun y => Φ.symm (0, y), fun y hy => ?_, fun y hy => (hsol y hy).2.2⟩
  obtain ⟨h1, h2, -⟩ := hsol y (mem_ball_zero_iff.1 hy).le
  obtain ⟨G', hG'⟩ := hstrict _ h1
  have h3 : ‖G' - (e : W →L[ℝ] Y × K)‖ ≤ k := by
    have h4 : HasFDerivAt (fun w => G w - e w) (G' - (e : W →L[ℝ] Y × K)) (Φ.symm (0, y)) :=
      hG'.hasFDerivAt.sub e.hasFDerivAt
    refine h4.le_of_lip' hk0 ?_
    filter_upwards [isOpen_ball.mem_nhds h1] with w hw
    have h5 := hapx w hw _ h1
    rw [Real.coe_toNNReal _ hk0, ContinuousLinearEquiv.coe_coe, map_sub] at h5
    rwa [sub_sub_sub_comm]
  obtain ⟨e', he'⟩ := e.exists_eq_of_norm_sub_lt (A := G')
    (((mul_le_mul hM h3 (norm_nonneg _) hM₀).trans hMk).trans_lt (by norm_num))
  exact ((Φ.contDiffAt_symm h2 (he'.symm ▸ hG'.hasFDerivAt)
    (hsmooth.contDiffAt (isOpen_ball.mem_nhds h1))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- **The small solution with unknowns depends differentiably on the data.** -/
theorem IsTriangular.exists_smooth_small_solution {J : GLUB.Jets μ p V W} {T : Q →L[ℝ] Lp U p μ}
    {S : ℝ} {hS : 0 ≤ S} {hT : ∀ q, ∀ᵐ ω ∂μ, ‖T q ω‖ ≤ S * ‖q‖} {c : GLUB.Coefficients μ p (V × U)}
    (hc : IsTriangular c) (ℓ : W × Q →L[ℝ] K) {C M L m : ℝ} (hm : 0 < m) (hmr : m < c.radius)
    (hC : c.bound ≤ C) (hL : ‖(addUnknowns J T S hS hT).dt‖ ≤ L ∧
      ‖(addUnknowns J T S hS hT).val‖ ≤ L ∧ max J.supConst S ≤ L)
    (h0 : c.InBall (addUnknowns J T S hS hT) 0) (e : (W × Q) ≃L[ℝ] Lp V p μ × K)
    (he : ∀ x, e x = (firstComponent μ p V U (c.deriv (addUnknowns J T S hS hT) h0 x), ℓ x))
    (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W × Q)‖ ≤ M) (hsmall : 8 * M * C * (1 + L) * m ≤ 1)
    {s : ℝ} (hop : ‖c.op (addUnknowns J T S hS hT) 0‖ ≤ s) (hs : 2 * M * s * (1 + L) < m) :
    ∃ η : K → W × Q, ContDiffOn ℝ 1 η (ball 0 s) ∧ ∀ y, ‖y‖ ≤ s →
      (‖η y‖ ≤ 2 * M * s ∧ c.op (addUnknowns J T S hS hT) (η y) = 0 ∧ ℓ (η y) = y ∧
        ∀ᵐ ω ∂μ, ‖J.val (η y).1 ω‖ ≤ m ∧ ‖T (η y).2 ω‖ ≤ m) ∧
      ∀ ζ : W × Q, c.op (addUnknowns J T S hS hT) ζ = 0 → ℓ ζ = y →
        (∀ᵐ ω ∂μ, ‖J.val ζ.1 ω‖ ≤ m ∧ ‖T ζ.2 ω‖ ≤ m) → ζ = η y := by
  obtain ⟨η, h1, h2⟩ := Gluing.exists_smooth_small_solution (addUnknowns J T S hS hT) c
    (firstComponent μ p V U) norm_firstComponent_le (fun x hx => hc.op_eq_zero x hx) ℓ hm hmr hC hL
    h0 e he hM hsmall hop hs
  refine ⟨η, h1, fun y hy => ⟨?_, fun ζ g1 g2 g3 =>
    (h2 y hy).2 ζ g1 g2 ((ae_norm_addUnknowns_val_le_iff ζ).2 g3)⟩⟩
  obtain ⟨h3, h4, h5, h6⟩ := (h2 y hy).1
  exact ⟨h3, h4, h5, (ae_norm_addUnknowns_val_le_iff (η y)).1 h6⟩

end KnotContact.Gluing

end
