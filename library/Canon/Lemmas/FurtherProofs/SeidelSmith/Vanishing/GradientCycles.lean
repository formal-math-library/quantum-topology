/-
The vanishing cycles of the critical points of a fold near one critical point, for a Kähler metric.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.GradientLines
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.GradientOrbits
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.GradientPrimitive
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Radius

/-!
# The vanishing cycles of a fold near one critical point for a Kähler metric

The lines in the fibres of a fold that follow the gradient field for a Kähler metric and end in a
critical point are, up to the clock, the orbits of the field that converge to it.  For each critical
point their starting points in one fibre form a sphere, which depends smoothly on the critical
point.

## Main definitions

* `FurtherProofs.SeidelSmith.IsGradientCyclePoint`

## Main results

* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_localCycles`
-/

open Filter Function MeasureTheory Metric Set SeidelSmith SeidelSmith.Transport
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- The Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Orbits of a smooth field are determined by their starting points. -/
theorem eq_of_orbits {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU : IsOpen U) {X : V → V} (hX : ContDiffOn ℝ ∞ X U) {x y : ℝ → V}
    (hx : ContinuousOn x (Ici 0)) (hx' : ∀ t, 0 < t → HasDerivAt x (X (x t)) t)
    (hxU : ∀ t, 0 ≤ t → x t ∈ U) (hy : ContinuousOn y (Ici 0))
    (hy' : ∀ t, 0 < t → HasDerivAt y (X (y t)) t) (hyU : ∀ t, 0 ≤ t → y t ∈ U) (h0 : x 0 = y 0)
    {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  have key : ∀ x : ℝ → V, ContinuousOn x (Ici 0) → (∀ t, 0 < t → HasDerivAt x (X (x t)) t) →
      (∀ t, 0 ≤ t → x t ∈ U) → ∀ s ∈ Icc (0 : ℝ) 1, x (s * t) ∈ U ∧
        HasDerivWithinAt (fun s => x (s * t)) (t • X (x (s * t))) (Icc 0 1) s := by
    intro x hx hx' hxU
    have h1 : ∀ r, 0 ≤ r → HasDerivWithinAt x (X (x r)) (Ici 0) r := fun r hr => by
      rcases hr.eq_or_lt with rfl | hr
      · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
          (fun r hr => (hx' r hr).differentiableAt.differentiableWithinAt)
          ((hx 0 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
        have h2 : ContinuousWithinAt (fun r => X (x r)) (Ici 0) 0 :=
          (hX.continuousOn.continuousAt (hU.mem_nhds (hxU 0 le_rfl))).comp_continuousWithinAt
            (hx 0 self_mem_Ici)
        exact (h2.mono Ioi_subset_Ici_self).tendsto.congr' (by
          filter_upwards [self_mem_nhdsWithin] with r hr using (hx' r hr).deriv.symm)
      · exact (hx' r hr).hasDerivWithinAt
    intro s hs
    have h2 := mul_nonneg hs.1 ht
    refine ⟨hxU _ h2, ?_⟩
    have h3 := (h1 _ h2).scomp s ((hasDerivWithinAt_id s (Icc 0 1)).mul_const t)
      fun r hr => mul_nonneg hr.1 ht
    simpa [Function.comp_def] using h3
  have h1 := eqOn_of_isSolution hU (X := fun p => t • X p.2)
    ((hX.comp contDiff_snd.contDiffOn fun p hp => hp.2).const_smul t) (key x hx hx' hxU)
    (key y hy hy' hyU) (by simpa using h0) (right_mem_Icc.2 zero_le_one)
  simpa using h1

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {η : P × E → E →L[ℝ] ℝ} {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ}
  {κ : P × E → E} {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E}

/-- Minus the real part of a complex bilinear form. -/
def negRealForm : (E →L[ℂ] E →L[ℂ] ℂ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℂ] ℂ) (E →L[ℝ] ℝ)
    ((ContinuousLinearMap.compL ℝ E ℂ ℝ (-Complex.reCLM)).comp
      (ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ))).comp
    (ContinuousLinearMap.restrictScalarsL ℂ E (E →L[ℂ] ℂ) ℝ ℝ)

/-- The value of minus the real part. -/
theorem negRealForm_apply (b : E →L[ℂ] E →L[ℂ] ℂ) (v w : E) :
    negRealForm b v w = -(b v w).re := rfl

/-- Minus the real part depends smoothly on the form. -/
theorem contDiff_negRealForm : ContDiff ℝ ∞ (negRealForm (E := E)) :=
  ContinuousLinearMap.contDiff _

/-- The quadratic function at a point near the critical set. -/
theorem IsFold.form_add_sub (h : IsFold g B o ρ κ N K) (z : P × E) (v : E) :
    B z.1 (κ z + v - o z.1) (κ z + v - o z.1) = B z.1 v v := by
  have h0 := h.form_retract z
  rw [add_sub_right_comm, (B z.1).map_add, h0, zero_add, (B z.1 v).map_add,
    h.symm z.1 v (κ z - o z.1), h0, zero_apply, zero_add]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℂ E]

/-- The point `q.1` of the fibre at the time `1 - τ` lies on the vanishing cycle of the critical
point `a.1.2` in the direction `a.2`, and `q.2` is the value of the primitive of the one-form there.
The constants `M` and `c` bound the orbit from `q.1` to the critical point. -/
def IsGradientCyclePoint (g : P × E → W) (B : P → E →L[ℂ] E →L[ℂ] ℂ) (o : P → E) (ρ : P → ℝ)
    (N : P × E → E →L[ℂ] Fin 3 → ℂ) (η : P × E → E →L[ℝ] ℝ) (Y : P × E → E) (U : Set (P × E))
    (M c τ : ℝ) (a : (P × E) × E3) (q : E × ℝ) : Prop :=
  (∃ u : ℝ → E, u (1 - τ) = q.1 ∧ IsGradientLine g B o ρ Y a.1.1 (1 - τ) u ∧
    (∀ s ∈ Ico (1 - τ) 1, (a.1.1, u s) ∈ U) ∧ Tendsto u (𝓝[<] 1) (𝓝 a.1.2)) ∧
  (∃ t : ℝ, 0 < t ∧ realPart (N a.1 (q.1 - a.1.2)) = t • a.2) ∧
  ∃ x : ℝ → E, x 0 = q.1 ∧ ContinuousOn x (Ici 0) ∧
    (∀ t, 0 < t → HasDerivAt x (Y (a.1.1, x t)) t) ∧
    (∀ t, 0 ≤ t → ‖x t - a.1.2‖ ≤ M * τ * Real.exp (-c * t)) ∧
    q.2 = -∫ t in Ioi (0 : ℝ), η (a.1.1, x t) (Y (a.1.1, x t))

namespace IsFoldGradient

variable (hY : IsFoldGradient g B o η Y U) (h : IsFold g B o ρ κ N K) (hKU : K ⊆ U)
include hY h hKU

/-- Near a critical point the points of the vanishing cycles are the starting points of the stable
orbits on a level of the quadratic function. -/
theorem isGradientCyclePoint_iff {M c : ℝ} {z₀ : P × E} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (h1 : ∀ z ∈ K, ∀ τ ∈ Ioo 0 r₁, ∀ u, IsGradientLine g B o ρ Y z.1 (1 - τ) u →
      (∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U) → Tendsto u (𝓝[<] 1) (𝓝 z.2) →
        ∃ x : ℝ → E, x 0 = u (1 - τ) ∧ ContinuousOn x (Ici 0) ∧
          (∀ t, 0 < t → HasDerivAt x (Y (z.1, x t)) t) ∧
          ∀ t, 0 ≤ t → ‖x t - z.2‖ ≤ M * τ * Real.exp (-c * t))
    {a : ℝ} (ha : 0 < a) (hac : a ≤ c) {w : (P × E) × E3 → ℝ →ᵇ E} (hw₀ : w (z₀, 0) = 0)
    {x : (P × E) × E3 → ℝ → E} (hx : ∀ q t, x q t = κ q.1 + Real.exp (-a * t) • w q t)
    (hw : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q ∧ realPart (N q.1 (w q 0)) = q.2 ∧ ∀ t, 0 < t →
        HasDerivAt (x q) (Y (q.1.1, x q t)) t)
    {δ : ℝ} (hδ : 0 < δ) (huniq : ∀ z ∈ ball z₀ δ, ∀ y : ℝ → E,
      (∀ t, 0 < t → HasDerivAt y (Y (z.1, y t)) t) → ContinuousOn y (Ici 0) →
        (∀ t, 0 ≤ t → ‖y t - κ z‖ ≤ δ * Real.exp (-a * t)) →
          ∀ t, 0 ≤ t → y t = x (z, realPart (N z (y 0 - κ z))) t)
    {S : (P × E) × E3 → ℝ}
    (hS : ∀ q, S q = -∫ t in Ioi (0 : ℝ), η (q.1.1, x q t) (Y (q.1.1, x q t))) :
    ∃ r₀ > 0, ∀ r' ∈ Ioc 0 r₀, ∀ᶠ e : (P × E) × ℝ in 𝓝 (z₀, 0), e.1 ∈ K → 0 < e.2 →
      (∀ u, IsGradientLine g B o ρ Y e.1.1 (1 - e.2) u →
        (∀ s ∈ Ico (1 - e.2) 1, (e.1.1, u s) ∈ U) → Tendsto u (𝓝[<] 1) (𝓝 e.1.2) →
        ∃ v ∈ sphere (0 : E3) 1, ∃ σ,
          IsGradientCyclePoint g B o ρ N η Y U M c e.2 (e.1, v) (u (1 - e.2), σ)) ∧
      ∀ v q, IsGradientCyclePoint g B o ρ N η Y U M c e.2 (e.1, v) q ↔
        ∃ t : ℝ, 0 < t ∧ ‖t • v‖ < r' ∧
          negRealForm (B e.1.1) (w (e.1, t • v) 0) (w (e.1, t • v) 0) = (ρ e.1.1 * e.2) ^ 2 ∧
            q = (x (e.1, t • v) 0, S (e.1, t • v)) := by
  obtain ⟨r₂, hr₂, h2⟩ := hY.exists_gradientLine_of_orbit h hKU
  have hsmall : ∀ᶠ q : (P × E) × E3 in 𝓝 (z₀, 0), ‖w q‖ < r₂ :=
    hw.self_of_nhds.1.continuousAt.norm.eventually (gt_mem_nhds (by simpa [hw₀] using hr₂))
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.mem_nhds_iff.1 (inter_mem hw hsmall)
  refine ⟨r₀, hr₀, fun r' hr' => ?_⟩
  -- the conditions on the critical point and on the time
  have hN : Continuous fun e : (P × E) × ℝ =>
      ‖realPart.comp ((N e.1).restrictScalars ℝ)‖ * (M * e.2) :=
    (continuous_const.clm_comp ((ContinuousLinearMap.restrictScalarsL ℂ E (Fin 3 → ℂ) ℝ
      ℝ).continuous.comp (h.contDiff_coord.continuous.comp continuous_fst))).norm.mul (by fun_prop)
  have hc1 : ∀ᶠ e : (P × E) × ℝ in 𝓝 (z₀, 0),
      ‖realPart.comp ((N e.1).restrictScalars ℝ)‖ * (M * e.2) < r' :=
    hN.continuousAt.eventually (gt_mem_nhds (by simpa using hr'.1))
  have hc2 : ∀ᶠ e : (P × E) × ℝ in 𝓝 (z₀, 0), M * e.2 < δ := by
    have h3 : Continuous fun e : (P × E) × ℝ => M * e.2 := by fun_prop
    exact h3.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  have hc3 : ball (z₀, (0 : ℝ)) (min r₁ (min (min δ r₀) 1)) ∈ 𝓝 (z₀, (0 : ℝ)) :=
    ball_mem_nhds _ (by positivity)
  filter_upwards [hc1, hc2, hc3] with ⟨z, τ⟩ hzτ hMτ hball hzK hτ
  rw [← ball_prod_same, mem_prod, mem_ball_zero_iff] at hball
  simp only at hzτ hMτ hball hzK hτ
  rw [Real.norm_of_nonneg hτ.le] at hball
  have hκ := h.retract_eq z hzK
  have hzδ : z ∈ ball z₀ δ := ball_subset_ball ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))) hball.1
  have hzr₀ : z ∈ ball z₀ r₀ := ball_subset_ball ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))) hball.1
  have hτ₁ : τ ∈ Ioo 0 r₁ := ⟨hτ, hball.2.trans_le (min_le_left _ _)⟩
  have hτ₂ : τ ∈ Ioc (0 : ℝ) 1 :=
    ⟨hτ, hball.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hgood : ∀ n : E3, ‖n‖ < r' → (ContDiffAt ℝ ∞ w (z, n) ∧ realPart (N z (w (z, n) 0)) = n ∧
      ∀ t, 0 < t → HasDerivAt (x (z, n)) (Y (z.1, x (z, n) t)) t) ∧
        ‖w (z, n)‖ < r₂ := fun n hn => hr₀' (by
    rw [← ball_prod_same]
    exact ⟨hzr₀, mem_ball_zero_iff.2 (hn.trans_le hr'.2)⟩)
  -- orbits into the critical point are those of the family
  have horb : ∀ y : ℝ → E, ContinuousOn y (Ici 0) →
      (∀ t, 0 < t → HasDerivAt y (Y (z.1, y t)) t) →
      (∀ t, 0 ≤ t → ‖y t - z.2‖ ≤ M * τ * Real.exp (-c * t)) →
        ‖realPart (N z (y 0 - z.2))‖ < r' ∧
          ∀ t, 0 ≤ t → y t = x (z, realPart (N z (y 0 - z.2))) t := fun y hyc hy hyb => by
    constructor
    · have h3 := hyb 0 le_rfl
      rw [mul_zero, Real.exp_zero, mul_one] at h3
      refine lt_of_le_of_lt ?_ hzτ
      exact ((realPart.comp ((N z).restrictScalars ℝ)).le_opNorm (y 0 - z.2)).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    · rw [← hκ]
      refine huniq z hzδ y hy hyc fun t ht => ?_
      rw [hκ]
      refine (hyb t ht).trans (mul_le_mul hMτ.le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hδ.le)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hac) ht
  have hS' : ∀ y : ℝ → E, ∀ n, (∀ t, 0 ≤ t → y t = x (z, n) t) →
      -∫ t in Ioi (0 : ℝ), η (z.1, y t) (Y (z.1, y t)) = S (z, n) := by
    intro y n hy
    rw [hS]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    rw [hy t (le_of_lt ht)]
  -- the level
  have hx0 : ∀ n, x (z, n) 0 = κ z + w (z, n) 0 := fun n => by
    rw [hx, mul_zero, Real.exp_zero, one_smul]
  have hlev : ∀ n, x (z, n) 0 ∈ foldFibre g B o ρ z.1 (1 - τ) →
      negRealForm (B z.1) (w (z, n) 0) (w (z, n) 0) = (ρ z.1 * τ) ^ 2 := fun n hn => by
    have h3 := hn.2
    rw [hx0, h.form_add_sub z, sub_sub_cancel, ← Complex.ofReal_pow, ← Complex.ofReal_neg] at h3
    rw [negRealForm_apply, h3, Complex.ofReal_re, neg_neg]
  have hstart : (1 - τ) ∈ Ico (1 - τ) 1 := ⟨le_rfl, sub_lt_self 1 hτ⟩
  -- the point of a line
  have hline : ∀ u, IsGradientLine g B o ρ Y z.1 (1 - τ) u →
      (∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U) → Tendsto u (𝓝[<] 1) (𝓝 z.2) →
      ∃ y : ℝ → E, y 0 = u (1 - τ) ∧ ContinuousOn y (Ici 0) ∧
        (∀ t, 0 < t → HasDerivAt y (Y (z.1, y t)) t) ∧
        (∀ t, 0 ≤ t → ‖y t - z.2‖ ≤ M * τ * Real.exp (-c * t)) ∧
        ‖realPart (N z (u (1 - τ) - z.2))‖ < r' ∧
        (∀ t, 0 ≤ t → y t = x (z, realPart (N z (u (1 - τ) - z.2))) t) ∧
        negRealForm (B z.1) (w (z, realPart (N z (u (1 - τ) - z.2))) 0)
          (w (z, realPart (N z (u (1 - τ) - z.2))) 0) = (ρ z.1 * τ) ^ 2 := by
    intro u hu huU hlim
    obtain ⟨y, hy0, hyc, hy, hyb⟩ := h1 z hzK τ hτ₁ u hu huU hlim
    have h3 := horb y hyc hy hyb
    rw [hy0] at h3
    refine ⟨y, hy0, hyc, hy, hyb, h3.1, h3.2, hlev _ ?_⟩
    rw [← h3.2 0 le_rfl, hy0]
    exact (hu _ hstart).1
  have hw0 : w (z, 0) 0 = 0 := by
    have h3 := huniq z hzδ (fun _ => κ z) (fun t _ => by
      have h4 := hY.eq_zero (hKU hzK) (by
        have h5 := h.form_retract z
        rwa [hκ] at h5)
      rw [hκ, h4]
      exact hasDerivAt_const t _) continuousOn_const (fun t _ => by
        rw [sub_self, norm_zero]
        positivity) 0 le_rfl
    rwa [sub_self, map_zero, map_zero, hx0, left_eq_add] at h3
  refine ⟨fun u hu huU hlim => ?_, fun v q => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy0, hyc, hy, hyb, -, -, h5⟩ := hline u hu huU hlim
    set n := realPart (N z (u (1 - τ) - z.2)) with hn
    have hn0 : n ≠ 0 := fun h0 => by
      rw [h0, hw0, map_zero, eq_comm, pow_eq_zero_iff two_ne_zero, mul_eq_zero] at h5
      exact h5.elim (h.radius_ne_zero z hzK) hτ.ne'
    have h6 : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn0
    refine ⟨‖n‖⁻¹ • n, ?_, _, ⟨u, rfl, hu, huU, hlim⟩, ⟨‖n‖, norm_pos_iff.2 hn0, ?_⟩, y, hy0, hyc,
      hy, hyb, rfl⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6]
    · rw [smul_inv_smul₀ h6]
  · rintro ⟨⟨u, hu0, hu, -, -⟩, ⟨t, ht, hv⟩, y, hy0, hyc, hy, hyb, hσ⟩
    have h3 := horb y hyc hy hyb
    rw [hy0, hv] at h3
    have h4 := h3.2 0 le_rfl
    rw [hy0] at h4
    refine ⟨t, ht, h3.1, hlev _ ?_, Prod.ext h4 ?_⟩
    · rw [← h4, ← hu0]
      exact (hu _ hstart).1
    · rw [hσ]
      exact hS' y _ h3.2
  · rintro ⟨t, ht, htr, hl, rfl⟩
    obtain ⟨⟨-, hn, hxd⟩, hwr⟩ := hgood (t • v) htr
    have h3 : ∀ s, x (z, t • v) s - z.2 = Real.exp (-a * s) • w (z, t • v) s := fun s => by
      rw [hx, hκ, add_sub_cancel_left]
    have h4 : ∀ s, ‖x (z, t • v) s - z.2‖ ≤ Real.exp (-a * s) * ‖w (z, t • v)‖ := fun s => by
      rw [h3, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((w (z, t • v)).norm_coe_le_norm s) (Real.exp_pos _).le
    have h5 : Continuous (x (z, t • v)) := by
      rw [funext (hx (z, t • v))]
      exact continuous_const.add ((by fun_prop : Continuous fun s => Real.exp (-a * s)).smul
        (w (z, t • v)).continuous)
    have h6 : ∀ s, 0 ≤ s → ‖x (z, t • v) s - z.2‖ < r₂ := fun s hs => by
      refine (h4 s).trans_lt (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) hwr)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha.le) hs)
    obtain ⟨u, hu0, hu, huU, hlim⟩ := h2 z hzK τ hτ₂ _ h5.continuousOn hxd h6
      (hκ ▸ tendsto_orbit hx ha (z, t • v)) (by
        rw [hx0, h.form_add_sub z, ← hl, negRealForm_apply, neg_neg])
    have h7 : realPart (N z (u (1 - τ) - z.2)) = t • v := by
      rw [hu0, hx0, hκ, add_sub_cancel_left, hn]
    obtain ⟨y, hy0, hyc, hy, hyb, -, h8, -⟩ := hline u hu huU hlim
    rw [h7] at h8
    exact ⟨⟨u, hu0, hu, huU, hlim⟩, ⟨t, ht, hu0 ▸ h7⟩, y, hy0.trans hu0, hyc, hy, hyb,
      (hS' y _ h8).symm⟩

/-- **The vanishing cycles of a fold, locally.**  There is a relation `R τ (z, v) (y, σ)` that says
that `y` is the point at the time `1 - τ` of the vanishing cycle of the critical point `z.2` in the
direction `v`, and that `σ` is the value of the primitive there.  Near each critical point and for
small `τ` these points depend smoothly on the critical point and on the direction. -/
theorem exists_localCycles [FiniteDimensional ℂ W] {M r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀)
    (hline : ∀ z ∈ K, ∀ τ ∈ Ioo 0 r₀, ∀ u, IsGradientLine g B o ρ Y z.1 (1 - τ) u →
      (∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U) → Tendsto u (𝓝[<] 1) (𝓝 z.2) →
        ∀ s ∈ Ico (1 - τ) 1, ‖u s - z.2‖ ≤ M * (1 - s)) :
    ∃ R : ℝ → (P × E) × E3 → E × ℝ → Prop,
    (∀ τ a q, R τ a q → ∃ u : ℝ → E, u (1 - τ) = q.1 ∧ IsGradientLine g B o ρ Y a.1.1 (1 - τ) u ∧
      (∀ s ∈ Ico (1 - τ) 1, (a.1.1, u s) ∈ U) ∧ Tendsto u (𝓝[<] 1) (𝓝 a.1.2)) ∧
    ∀ z₀ ∈ K, ∃ r > 0, ∀ τ ∈ Ioo 0 r, ∀ z ∈ K ∩ ball z₀ r,
      (∀ u, IsGradientLine g B o ρ Y z.1 (1 - τ) u → (∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U) →
        Tendsto u (𝓝[<] 1) (𝓝 z.2) → ∃ v ∈ sphere (0 : E3) 1, ∃ σ, R τ (z, v) (u (1 - τ), σ)) ∧
      (∀ v ∈ sphere (0 : E3) 1, ∀ z' ∈ K, z'.1 = z.1 → ∀ v' ∈ sphere (0 : E3) 1, ∀ q q',
        R τ (z, v) q → R τ (z', v') q' → q.1 = q'.1 → z' = z ∧ v' = v) ∧
      ∀ v ∈ sphere (0 : E3) 1, ∃ Φ : (P × E) × E3 → E × ℝ,
        (∀ᶠ a in 𝓝 (z, v), ContDiffAt ℝ ∞ Φ a) ∧
          (∀ᶠ a in 𝓝 (z, v), a.1 ∈ K → ∀ q, R τ a q ↔ q = Φ a) ∧
          ∀ k' v', fderiv ℝ κ z (0, k') = k' → slope g z k' = 0 →
            (⟪v, v'⟫_ℝ = 0 → (fderiv ℝ Φ (z, v) ((0, k'), v')).1 = 0 → k' = 0 ∧ v' = 0) ∧
            η (z.1, (Φ (z, v)).1) (fderiv ℝ Φ (z, v) ((0, k'), v')).1 =
              η z k' + (fderiv ℝ Φ (z, v) ((0, k'), v')).2 := by
  obtain ⟨c, hc, r₁, hr₁, h1⟩ := hY.exists_orbit_of_gradientLine h hKU hM
  refine ⟨fun τ a q => IsGradientCyclePoint g B o ρ N η Y U M c τ a q, fun τ a q hq => hq.1,
    fun z₀ hz₀ => ?_⟩
  obtain ⟨a, ha, hac, I, w, hI, hw₀, hwI, hw, δ, hδ, huniq⟩ :=
    hY.exists_stableOrbits h hz₀ (hKU hz₀) hc
  obtain ⟨L, hL, r₂, hr₂, h2⟩ := hY.exists_fieldBounds h hKU
  let x : (P × E) × E3 → ℝ → E := fun q t => κ q.1 + Real.exp (-a * t) • w q t
  let S : (P × E) × E3 → ℝ := fun q =>
    -∫ t in Ioi (0 : ℝ), η (q.1.1, x q t) (Y (q.1.1, x q t))
  have hprim := hY.exists_orbitPrimitive h hz₀ (hKU hz₀) ha hw₀ (x := x) (fun _ _ => rfl)
    (hw.mono fun q hq => ⟨hq.1, hq.2.2⟩) (S := S) fun _ => rfl
  obtain ⟨r₃, hr₃, h3⟩ := hY.isGradientCyclePoint_iff h hKU (lt_min hr₀ hr₁)
    (fun z hz τ hτ u hu huU hlim => h1 z hz τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩ u hu
      (hline z hz τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ u hu huU hlim))
    ha hac hw₀ (x := x) (fun _ _ => rfl) hw hδ huniq (S := S) fun _ => rfl
  -- the starting points
  let ev : (ℝ →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)
  let V : (P × E) × E3 → E := fun q => ev (w q)
  have hV : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ V q := hw.mono fun q hq =>
    ev.contDiff.contDiffAt.comp q hq.1
  have hV0 : ∀ᶠ z in 𝓝 z₀, V (z, 0) = 0 := by
    filter_upwards [ball_mem_nhds z₀ hδ, hY.eventually_retract_eq_zero h hz₀ (hKU hz₀)]
      with z hz hz0
    have h4 := huniq z hz (fun _ => κ z) (fun t _ => by
      rw [hz0]
      exact hasDerivAt_const t _) continuousOn_const (fun t _ => by
        rw [sub_self, norm_zero]
        positivity) 0 le_rfl
    have h5 : w (z, 0) 0 = 0 := by simpa using h4
    exact h5
  have hVI : ∀ n, fderiv ℝ V (z₀, 0) (0, n) = I n := fun n => by
    have h4 : fderiv ℝ V (z₀, 0) = ev.comp (fderiv ℝ w (z₀, 0)) := (ev.hasFDerivAt.comp
      (z₀, 0) (hw.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h4]
    exact hwI (0, n)
  obtain ⟨r₄, hr₄, hr₄'⟩ := Metric.mem_nhds_iff.1 (inter_mem hw hprim)
  have hβ : ContDiff ℝ ∞ fun z : P × E => negRealForm (B z.1) :=
    contDiff_negRealForm.comp (h.contDiff_form.comp contDiff_fst)
  obtain ⟨r₅, hr₅, r', hr', m, hm, hrad⟩ := exists_radius hV hV0 hVI hβ
    (fun z v v' => by rw [negRealForm_apply, negRealForm_apply, h.symm])
    (fun n hn => neg_pos.2 (hI n hn)) (r₀ := min r₃ r₄) (by positivity)
  have h3' := h3 r' ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩
  have hc1 : ∀ᶠ e : (P × E) × ℝ in 𝓝 (z₀, 0), (ρ e.1.1 * e.2) ^ 2 < m ∧ M * e.2 < r₂ := by
    have h4 : Continuous fun e : (P × E) × ℝ => (ρ e.1.1 * e.2) ^ 2 := by
      have := h.contDiff_radius.continuous
      fun_prop
    have h5 : Continuous fun e : (P × E) × ℝ => M * e.2 := by fun_prop
    exact (h4.continuousAt.eventually (gt_mem_nhds (by simpa using hm))).and
      (h5.continuousAt.eventually (gt_mem_nhds (by simpa using hr₂)))
  obtain ⟨r₆, hr₆, hr₆'⟩ := Metric.mem_nhds_iff.1 (inter_mem h3' hc1)
  refine ⟨min r₄ (min r₅ r₆), by positivity, fun τ hτ z hz => ?_⟩
  have hgood : ∀ z' ∈ ball z₀ (min r₄ (min r₅ r₆)), (z', τ) ∈ ball (z₀, (0 : ℝ)) r₆ := by
    intro z' hz'
    rw [← ball_prod_same]
    refine ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz', ?_⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hτ.1.le]
    exact hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hz₅ : z ∈ ball z₀ r₅ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.2
  have hκ := h.retract_eq z hz.1
  refine ⟨((hr₆' (hgood z hz.2)).1 hz.1 hτ.1).1, ?_, fun v hv => ?_⟩
  · rintro v hv z' hz' hz1 v' hv' q q' ⟨-, ⟨t, ht, hvt⟩, y, hy0, hyc, hy, hyb, -⟩
      ⟨-, ⟨t', ht', hvt'⟩, y', hy0', hyc', hy', hyb', -⟩ hq
    have hMτ : 0 < M * τ := mul_pos hM hτ.1
    have hexp : ∀ t : ℝ, 0 ≤ t → M * τ * Real.exp (-c * t) < r₂ := fun t ht =>
      (mul_le_of_le_one_right hMτ.le (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) ht))).trans_lt
          (hr₆' (hgood z hz.2)).2.2
    have hlim : ∀ {y : ℝ → E} {k : E}, (∀ t, 0 ≤ t → ‖y t - k‖ ≤ M * τ * Real.exp (-c * t)) →
        Tendsto y atTop (𝓝 k) := fun {y k} hy => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono hy) ?_
      have h4 : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
      simpa using h4.const_mul (M * τ)
    have heq : ∀ t, 0 ≤ t → y t = y' t := fun t ht =>
      eq_of_orbits (hY.isOpen.preimage (Continuous.prodMk_right z.1)) (X := fun y => Y (z.1, y))
        (hY.contDiffOn.comp (contDiff_prodMk_right z.1).contDiffOn fun y hy => hy) hyc hy
        (fun t ht => (h2 z hz.1 (y t) ((hyb t ht).trans_lt (hexp t ht))).1) hyc'
        (fun t ht => hz1 ▸ hy' t ht)
        (fun t ht => by
          have h4 := (h2 z' hz' (y' t) ((hyb' t ht).trans_lt (hexp t ht))).1
          rwa [hz1] at h4) (hy0.trans (hq.trans hy0'.symm)) ht
    have h6 : z.2 = z'.2 := tendsto_nhds_unique (hlim hyb)
      ((hlim hyb').congr' ((eventually_ge_atTop 0).mono fun t ht => (heq t ht).symm))
    obtain rfl : z' = z := Prod.ext hz1 h6.symm
    refine ⟨rfl, ?_⟩
    have h7 : t' • v' = t • v := by
      rw [← hvt, ← hvt', hq]
    have h8 : t' = t := by
      have h9 := congrArg norm h7
      rwa [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 hv, mem_sphere_zero_iff_norm.1 hv',
        mul_one, mul_one, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ht'.le] at h9
    rw [h8] at h7
    exact smul_right_injective _ ht.ne' h7
  · have hρ := h.contDiff_radius
    obtain ⟨T, hT⟩ := hrad (fun z => (ρ z.1 * τ) ^ 2) (by fun_prop) z hz₅ ⟨by
      have h4 := mul_ne_zero (h.radius_ne_zero z hz.1) hτ.1.ne'
      positivity, (hr₆' (hgood z hz.2)).2.1⟩ v hv
    let G : (P × E) × E3 → (P × E) × E3 := fun a => (a.1, T a • a.2)
    let X : (P × E) × E3 → E := fun q => x q 0
    have hG : ∀ᶠ a in 𝓝 (z, v), ContDiffAt ℝ ∞ G a ∧ G a ∈ ball (z₀, (0 : E3)) r₄ ∧
        a.1 ∈ ball z₀ (min r₄ (min r₅ r₆)) := by
      filter_upwards [hT, continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hz.2)] with a ha haz
      refine ⟨contDiffAt_fst.prodMk (ha.1.smul contDiffAt_snd), ?_, haz⟩
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) haz,
        mem_ball_zero_iff.2 (ha.2.2.1.trans_le (hr'.2.trans (min_le_right _ _)))⟩
    have hX : ∀ q ∈ ball (z₀, (0 : E3)) r₄, ContDiffAt ℝ ∞ X q := fun q hq =>
      contDiffAt_orbit (fun _ _ => rfl) h.contDiff_retract.contDiffAt (hr₄' hq).1.1 0
    refine ⟨fun a => (X (G a), S (G a)), ?_, ?_, ?_⟩
    · filter_upwards [hG] with a ha
      exact ((hX _ ha.2.1).comp a ha.1).prodMk ((hr₄' ha.2.1).2.1.comp a ha.1)
    · filter_upwards [hG, hT] with a ha haT haK q
      rw [((hr₆' (hgood a.1 ha.2.2)).1 haK hτ.1).2 a.2 q]
      constructor
      · rintro ⟨t, ht, htr, hl, rfl⟩
        rw [(haT.2.2.2 t ht htr).1 hl]
      · rintro rfl
        exact ⟨T a, haT.2.1, haT.2.2.1, (haT.2.2.2 _ haT.2.1 haT.2.2.1).2 rfl, rfl⟩
    · intro k' v' hk hsl
      obtain ⟨hTd, hT0, -, -⟩ := hT.self_of_nhds
      obtain ⟨-, hq, -⟩ := hG.self_of_nhds
      let n' : E3 := T (z, v) • v' + fderiv ℝ T (z, v) ((0, k'), v') • v
      have hGd : HasFDerivAt G ((ContinuousLinearMap.fst ℝ (P × E) E3).prod
          (T (z, v) • ContinuousLinearMap.snd ℝ (P × E) E3 +
            (fderiv ℝ T (z, v)).smulRight v)) (z, v) :=
        hasFDerivAt_fst.prodMk ((hTd.differentiableAt (by simp)).hasFDerivAt.smul hasFDerivAt_snd)
      have hXd := ((hX _ hq).differentiableAt (by simp)).hasFDerivAt
      have hSd := ((hr₄' hq).2.1.differentiableAt (by simp)).hasFDerivAt
      have hΦ : fderiv ℝ (fun a => (X (G a), S (G a))) (z, v) ((0, k'), v') =
          (fderiv ℝ X (G (z, v)) ((0, k'), n'), fderiv ℝ S (G (z, v)) ((0, k'), n')) := by
        have h4 : HasFDerivAt (fun a => (X (G a), S (G a))) _ (z, v) :=
          (hXd.comp (z, v) hGd).prodMk (hSd.comp (z, v) hGd)
        rw [h4.fderiv]
        rfl
      obtain ⟨h4, h5⟩ := (hr₄' hq).2.2 k' n'
      have hk' : fderiv ℝ κ (G (z, v)).1 (0, k') = k' := hk
      have hκ' : κ (G (z, v)).1 = z.2 := hκ
      rw [hk'] at h4
      rw [hk', hκ'] at h5
      rw [hΦ]
      refine ⟨fun hvv' h0 => ?_, h5 hsl⟩
      obtain rfl := h4 h0
      refine ⟨rfl, ?_⟩
      -- the coordinates of the starting point are the direction times the radius
      have h6 : HasFDerivAt (fun n => X (z, n) - κ z)
          ((fderiv ℝ X (G (z, v))).comp (ContinuousLinearMap.inr ℝ (P × E) E3)) (T (z, v) • v) :=
        (hXd.comp (T (z, v) • v) (hasFDerivAt_prodMk_right z (T (z, v) • v))).sub_const (κ z)
      have h7 : (fun n => realPart (N z (X (z, n) - κ z))) =ᶠ[𝓝 (T (z, v) • v)] id := by
        filter_upwards [(Continuous.prodMk_right z).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds hq)] with n hn
        have h8 : X (z, n) - κ z = w (z, n) 0 := by simp [X, x]
        rw [h8]
        exact (hr₄' hn).1.2.1
      have h8 := ((realPart.comp ((N z).restrictScalars ℝ)).hasFDerivAt.comp
        (T (z, v) • v) h6).unique ((hasFDerivAt_id _).congr_of_eventuallyEq h7)
      have h9 : n' = 0 := by
        have h10 := congrArg (fun L => L n') h8
        simpa using h10.symm.trans (congrArg (fun y => realPart (N z y)) h0)
      have h10 := congrArg (inner ℝ v') h9
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm v, hvv', mul_zero,
        add_zero, inner_zero_right, mul_eq_zero] at h10
      exact inner_self_eq_zero.1 (h10.resolve_left hT0.ne')

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
