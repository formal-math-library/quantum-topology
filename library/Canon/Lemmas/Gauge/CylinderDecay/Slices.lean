/-
The square norm of the velocity of a flow on the slices and its exponential decay.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Energy
import Canon.Lemmas.Gauge.CylinderDecay.TimeDeriv
import Canon.Lemmas.Analysis.DecayInequality

/-!
# The square norm on the slices

Let `a` be a flow, `v` its velocity and `h` the energy of `v` on the slices.  Differentiating the
flow equation `N v = -F a` gives `N v' = -rot v`, and the symmetry of the rotation gives
`h'' = 4 |v'|² + O(sup |v| h)`.  Where the gap `h ≤ C |rot v|²` holds this forces exponential decay.

## Main results

* `Gauge.CylinderDecay.Model.IsFlow.weight_velocity_velocity`: the equation for the second
  derivative.
* `Gauge.CylinderDecay.Model.IsFlow.hasDerivAt_deriv_energy`: the second derivative of `h`.
* `Gauge.CylinderDecay.Model.IsFlow.exists_l2_decay_of_gap`: exponential decay of `h`.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

namespace Model

variable {ι : Type*} [Fintype ι] {Y : Model ι}

/-- The pairing of one-forms is symmetric. -/
theorem pairing_comm (u w : ι → Fin 3 → Coord → Fib) : Y.pairing u w = Y.pairing w u := by
  refine Finset.sum_congr rfl fun γ _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [density, sum_inner_weight]
  rw [Finset.sum_comm]
  refine congrArg (Y.φ γ γ x * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [real_inner_comm, Y.N_symm γ x j i]

/-- The derivative of the pairing of two smooth paths of one-forms. -/
theorem hasDerivAt_pairing {u w : ℝ → ι → Fin 3 → Coord → Fib}
    (hu : ∀ γ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => u p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ))
    (hw : ∀ γ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => w p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Y.pairing (u s) (w s))
      (Y.pairing (velocity u t) (w t) + Y.pairing (u t) (velocity w t)) t := by
  set D : ι → ℝ → Coord → ℝ := fun γ s x => Y.density (u s) (w s) γ x with hDdef
  have hD : ∀ γ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => D γ p.1 p.2) (Ioi 0 ×ˢ Y.Q γ) := fun γ =>
    ContDiffOn.sum fun i _ => (hu γ i).inner ℝ (ContDiffOn.sum fun j _ =>
      ((Y.N_smooth γ i j).comp contDiff_snd.contDiffOn fun p hp => hp.2).smul (hw γ j))
  have hvel : ∀ (z : ℝ → ι → Fin 3 → Coord → Fib),
      (∀ γ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => z p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ)) →
      ∀ γ i, ∀ x ∈ Y.Q γ, HasDerivAt (fun s => z s γ i x) (velocity z t γ i x) t :=
    fun z hz γ i x hx => (hasDerivAt_path (F := fun s y => z s γ i y) (Y.isOpen_Q γ) (hz γ i) ht
      hx).differentiableAt.hasDerivAt
  have hder : ∀ γ, ∀ x ∈ Y.Q γ, deriv (fun s => D γ s x) t =
      Y.density (velocity u t) (w t) γ x + Y.density (u t) (velocity w t) γ x := by
    intro γ x hx
    refine HasDerivAt.deriv ?_
    refine (HasDerivAt.fun_sum fun i _ => (hvel u hu γ i x hx).inner ℝ
      (HasDerivAt.fun_sum fun j _ => (hvel w hw γ j x hx).const_smul (Y.N γ x i j))).congr_deriv ?_
    rw [Finset.sum_add_distrib, add_comm]
    rfl
  have hcont : ∀ γ (z z' : ι → Fin 3 → Coord → Fib), (∀ i, ContinuousOn (z γ i) (Y.Q γ)) →
      (∀ i, ContinuousOn (z' γ i) (Y.Q γ)) → ContinuousOn (Y.density z z' γ) (Y.Q γ) :=
    fun γ z z' hz hz' => continuousOn_finsetSum _ fun i _ => (hz i).inner
      (continuousOn_finsetSum _ fun j _ => (Y.N_smooth γ i j).continuousOn.smul (hz' j))
  have hslice : ∀ (z : ℝ → ι → Fin 3 → Coord → Fib),
      (∀ γ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => z p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ)) →
      ∀ γ i, ContinuousOn (z t γ i) (Y.Q γ) ∧ ContinuousOn (velocity z t γ i) (Y.Q γ) :=
    fun z hz γ i => ⟨(contDiffOn_slice (F := fun s x => z s γ i x) (hz γ i) ht).continuousOn,
      (contDiffOn_slice (F := fun s x => velocity z s γ i x)
        (contDiffOn_deriv_path (F := fun s y => z s γ i y) (Y.isOpen_Q γ) (hz γ i)) ht).continuousOn⟩
  refine (HasDerivAt.fun_sum fun γ _ => hasDerivAt_integral_mul_path (F := D γ) (Y.isOpen_Q γ)
    (Y.φ_smooth γ).continuous (Y.hasCompactSupport_φ γ) (Y.tsupport_φ_subset γ) (hD γ)
    ht).congr_deriv ?_
  rw [pairing, pairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← integral_add
    (Y.integrable_φ_mul (hcont γ _ _ (fun i => (hslice u hu γ i).2) fun i => (hslice w hw γ i).1))
    (Y.integrable_φ_mul (hcont γ _ _ (fun i => (hslice u hu γ i).1) fun i => (hslice w hw γ i).2))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Y.Q γ
  · simp only [hder γ x hx, mul_add]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]

namespace IsFlow

variable {a : ℝ → ι → Fin 3 → Coord → Fib}

/-- The derivative of the velocity is smooth in time and space. -/
theorem smooth_velocity_velocity (ha : Y.IsFlow a) (γ : ι) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord => velocity (velocity a) p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ) :=
  contDiffOn_deriv_path (F := fun s y => velocity a s γ i y) (Y.isOpen_Q γ) (ha.smooth_velocity γ i)

/-- The derivative of the velocity is a one-form with values in the adjoint bundle. -/
theorem isForm_velocity_velocity (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) :
    Y.IsForm (velocity (velocity a) t) :=
  Y.isForm_velocity ha.smooth_velocity (fun _ hs => ha.isForm_velocity hs) ht

/-- The derivative of the flow equation: the weighted derivative of the velocity is minus the
rotation of the velocity. -/
theorem weight_velocity_velocity (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) (γ : ι) (i : Fin 3)
    {x : Coord} (hx : x ∈ Y.Q γ) :
    weight (Y.N γ) (velocity (velocity a) t γ) i x = -covRot (a t γ) (velocity a t γ) i x := by
  have h1 : HasDerivAt (fun s => weight (Y.N γ) (velocity a s γ) i x)
      (weight (Y.N γ) (velocity (velocity a) t γ) i x) t :=
    HasDerivAt.fun_sum fun j _ => ((hasDerivAt_path (F := fun s y => velocity a s γ j y)
      (Y.isOpen_Q γ) (ha.smooth_velocity γ j) ht hx).differentiableAt.hasDerivAt).const_smul
      (Y.N γ x i j)
  have h2 := (hasDerivAt_curv_path (a := fun s => a s γ) (Y.isOpen_Q γ) (ha.smooth γ) ht hx i).neg
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds ht] with s hs using ha.eqn s hs γ i x hx

/-- The second derivative of the flow equation. -/
theorem weight_velocity_velocity_velocity (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) (γ : ι)
    (i : Fin 3) {x : Coord} (hx : x ∈ Y.Q γ) :
    weight (Y.N γ) (velocity (velocity (velocity a)) t γ) i x =
      -(covRot (a t γ) (velocity (velocity a) t γ) i x +
        (2 : ℝ) • br (velocity a t γ (i + 1) x) (velocity a t γ (i + 2) x)) := by
  have h1 : HasDerivAt (fun s => weight (Y.N γ) (velocity (velocity a) s γ) i x)
      (weight (Y.N γ) (velocity (velocity (velocity a)) t γ) i x) t :=
    HasDerivAt.fun_sum fun j _ => ((hasDerivAt_path (F := fun s y => velocity (velocity a) s γ j y)
      (Y.isOpen_Q γ) (ha.smooth_velocity_velocity γ j) ht hx).differentiableAt.hasDerivAt).const_smul
      (Y.N γ x i j)
  have h2 := (hasDerivAt_covRot_path (a := fun s => a s γ) (u := fun s => velocity a s γ)
    (Y.isOpen_Q γ) (ha.smooth γ) (ha.smooth_velocity γ) ht hx i).neg
  have h3 : (2 : ℝ) • br (velocity a t γ (i + 1) x) (velocity a t γ (i + 2) x) =
      br (velocity a t γ (i + 1) x) (velocity a t γ (i + 2) x) -
        br (velocity a t γ (i + 2) x) (velocity a t γ (i + 1) x) := by
    rw [br_swap (velocity a t γ (i + 2) x), two_smul, sub_neg_eq_add]
  rw [h3]
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds ht] with s hs using ha.weight_velocity_velocity hs γ i hx

/-- The divergence of the weighted velocity vanishes, by the Bianchi identity. -/
theorem covDiv_weight_velocity (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) (γ : ι) {x : Coord}
    (hx : x ∈ Y.Q γ) : covDiv (a t γ) (weight (Y.N γ) (velocity a t γ)) x = 0 := by
  have e : ∀ i, covd (a t γ) i (weight (Y.N γ) (velocity a t γ) i) x =
      -covd (a t γ) i (curv (a t γ) i) x := by
    intro i
    have h1 : weight (Y.N γ) (velocity a t γ) i =ᶠ[𝓝 x] fun y => -curv (a t γ) i y := by
      filter_upwards [(Y.isOpen_Q γ).mem_nhds hx] with y hy using ha.eqn t ht γ i y hy
    rw [covd, covd, pd_congr h1 i, h1.eq_of_nhds]
    simp [pd, fderiv_fun_neg, neg_add, add_comm]
  have h := covDiv_curv (Y.isOpen_Q γ) ((ha.isConn t ht).smooth γ) hx
  rw [covDiv] at h ⊢
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_neg_distrib, h, neg_zero]

/-- The cubic density of a one-form. -/
def cubic (u : Fin 3 → Coord → Fib) (x : Coord) : ℝ :=
  ∑ i, ⟪u i x, br (u (i + 1) x) (u (i + 2) x)⟫

/-- The second derivative of the energy of the velocity. -/
theorem hasDerivAt_deriv_energy (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Y.energy (velocity a s))
        (2 * Y.pairing (velocity a t) (velocity (velocity a) t)) t ∧
      HasDerivAt (fun s => 2 * Y.pairing (velocity a s) (velocity (velocity a) s))
        (4 * Y.energy (velocity (velocity a) t) -
          4 * ∑ γ, ∫ x, Y.φ γ γ x * cubic (velocity a t γ) x) t := by
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_pairing ha.smooth_velocity ha.smooth_velocity ht).congr_deriv ?_
    rw [pairing_comm (velocity (velocity a) t), two_mul]
  refine ((hasDerivAt_pairing ha.smooth_velocity ha.smooth_velocity_velocity ht).const_mul
    2).congr_deriv ?_
  have hv := ha.isForm_velocity ht
  have hv1 := ha.isForm_velocity_velocity ht
  have hs1 : ∀ γ i, ContinuousOn (covRot (a t γ) (velocity (velocity a) t γ) i) (Y.Q γ) :=
    fun γ i => (ContDiffOn.sub
      (contDiffOn_covd (Y.isOpen_Q γ) ((ha.isConn t ht).smooth γ) (hv1.smooth γ _) _)
      (contDiffOn_covd (Y.isOpen_Q γ) ((ha.isConn t ht).smooth γ) (hv1.smooth γ _) _)).continuousOn
  have key : Y.pairing (velocity a t) (velocity (velocity (velocity a)) t) =
      Y.energy (velocity (velocity a) t) -
        2 * ∑ γ, ∫ x, Y.φ γ γ x * cubic (velocity a t γ) x := by
    have hsymm := Y.sum_integral_inner_covRot (ha.isConn t ht) hv hv1
    have hcub : ∀ γ, ContinuousOn (cubic (velocity a t γ)) (Y.Q γ) := fun γ =>
      continuousOn_finsetSum _ fun i _ => (hv.smooth γ i).continuousOn.inner
        ((continuousOn_const.clm_apply (hv.smooth γ (i + 1)).continuousOn).clm_apply
          (hv.smooth γ (i + 2)).continuousOn)
    have h1 : Y.pairing (velocity a t) (velocity (velocity (velocity a)) t) =
        -(∑ γ, ∫ x, Y.φ γ γ x *
          ∑ i, ⟪velocity a t γ i x, covRot (a t γ) (velocity (velocity a) t γ) i x⟫) -
        2 * ∑ γ, ∫ x, Y.φ γ γ x * cubic (velocity a t γ) x := by
      rw [pairing, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← integral_neg, ← integral_const_mul, ← integral_sub
        (Y.integrable_φ_mul (continuousOn_finsetSum _ fun i _ =>
          (hv.smooth γ i).continuousOn.inner (hs1 γ i))).fun_neg
        ((Y.integrable_φ_mul (hcub γ)).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Y.Q γ
      · simp only [density, ha.weight_velocity_velocity_velocity ht γ _ hx, inner_neg_right,
          inner_add_right, real_inner_smul_right, Finset.sum_neg_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, cubic]
        ring
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]
    rw [h1, ← hsymm, energy, pairing, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Y.Q γ
    · simp only [density, ha.weight_velocity_velocity ht γ _ hx, inner_neg_right, ← mul_neg,
        ← Finset.sum_neg_distrib, real_inner_comm (covRot _ _ _ x)]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]
  rw [key, ← energy]
  ring

/-- The square norm of the velocity is controlled by that of the curvature. -/
theorem exists_sum_norm_velocity_le (ha : Y.IsFlow a) (γ : ι) {K : Set Coord} (hK : IsCompact K)
    (hKQ : K ⊆ Y.Q γ) :
    ∃ C, 0 ≤ C ∧ ∀ t > 0, ∀ x ∈ K,
      ∑ i, ‖velocity a t γ i x‖ ^ 2 ≤ C * ∑ i, ‖curv (a t γ) i x‖ ^ 2 := by
  obtain ⟨μ, hμ, Λ, hbd⟩ := exists_weight_bounds hK
    (fun i j => (Y.N_smooth γ i j).continuousOn.mono hKQ) fun x hx => Y.N_pos γ x (hKQ hx)
  refine ⟨(μ ^ 2)⁻¹, by positivity, fun t ht x hx => ?_⟩
  have h1 := (hbd x hx (velocity a t γ)).1
  simp only [ha.eqn t ht γ _ x (hKQ hx)] at h1
  have h2 : ∀ i, ⟪velocity a t γ i x, -curv (a t γ) i x⟫ ≤
      μ / 2 * ‖velocity a t γ i x‖ ^ 2 + (2 * μ)⁻¹ * ‖curv (a t γ) i x‖ ^ 2 := by
    intro i
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    have := sq_nonneg (μ * ‖velocity a t γ i x‖ - ‖curv (a t γ) i x‖)
    field_simp
    nlinarith
  have h3 := h1.trans (Finset.sum_le_sum fun i _ => h2 i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  field_simp at h3 ⊢
  nlinarith

/-- **Exponential decay on the slices from a gap.**  If the curvature tends to zero uniformly on
compact sets and the velocity has a gap for late times, its square integrals decay
exponentially. -/
theorem exists_l2_decay_of_gap (ha : Y.IsFlow a)
    (hsup : ∀ γ, ∀ K ⊆ Y.Q γ, IsCompact K → ∀ ε > 0, ∀ᶠ t in atTop, ∀ i, ∀ x ∈ K,
      ‖curv (a t γ) i x‖ ≤ ε)
    (hgap : ∃ C : ℝ, ∀ᶠ t in atTop, Y.energy (velocity a t) ≤ C * ∑ γ,
      ((∑ i, ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covRot (a t γ) (velocity a t γ) i x‖ ^ 2) +
        ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
          ‖covDiv (a t γ) (weight (Y.N γ) (velocity a t γ)) x‖ ^ 2)) :
    ∃ δ > 0, ∀ γ, ∀ K ⊆ Y.Q γ, IsCompact K → ∃ C : ℝ, ∀ t ≥ 1,
      ∫ x in K, ∑ i, ‖velocity a t γ i x‖ ^ 2 ≤ C * Real.exp (-δ * t) := by
  obtain ⟨C₀, hgap⟩ := hgap
  -- the weights on the closed outer boxes and the control by the energy
  choose μ hμ Λ hbd using fun γ => exists_weight_bounds
    (isCompact_Icc (a := Y.lo' γ) (b := Y.hi' γ))
    (fun i j => (Y.N_smooth γ i j).continuousOn.mono (Y.outer_subset γ))
    fun x hx => Y.N_pos γ x (Y.outer_subset γ hx)
  choose D hD0 hD using fun γ =>
    Y.exists_setIntegral_le_energy γ (isCompact_Icc (a := Y.lo' γ) (b := Y.hi' γ))
      (Y.outer_subset γ)
  set R : ℝ := max C₀ 1 * (∑ γ, |Λ γ| * D γ) + 1 with hR
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ γ, |Λ γ| * D γ := Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (hD0 γ)
    positivity
  have hgap' : ∀ᶠ t in atTop, Y.energy (velocity a t) ≤
      R * Y.energy (velocity (velocity a) t) := by
    filter_upwards [hgap, eventually_gt_atTop 0] with t h ht
    have hle : ∀ γ, (∑ i, ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
        ‖covRot (a t γ) (velocity a t γ) i x‖ ^ 2) +
          ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
            ‖covDiv (a t γ) (weight (Y.N γ) (velocity a t γ)) x‖ ^ 2 ≤
        |Λ γ| * D γ * Y.energy (velocity (velocity a) t) := by
      intro γ
      have hz : ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
          ‖covDiv (a t γ) (weight (Y.N γ) (velocity a t γ)) x‖ ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
          simp [ha.covDiv_weight_velocity ht γ (Y.outer_subset γ hx)]
      have hv1 := ha.isForm_velocity_velocity ht
      have hc : ∀ i, IntegrableOn (fun x => ‖covRot (a t γ) (velocity a t γ) i x‖ ^ 2)
          (Icc (Y.lo' γ) (Y.hi' γ)) := fun i =>
        ((((Y.contDiffOn_weight hv1 γ i).continuousOn.mono (Y.outer_subset γ)).neg.congr
          fun x hx => by simp [ha.weight_velocity_velocity ht γ i (Y.outer_subset γ hx)]).norm.pow
            2).integrableOn_compact isCompact_Icc
      have hsum : IntegrableOn (fun x => ∑ i, ‖velocity (velocity a) t γ i x‖ ^ 2)
          (Icc (Y.lo' γ) (Y.hi' γ)) :=
        (continuousOn_finsetSum _ fun i _ => ((hv1.smooth γ i).continuousOn.mono
          (Y.outer_subset γ)).norm.pow 2).integrableOn_compact isCompact_Icc
      rw [hz, add_zero, ← integral_finsetSum _ fun i _ => hc i, mul_assoc]
      calc ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖covRot (a t γ) (velocity a t γ) i x‖ ^ 2
          ≤ ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
              |Λ γ| * ∑ i, ‖velocity (velocity a) t γ i x‖ ^ 2 := by
            refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => hc i)
              (hsum.const_mul _) measurableSet_Icc fun x hx => ?_
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
              (((hbd γ x hx (velocity (velocity a) t γ)).2).trans (mul_le_mul_of_nonneg_right
                (le_abs_self _) (Finset.sum_nonneg fun i _ => sq_nonneg _)))
            rw [ha.weight_velocity_velocity ht γ i (Y.outer_subset γ hx), norm_neg]
        _ ≤ |Λ γ| * (D γ * Y.energy (velocity (velocity a) t)) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hD γ _ hv1) (abs_nonneg _)
    have h0 := Y.energy_nonneg (velocity (velocity a) t)
    refine h.trans ?_
    have hS0 : 0 ≤ ∑ γ, ((∑ i, ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
        ‖covRot (a t γ) (velocity a t γ) i x‖ ^ 2) +
          ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
            ‖covDiv (a t γ) (weight (Y.N γ) (velocity a t γ)) x‖ ^ 2) :=
      Finset.sum_nonneg fun γ _ => add_nonneg (Finset.sum_nonneg fun i _ =>
        integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hS0).trans
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hle γ) (by positivity)).trans ?_)
    rw [← Finset.sum_mul, ← mul_assoc, hR]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h0
  -- smallness of the velocity and the cubic term
  choose μi hμi Λi hbdi using fun γ => exists_weight_bounds
    (isCompact_Icc (a := Y.lo γ) (b := Y.hi γ))
    (fun i j => (Y.N_smooth γ i j).continuousOn.mono (Y.Icc_subset_Q γ))
    fun x hx => Y.N_pos γ x (Y.Icc_subset_Q γ hx)
  set S : ℝ := (∑ γ, (μi γ)⁻¹) + 1 with hS
  have hS0 : 0 < S := by
    have : 0 ≤ ∑ γ, (μi γ)⁻¹ := Finset.sum_nonneg fun γ _ => (inv_pos.2 (hμi γ)).le
    positivity
  choose Cv hCv0 hCv using fun γ =>
    ha.exists_sum_norm_velocity_le γ (isCompact_Icc (a := Y.lo γ) (b := Y.hi γ)) (Y.Icc_subset_Q γ)
  set ε : ℝ := 1 / (2 * R * S) with hε
  have hsmall : ∀ᶠ t in atTop, ∀ γ, ∀ x ∈ Icc (Y.lo γ) (Y.hi γ), ∀ i,
      ‖velocity a t γ i x‖ ≤ ε := by
    refine eventually_all.2 fun γ => ?_
    have hε' : 0 < ε / (3 * (Cv γ + 1)) := by
      have := hCv0 γ
      positivity
    filter_upwards [hsup γ _ (Y.Icc_subset_Q γ) isCompact_Icc _ hε', eventually_gt_atTop 0]
      with t h ht x hx i
    have h1 := (Finset.single_le_sum (f := fun i => ‖velocity a t γ i x‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (hCv γ t ht x hx)
    have h2 : ∑ j, ‖curv (a t γ) j x‖ ^ 2 ≤ 3 * (ε / (3 * (Cv γ + 1))) ^ 2 :=
      (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j x hx) 2).trans_eq
        (by simp)
    have hε0 : 0 ≤ ε := by positivity
    refine abs_le_of_sq_le_sq' ((h1.trans ((mul_le_mul_of_nonneg_left h2 (hCv0 γ)).trans ?_))) hε0
      |>.2
    have hc := hCv0 γ
    calc Cv γ * (3 * (ε / (3 * (Cv γ + 1))) ^ 2) = ε ^ 2 * (Cv γ / (3 * (Cv γ + 1) ^ 2)) := by
          field_simp
      _ ≤ ε ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
          rw [div_le_one (by positivity)]
          nlinarith
      _ = ε ^ 2 := mul_one _
  have hineq : ∀ᶠ t in atTop, (1 / R) * Y.energy (velocity a t) ≤
      4 * Y.energy (velocity (velocity a) t) -
        4 * ∑ γ, ∫ x, Y.φ γ γ x * cubic (velocity a t γ) x := by
    filter_upwards [hgap', hsmall, eventually_gt_atTop 0] with t h1 h2 ht
    have hv := ha.isForm_velocity ht
    have hcub : ∑ γ, ∫ x, Y.φ γ γ x * cubic (velocity a t γ) x ≤
        ε * S * Y.energy (velocity a t) := by
      rw [energy, pairing, Finset.mul_sum]
      refine Finset.sum_le_sum fun γ _ => ?_
      rw [← integral_const_mul]
      refine integral_mono (Y.integrable_φ_mul (continuousOn_finsetSum _ fun i _ =>
        (hv.smooth γ i).continuousOn.inner ((continuousOn_const.clm_apply
          (hv.smooth γ (i + 1)).continuousOn).clm_apply (hv.smooth γ (i + 2)).continuousOn)))
        ((Y.integrable_φ_mul (Y.continuousOn_density hv hv γ)).const_mul _) fun x => ?_
      by_cases hx : x ∈ Icc (Y.lo γ) (Y.hi γ)
      · have hxQ := Y.Icc_subset_Q γ hx
        have hd := (hbdi γ x hx (velocity a t γ)).1
        have hd0 := Y.density_nonneg (velocity a t) hxQ
        have hb : ∀ i, ⟪velocity a t γ i x, br (velocity a t γ (i + 1) x)
            (velocity a t γ (i + 2) x)⟫ ≤
            ε * ((‖velocity a t γ (i + 1) x‖ ^ 2 + ‖velocity a t γ (i + 2) x‖ ^ 2) / 2) :=
          fun i => by
            refine ((real_inner_le_norm _ _).trans (mul_le_mul (h2 γ x hx i)
              (norm_br_le _ _) (norm_nonneg _) (by positivity))).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [sq_nonneg (‖velocity a t γ (i + 1) x‖ - ‖velocity a t γ (i + 2) x‖)]
        have hc : cubic (velocity a t γ) x ≤ ε * ∑ i, ‖velocity a t γ i x‖ ^ 2 := by
          refine (Finset.sum_le_sum fun i _ => hb i).trans (le_of_eq ?_)
          simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
            show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
            show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
            show (2 : Fin 3) + 2 = 1 from rfl]
          ring
        have hS' : ∑ i, ‖velocity a t γ i x‖ ^ 2 ≤ S * Y.density (velocity a t) (velocity a t) γ x := by
          have h3 : ∑ i, ‖velocity a t γ i x‖ ^ 2 ≤
              (μi γ)⁻¹ * Y.density (velocity a t) (velocity a t) γ x := by
            rw [inv_mul_eq_div, le_div_iff₀ (hμi γ), mul_comm]
            exact hd
          refine h3.trans (mul_le_mul_of_nonneg_right ?_ hd0)
          have h4 := Finset.single_le_sum (f := fun δ => (μi δ)⁻¹)
            (fun δ _ => (inv_pos.2 (hμi δ)).le) (Finset.mem_univ γ)
          linarith
        refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hS' (by positivity)))
          (Y.φ_nonneg γ γ x)).trans (le_of_eq ?_)
        ring
      · simp [image_eq_zero_of_notMem_tsupport fun h =>
          hx (openBox_subset_Icc _ _ (Y.φ_support γ h))]
    have e : ε * S = 1 / (2 * R) := by
      rw [hε]
      field_simp
    rw [e] at hcub
    have h3 : 4 / R * Y.energy (velocity a t) ≤ 4 * Y.energy (velocity (velocity a) t) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
      linarith
    have h4 : 4 / R * Y.energy (velocity a t) -
        4 * (1 / (2 * R) * Y.energy (velocity a t)) = 2 / R * Y.energy (velocity a t) := by
      field_simp
      ring
    have h5 : 1 / R * Y.energy (velocity a t) ≤ 2 / R * Y.energy (velocity a t) :=
      mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Y.energy_nonneg _)
    linarith
  obtain ⟨C₁, hC₁0, hC₁⟩ := Y.exists_energy_le
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hineq.and (hsmall.and (eventually_ge_atTop (1 : ℝ))))
  set T₀ := max T 1 with hT₀
  set δ : ℝ := Real.sqrt (1 / R) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  set B : ℝ := C₁ * ∑ γ, (3 * ε ^ 2) * (volume : Measure Coord).real (Icc (Y.lo γ) (Y.hi γ))
  have hdec := DecayInequality.le_exp_mul_of_sq_mul_le_deriv2 (f := fun t => Y.energy (velocity a t))
    (T := T₀) (B := B) hδ0
    (fun t ht => (ha.hasDerivAt_deriv_energy (lt_of_lt_of_le one_pos
      (le_trans (le_max_right _ _) ht))).1)
    (fun t ht => (ha.hasDerivAt_deriv_energy (lt_of_lt_of_le one_pos
      (le_trans (le_max_right _ _) ht))).2)
    (fun t ht => by
      rw [hδ, Real.sq_sqrt (by positivity)]
      exact (hT t (le_trans (le_max_left _ _) ht)).1)
    fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
      refine (hC₁ _ (ha.isForm_velocity ht0)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun γ _ => ?_) hC₁0)
      have hv := ha.isForm_velocity ht0
      refine (setIntegral_mono_on ((continuousOn_finsetSum _ fun i _ =>
        ((hv.smooth γ i).continuousOn.mono (Y.Icc_subset_Q γ)).norm.pow 2).integrableOn_compact
          isCompact_Icc) (integrableOn_const (C := 3 * ε ^ 2)
          isCompact_Icc.measure_lt_top.ne) measurableSet_Icc fun x hx => ?_).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
      refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        ((hT t (le_trans (le_max_left _ _) ht)).2.1 γ x hx i) 2).trans_eq (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T₀)).exists_bound_of_continuousOn
    (f := fun t => Y.energy (velocity a t)) fun t ht =>
      (ha.hasDerivAt_deriv_energy (lt_of_lt_of_le one_pos ht.1)).1.continuousAt.continuousWithinAt
  refine ⟨δ, hδ0, fun γ K hKQ hK => ?_⟩
  obtain ⟨DK, hDK0, hDK⟩ := Y.exists_setIntegral_le_energy γ hK hKQ
  refine ⟨DK * (max M (Y.energy (velocity a T₀)) * Real.exp (δ * T₀)), fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  refine (hDK _ (ha.isForm_velocity ht0)).trans ?_
  rw [mul_assoc DK]
  refine mul_le_mul_of_nonneg_left ?_ hDK0
  rw [mul_assoc, ← Real.exp_add, show δ * T₀ + -δ * t = -δ * (t - T₀) by ring]
  have hmax0 : 0 ≤ max M (Y.energy (velocity a T₀)) :=
    le_trans (Y.energy_nonneg _) (le_max_right _ _)
  rcases le_total t T₀ with h | h
  · refine ((le_abs_self _).trans ((hM t ⟨ht, h⟩).trans (le_max_left _ _))).trans
      (le_mul_of_one_le_right hmax0 (Real.one_le_exp (by nlinarith)))
  · exact (hdec t h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end IsFlow

end Model

end Gauge.CylinderDecay

end
