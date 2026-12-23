/-
Trajectories on half-lines that stay near a pair have finite energy.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.QuietTimes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The energy of trajectories near a pair

Near a pair, in square mean, the perturbed Chern-Simons-Dirac functional is bounded by the norm of
its gradient.  So its values along a trajectory on a half-line that stays near a pair, up to gauge
transformations, are bounded: otherwise they would become infinite in finite time.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_functional_sub_le_gradient`: the functional
  near a pair.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_functional_gaugeField_eq`: gauge transforms
  near a pair.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_integral_le_of_isNearPair`: **the energy is
  finite**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Functions that grow at least like their square** are bounded. -/
private theorem le_two_mul_of_forall_le {K e : ℝ → ℝ} {S A : ℝ} (hA : 0 < A)
    (he : ∀ t ≥ S, 0 ≤ e t) (hK : ∀ t ≥ S, HasDerivAt K (e t) t)
    (h : ∀ t ≥ S, K t ≤ A * (1 + √(e t))) {t : ℝ} (ht : S ≤ t) : K t ≤ 2 * A := by
  by_contra! h0
  have h1 : ∀ s ≥ t, K t ≤ K s := fun s hs => by
    have h1 := (convex_Ici t).mul_sub_le_image_sub_of_le_deriv (C := 0)
      (fun s hs => (hK s (ht.trans hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hK s (ht.trans (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hK s (ht.trans (interior_subset hs))).deriv]
        exact he s (ht.trans (interior_subset hs))) t self_mem_Ici s hs hs
    linarith
  have hpos : ∀ s ≥ t, 0 < K s := fun s hs => by linarith [h1 s hs]
  have h2 (s : ℝ) (hs : t ≤ s) : HasDerivAt (fun s => -(K s)⁻¹) (e s / K s ^ 2) s :=
    ((hK s (ht.trans hs)).inv (hpos s hs).ne').neg.congr_deriv (by ring)
  have h3 (s : ℝ) (hs : t ≤ s) : (4 * A ^ 2)⁻¹ ≤ e s / K s ^ 2 := by
    have h3 := h s (ht.trans hs)
    have h4 := h1 s hs
    have h5 := Real.sq_sqrt (he s (ht.trans hs))
    have h6 : K s ≤ 2 * A * √(e s) := by nlinarith
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (pow_pos (hpos s hs) 2), one_mul]
    nlinarith [pow_le_pow_left₀ (hpos s hs).le h6 2]
  have h4 : t ≤ t + 4 * A ^ 2 * (K t)⁻¹ := by
    have := hpos t le_rfl
    exact le_add_of_nonneg_right (by positivity)
  have h5 := (convex_Ici t).mul_sub_le_image_sub_of_le_deriv (C := (4 * A ^ 2)⁻¹)
    (fun s hs => (h2 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h2 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(h2 s (interior_subset hs)).deriv]
      exact h3 s (interior_subset hs)) t self_mem_Ici _ h4 h4
  rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h5
  linarith [inv_pos.2 (hpos _ h4)]

namespace SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

variable (D) in
/-- **The functional near a pair** is bounded by its gradient. -/
theorem exists_abs_functional_sub_le_gradient (hx : IsSmoothField x) :
    ∃ C, 0 ≤ C ∧ ∀ y, IsSmoothField y → fieldNorm D.frame 0 (y - x) ≤ 1 →
      |D.functional y - D.functional x| ≤ C * (1 + fieldNorm D.frame 0
        (gradient D.isLocalFrameOn D.field D.perturbation y)) * fieldNorm D.frame 0 (y - x) := by
  have he := D.isLocalFrameOn
  obtain ⟨B, hB⟩ := D.isTame.linear_bound
  obtain ⟨L, hL0, hL⟩ := exists_abs_chernSimonsDirac_sub_le he D.field D.contMDiff_field
    D.field_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_fieldInner he D.contMDiff_field D.field_ne_zero B
  have hf := D.isTame.exists_gradient.choose_spec.2
  set f := D.isTame.exists_gradient.choose
  set N := fieldNorm D.frame 0 x
  set G := fieldNorm D.frame 0 (gradient he D.field (fun _ => 0) x)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  refine ⟨L * (1 + G + C) + |B| * (N + 2), by positivity, fun y hy hyx => ?_⟩
  have hh : IsSmoothField (y - x) := ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
  have hH : 0 ≤ fieldNorm D.frame 0 (y - x) := Real.sqrt_nonneg _
  -- the function of the perturbation
  have h1 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖fieldInner D.frame (D.perturbation (x + s • (y - x))) (y - x)‖ ≤
        |B| * (N + 2) * fieldNorm D.frame 0 (y - x) := by
    have hs' := isSmoothField_add_smul hx hh s
    have h2 : fieldNorm D.frame 0 (x + s • (y - x)) ≤ N + 1 := by
      refine (fieldNorm_add_le he 0 hx (isSmoothField_smul hh s)).trans (add_le_add_right ?_ N)
      rw [fieldNorm_smul he 0 hh, abs_of_nonneg hs.1]
      exact mul_le_one₀ hs.2.le hH hyx
    refine (abs_fieldInner_le he (isSmoothField_apply D.isTame.smooth hs') hh).trans
      (mul_le_mul_of_nonneg_right ((hB _ hs').trans (mul_le_mul (le_abs_self B) ?_ (by positivity)
        (abs_nonneg B))) hH)
    linarith [sqrt_integral_spinor_le he hs']
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (IsGradientOf.hasDerivAt_line hf hx hh s).hasDerivWithinAt) h1
  rw [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] at h2
  -- the unperturbed functional
  have h3 := (hL x y hx hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (hC y _ hy (isSmoothField_apply D.isTame.smooth hy) (hB y hy)).2 _) hL0) hH)
  have h4 : D.functional y - D.functional x = chernSimonsDirac he D.field y -
      chernSimonsDirac he D.field x + (f y - f x) := add_sub_add_comm _ _ _ _
  have h5 : 0 ≤ fieldNorm D.frame 0 (gradient he D.field D.perturbation y) := Real.sqrt_nonneg _
  rw [h4]
  refine (abs_add_le _ _).trans ((add_le_add h3 h2).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hH
  change L * (1 + G + C * (1 + fieldNorm D.frame 0 (gradient he D.field D.perturbation y))) + _ ≤ _
  generalize fieldNorm D.frame 0 (gradient he D.field D.perturbation y) = M at h5
  have h6 : 0 ≤ (L * (1 + G) + |B| * (N + 2)) * M := by positivity
  linarith

/-- **Gauge transforms near a pair** in square mean have the same functional. -/
theorem exists_forall_functional_gaugeField_eq (hx : IsSmoothField x) :
    ∃ δ > 0, ∀ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x - x) ≤ δ →
        D.functional (gaugeField D.isLocalFrameOn D.field g x) = D.functional x := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨C, hC, h⟩ := D.exists_abs_functional_sub_le_gradient hx
  set G := fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field D.perturbation x)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  refine ⟨min 1 (C * (1 + G) + 1)⁻¹, by positivity, fun g hg hgx => ?_⟩
  have h1 := h _ (isSmoothField_gaugeField hn hg hx) (hgx.trans (min_le_left _ _))
  rw [gradient_gaugeField D.isTame D.field_ne_zero hn hg hx,
    fieldNorm_zero_turnField D.field_ne_zero hg, ← flow_gaugeField hg hx] at h1
  have h2 : C * (1 + G) *
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x - x) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hgx.trans (min_le_right _ _)) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h3 : D.flow x (gaugeField D.isLocalFrameOn D.field g x) = 0 := by
    by_contra h3
    have h4 : (1 : ℝ) ≤ |(D.flow x (gaugeField D.isLocalFrameOn D.field g x) : ℝ)| := by
      exact_mod_cast Int.one_le_abs h3
    rw [abs_mul, abs_of_pos (by positivity)] at h1
    nlinarith [Real.pi_gt_three]
  have h4 := flow_gaugeField hg hx
  rw [h3, Int.cast_zero, mul_zero] at h4
  linarith

variable (D) in
/-- **Trajectories on half-lines that stay near a pair** have finite energy. -/
theorem exists_forall_integral_le_of_isNearPair (hx : IsSmoothField x) :
    ∃ r > 0, ∀ (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice),
      IsTame D.isLocalFrameOn D.field q → ∀ (σ S : ℝ) (z : ℝ → MonopoleFloer.Field D.Slice),
        σ * σ = 1 → IsFlowOn D.isLocalFrameOn D.field (fun _ => q) {t | S ≤ σ * t} z →
        (∀ t, S ≤ σ * t → IsNearPair D.isLocalFrameOn D.field 0 r (z t) x) →
          ∃ E, ∀ a b, a ≤ b → S ≤ σ * a → S ≤ σ * b →
            ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E := by
  have he := D.isLocalFrameOn
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field D.contMDiff_field hu0
  have hiso {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) (x y : MonopoleFloer.Field D.Slice) :
      fieldNorm D.frame 0 (gaugeField he D.field g x - gaugeField he D.field g y) =
        fieldNorm D.frame 0 (x - y) := by
    have h1 := gaugeField_add_smul (he := he) (u := D.field) (g := g) y (x - y) 1
    rw [one_smul, one_smul, add_sub_cancel] at h1
    rw [h1, add_sub_cancel_left, fieldNorm_zero_turnField hu0 hg]
  obtain ⟨δ, hδ, h1⟩ := exists_forall_functional_gaugeField_eq hx
  refine ⟨min 1 (δ / 3), by positivity, fun q hq σ S z hσ hz hzx => ?_⟩
  have hzs := isSmoothField_slice hz.1
  have hJ : Convex ℝ {t | S ≤ σ * t} := convex_halfSpace_ge (IsLinearMap.isLinearMap_smul σ) S
  choose! g hg hgz using hzx
  -- the gauge transformations do not jump
  have h2 (t : ℝ) (ht : S ≤ σ * t) (s : ℝ) (hs : S ≤ σ * s) :
      D.functional (gaugeField he D.field (g t) x) =
        D.functional (gaugeField he D.field (g s) x) := by
    refine hJ.isPreconnected.induction₂ (fun t s => D.functional (gaugeField he D.field (g t) x) =
        D.functional (gaugeField he D.field (g s) x)) (fun t ht => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht hs
    have h2 : ∀ᶠ s in 𝓝 t, fieldNorm D.frame 0 (z t - z s) < δ / 3 := by
      refine (continuous_fieldNorm_family he (z := fun s => z t - z s)
        ⟨((hzs t).1.comp contMDiff_snd).sub hz.1.1, ((hzs t).2.comp contMDiff_snd).sub hz.1.2⟩
          0).continuousAt.eventually_lt_const ?_
      beta_reduce
      rw [sub_self, fieldNorm_zero_right]
      positivity
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h2 hs
    have hk := mul_mem_gaugeGroup (inv_mem_gaugeGroup (hg t ht)) (hg s hs)
    have h3 (w : MonopoleFloer.Field D.Slice) :
        gaugeField he D.field (fun y => (g t y)⁻¹ * g s y) (gaugeField he D.field (g t) w) =
          gaugeField he D.field (g s) w := by
      rw [gaugeField_gaugeField hu0 hk (hg t ht)]
      refine congrArg (gaugeField he D.field · w) (funext fun y => mul_inv_cancel_left₀ ?_ _)
      exact norm_ne_zero_iff.1 (by simp [(hg t ht).2 y])
    have h4 := functional_gaugeField_sub hx (isSmoothField_gaugeField hn (hg t ht) hx) hk
    rw [h3, h1 _ hk ?_] at h4
    · linarith
    have h5 := fieldNorm_sub_le he (isSmoothField_gaugeField hn hk hx)
      (isSmoothField_gaugeField hn (hg s hs) (hzs t)) hx 0
    have h6 := fieldNorm_sub_le he (isSmoothField_gaugeField hn (hg s hs) (hzs t))
      (isSmoothField_gaugeField hn (hg s hs) (hzs s)) hx 0
    rw [← h3, hiso hk, fieldNorm_sub_comm he hx (isSmoothField_gaugeField hn (hg t ht) (hzs t)),
      h3] at h5
    rw [hiso (hg s hs)] at h6
    linarith [(hgz t ht).trans (min_le_right _ _), (hgz s hs).trans (min_le_right _ _)]
  -- the functional is bounded by the velocity
  have hS : σ * (σ * S) = S := by rw [← mul_assoc, hσ, one_mul]
  obtain ⟨C, hC0, hC⟩ := (D.perturb hq).exists_abs_functional_sub_le_gradient hx
  set c := D.functional (gaugeField he D.field (g (σ * S)) x) - D.functional x -
    (D.perturb hq).functional x
  set v := timeDeriv 1 z with hv
  have hvs := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1)
  have h3 (t : ℝ) (ht : S ≤ σ * t) : |(D.perturb hq).functional (z t) + c| ≤
      2 * (C + 1) * (1 + √(fieldInner D.frame (v t) (v t))) := by
    have h3 := hC _ (isSmoothField_gaugeField hn (hg t ht) (hzs t))
      ((hgz t ht).trans (min_le_left _ _))
    have h4 := functional_perturb_gaugeField_sub hq hx (hzs t) (hg t ht)
    rw [h2 t ht (σ * S) hS.ge] at h4
    have h5 : fieldNorm D.frame 0 (gradient he D.field q (gaugeField he D.field (g t) (z t))) ≤
        2 * √(fieldInner D.frame (v t) (v t)) := by
      rw [gradient_gaugeField hq hu0 hn (hg t ht) (hzs t), fieldNorm_zero_turnField hu0 (hg t ht),
        ← neg_neg (gradient he D.field q (z t)), ← hz.2 t ht,
        ← Real.sqrt_sq (zero_le_two (α := ℝ)), ← Real.sqrt_mul (sq_nonneg 2)]
      refine Real.le_sqrt_of_sq_le ?_
      have h5 := fieldNorm_zero_sq_le_fieldInner he (hvs t)
      have h6 : fieldNorm D.frame 0 (-v t) = fieldNorm D.frame 0 (v t) := by
        simp [fieldNorm, derivNormSq]
      rw [← hv, h6]
      linarith
    have h6 : (D.perturb hq).functional (z t) + c =
        (D.perturb hq).functional (gaugeField he D.field (g t) (z t)) -
          (D.perturb hq).functional x := by
      linarith
    have h7 : 0 ≤ √(fieldInner D.frame (v t) (v t)) := Real.sqrt_nonneg _
    rw [h6]
    refine h3.trans ((mul_le_of_le_one_right (mul_nonneg hC0 (add_nonneg zero_le_one
      (Real.sqrt_nonneg _))) ((hgz t ht).trans (min_le_left _ _))).trans ?_)
    refine (mul_le_mul_of_nonneg_left (add_le_add_right h5 1) hC0).trans ?_
    nlinarith
  -- so it is bounded
  have h4 (s : ℝ) (hs : S ≤ s) : HasDerivAt
      (fun s => -σ * ((D.perturb hq).functional (z (σ * s)) + c))
      (fieldInner D.frame (v (σ * s)) (v (σ * s))) s := by
    have h4 := (D.perturb hq).isGradientOf_functional.hasDerivAt_comp he
      (isSmoothMap_gradient hn hq.smooth) hz.1 (σ * s)
    refine (((h4.comp s ((hasDerivAt_id s).const_mul σ)).add_const c).const_mul (-σ)).congr_deriv ?_
    have h5 : gradient he D.field q (z (σ * s)) = (-1 : ℝ) • v (σ * s) := by
      rw [hv, hz.2 (σ * s) (by rwa [mem_ofPred_eq, ← mul_assoc, hσ, one_mul]), neg_one_smul,
        neg_neg]
    rw [h5, fieldInner_smul_left]
    linear_combination fieldInner D.frame (v (σ * s)) (v (σ * s)) * hσ
  have h5 (t : ℝ) (ht : S ≤ σ * t) : -σ * ((D.perturb hq).functional (z t) + c) ≤ 4 * (C + 1) := by
    have h5 := le_two_mul_of_forall_le (A := 2 * (C + 1)) (by positivity)
      (fun _ _ => fieldInner_self_nonneg _ _) h4 (fun s hs => by
        refine (le_abs_self _).trans (le_of_eq_of_le ?_ (h3 (σ * s)
          (by rwa [← mul_assoc, hσ, one_mul])))
        rw [abs_mul, abs_neg, abs_eq_abs.2 (mul_self_eq_one_iff.1 hσ), abs_one, one_mul]) ht
    rw [← mul_assoc, hσ, one_mul] at h5
    linarith
  have h6 {a b : ℝ} (ha : S ≤ σ * a) (hb : S ≤ σ * b) : Icc a b ⊆ {t | S ≤ σ * t} :=
    hJ.ordConnected.out ha hb
  refine ⟨4 * (4 * (C + 1) + σ * ((D.perturb hq).functional (z (σ * S)) + c)),
    fun a b hab ha hb => (integral_fieldNorm_sq_le (D := D.perturb hq) hab
      (hz.mono (h6 ha hb))).trans ?_⟩
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · have h7 := functional_le_of_isFlowOn (D := D.perturb hq) (a := 1 * S) (b := a) (by linarith)
      (hz.mono (h6 hS.ge ha))
    linarith [h5 b hb]
  · have h7 := functional_le_of_isFlowOn (D := D.perturb hq) (a := b) (b := -1 * S) (by linarith)
      (hz.mono (h6 hb hS.ge))
    linarith [h5 a ha]

end SliceDatum

end FurtherProofs.MonopoleKnot
