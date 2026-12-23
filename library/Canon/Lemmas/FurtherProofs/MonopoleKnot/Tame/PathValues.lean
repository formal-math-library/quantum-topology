/-
Phase functions along paths of pairs with limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineAlgebra

/-!
# Phase functions along paths

A smooth path of pairs that converges at both ends is bounded, and phase functions and integrals of
their cosines are Lipschitz continuous on bounded sets of pairs.  So the integrals of a phase atlas
are bounded along the path, and their derivatives along a path of variations are bounded by the
norms of the variations.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_fieldNorm_le`
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_abs_sub_le`,
  `FurtherProofs.MonopoleKnot.IsCosineFamily.exists_abs_sub_le`
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_abs_total_le`,
  `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_abs_deriv_total_le`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The derivatives of a smooth function in one variable are continuous in the others. -/
theorem continuous_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} (hf : ContDiff ℝ ∞ fun p : E × ℝ => f p.1 p.2) :
    Continuous fun p => deriv (f p) 0 := by
  have h1 (p : E) : deriv (f p) 0 = fderiv ℝ (fun p : E × ℝ => f p.1 p.2) (p, 0) (0, 1) :=
    (((hf.differentiable (by simp)) (p, 0)).hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (p, a)) 0
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  simp only [h1]
  exact ((hf.continuous_fderiv (by simp)).comp (Continuous.prodMk_left 0)).clm_apply
    continuous_const

/-- Functions of the time and a phase that are bounded by integrable functions of the time are
integrable. -/
theorem integrableOn_of_abs_le {f : ℝ → ℝ} (hf : Integrable f) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (h : ∀ p, |g p| ≤ f p.1) (a b : ℝ) : IntegrableOn g (univ ×ˢ Icc a b) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (hf.comp_fst _).mono' hg.aestronglyMeasurable (ae_of_all _ h)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]

/-- The pairs near a path in the direction of a path of variations. -/
theorem isSmoothFamily_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hw : IsSmoothFamily w) {t : E → ℝ}
    (ht : ContDiff ℝ ∞ t) : IsSmoothFamily fun p : E × ℝ => z (t p.1) + p.2 • w (t p.1) := by
  have h1 : ContMDiff (𝓘(ℝ, E × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (E × ℝ) × Y => (t p.1.1, p.2) :=
    ((ht.comp contDiff_fst).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, E × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (E × ℝ) × Y => p.1.2 :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  exact ⟨(hz.1.comp h1).add (h2.smul (hw.1.comp h1)), (hz.2.comp h1).add (h2.smul (hw.2.comp h1))⟩

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- **Paths with limits are bounded.** -/
theorem exists_forall_fieldNorm_le {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hzx : TendsToField e atBot z x) (hzy : TendsToField e atTop z y) (k : ℕ) :
    ∃ R : ℝ, ∀ t, fieldNorm e k (z t) ≤ R := by
  have hzs := fun t => isSmoothField_slice hz t
  have h1 {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {l : Filter ℝ}
      (h : TendsToField e l z x) : ∀ᶠ t in l, fieldNorm e k (z t) ≤ 1 + fieldNorm e k x := by
    filter_upwards [((tendsToField_iff he hzs hx).1 h k).eventually_le_const one_pos] with t ht
    have h2 := fieldNorm_add_le he k (x := z t - x) ⟨(hzs t).1.sub hx.1, (hzs t).2.sub hx.2⟩ hx
    rw [sub_add_cancel] at h2
    linarith
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h1 hx hzx)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h1 hy hzy)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (continuous_fieldNorm_family he hz k).continuousOn
  refine ⟨max C (max (1 + fieldNorm e k x) (1 + fieldNorm e k y)), fun t => ?_⟩
  rcases le_total t a with h | h
  · exact (ha t h).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total b t with h' | h'
  · exact (hb t h').trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact ((le_abs_self _).trans (hC t ⟨h, h'⟩)).trans (le_max_left _ _)

omit [T2Space Y] in
/-- Bounds by the spinor are uniform along bounded paths. -/
theorem exists_mul_le {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {R : ℝ}
    (hR : ∀ t, fieldNorm e 0 (z t) ≤ R) (C : ℝ) : ∃ C' : ℝ, ∀ t b, 0 ≤ b →
      C * (√(∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e) + 1) * b ≤ C' * b :=
  ⟨|C| * (R + 1), fun t _ hb => mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (add_le_add_left ((sqrt_integral_spinor_le he (isSmoothField_slice hz t)).trans (hR t)) 1)
      (by positivity) (abs_nonneg C)) hb⟩

omit [T2Space Y] in
/-- Functions with bounded derivatives are Lipschitz continuous on bounded sets. -/
private theorem exists_abs_sub_le {L : Type*} {c : L → MonopoleFloer.Field Y → ℝ} {K : Set L}
    (hc : ∀ s x h, IsSmoothField x → IsSmoothField h → ContDiff ℝ ∞ fun a : ℝ => c s (x + a • h))
    (hd : ∃ C : ℝ, ∀ s ∈ K, ∀ x h, IsSmoothField x → IsSmoothField h →
      |deriv (fun a : ℝ => c s (x + a • h)) 0| ≤
        C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) * fieldNorm e 0 h) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ x y, IsSmoothField x → IsSmoothField y → fieldNorm e 0 x ≤ R →
      fieldNorm e 0 y ≤ R → |c s x - c s y| ≤ C * fieldNorm e 0 (x - y) := by
  obtain ⟨C, hC⟩ := hd
  refine ⟨|C| * (|R| + 1), by positivity, fun s hs x y hx hy hxR hyR => ?_⟩
  have hd : IsSmoothField (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
  have h1 := hc s y (x - y) hy hd
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun a : ℝ => c s (y + a • (x - y)))
    (f' := fun a => deriv (fun a : ℝ => c s (y + a • (x - y))) a)
    (C := |C| * (|R| + 1) * fieldNorm e 0 (x - y))
    (fun a _ => ((h1.differentiable (by simp)) a).hasDerivAt.hasDerivWithinAt) fun a ha => ?_
  · simpa using h2
  have h3 := isSmoothField_add_smul hy hd a
  have h4 := hC s hs (y + a • (x - y)) (x - y) h3 hd
  have h5 : deriv (fun a : ℝ => c s (y + a • (x - y))) a =
      deriv (fun b : ℝ => c s (y + a • (x - y) + b • (x - y))) 0 := by
    have h6 := deriv_comp_const_add (fun a : ℝ => c s (y + a • (x - y))) a 0
    rw [add_zero] at h6
    rw [← h6]
    simp only [add_smul, add_assoc]
  rw [Real.norm_eq_abs, h5]
  refine h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (add_le_add_left ?_ 1) (by positivity) (abs_nonneg C)) (Real.sqrt_nonneg _))
  refine (sqrt_integral_spinor_le he h3).trans (le_trans ?_ (le_abs_self R))
  have h6 : y + a • (x - y) = (1 - a) • y + a • x := by module
  rw [h6]
  refine (fieldNorm_add_le he 0 (isSmoothField_smul hy _) (isSmoothField_smul hx _)).trans ?_
  rw [fieldNorm_smul he 0 hy, fieldNorm_smul he 0 hx, abs_of_nonneg (sub_nonneg.2 ha.2.le),
    abs_of_nonneg ha.1]
  nlinarith [ha.1, ha.2]

section Lipschitz

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {c : L → MonopoleFloer.Field Y → ℝ}
  {K : Set L}

/-- **Phase functions are Lipschitz continuous** on bounded sets. -/
theorem IsPhaseFunction.exists_abs_sub_le
    {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hc : IsPhaseFunction e c G)
    (hK : IsCompact K) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ x y, IsSmoothField x → IsSmoothField y → fieldNorm e 0 x ≤ R →
      fieldNorm e 0 y ≤ R → |c s x - c s y| ≤ C * fieldNorm e 0 (x - y) :=
  MonopoleKnot.exists_abs_sub_le he (fun s _ _ hx hh => hc.contDiff he (s := fun _ => s)
    contDiff_const (isSmoothFamily_add_smul hx hh)) (hc.exists_abs_deriv_le he hK) R

/-- **Integrals of cosines are Lipschitz continuous** on bounded sets. -/
theorem IsCosineFamily.exists_abs_sub_le [Nonempty Y] (hc : IsCosineFamily e c) (hK : IsCompact K)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ x y, IsSmoothField x → IsSmoothField y → fieldNorm e 0 x ≤ R →
      fieldNorm e 0 y ≤ R → |c s x - c s y| ≤ C * fieldNorm e 0 (x - y) :=
  MonopoleKnot.exists_abs_sub_le he (fun s _ _ hx hh => hc.contDiff he (s := fun _ => s)
    contDiff_const (isSmoothFamily_add_smul hx hh)) (hc.exists_abs_deriv_le he hK) R

end Lipschitz

namespace PhaseAtlas

variable (P : PhaseAtlas e) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
  {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hw : IsSmoothFamily w)
  {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
include hu hz hv

include hw in
/-- The integrals of a phase atlas near a path in the direction of a path of variations. -/
theorem contDiff_total_variation : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
    P.total he u v (Complex.exp (p.1.2 * Complex.I)) (z p.1.1 + p.2 • w p.1.1) :=
  P.contDiff_total he hu (isSmoothFunctionFamily_const hv) (((Complex.ofRealCLM.contDiff.comp
    (contDiff_snd.comp contDiff_fst)).mul contDiff_const).cexp)
      (isSmoothFamily_variation hz hw contDiff_fst)

variable {R : ℝ} (hR : ∀ t, fieldNorm e 0 (z t) ≤ R)
include hR

/-- The integrals of a phase atlas along a bounded path are bounded. -/
theorem exists_abs_total_le : ∃ C : ℝ, ∀ (a : ℂ) (t : ℝ), ‖a‖ ≤ 1 →
    |P.total he u v a (z t)| ≤ C := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hK := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℂ) hv)
    contDiff_id
  obtain ⟨C, hC, h1⟩ := hG.exists_abs_sub_le he hK R
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hG.contDiff he contDiff_id
    (isSmoothFamily_const h0)).continuous.continuousOn
  have h2 : fieldNorm e 0 (0 : MonopoleFloer.Field Y) = 0 := by
    simpa using fieldNorm_smul he 0 h0 0
  refine ⟨C * R + B, fun a t ha => ?_⟩
  have h3 := h1 a (mem_closedBall_zero_iff.2 ha) (z t) 0 (isSmoothField_slice hz t) h0 (hR t)
    (h2.trans_le ((Real.sqrt_nonneg _).trans (hR 0)))
  rw [sub_zero] at h3
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h3.trans
    (mul_le_mul_of_nonneg_left (hR t) hC)) (hB a (mem_closedBall_zero_iff.2 ha)))

include hw in
/-- The derivatives of the integrals of a phase atlas along a path of variations. -/
theorem exists_abs_deriv_total_le : ∃ C : ℝ, ∀ (a : ℂ) (t : ℝ), ‖a‖ ≤ 1 →
    |deriv (fun r : ℝ => P.total he u v a (z t + r • w t)) 0| ≤ C * fieldNorm e 0 (w t) := by
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℂ) hv)
    contDiff_id
  obtain ⟨C, hC⟩ := hG.exists_abs_deriv_le he (isCompact_closedBall 0 1)
  obtain ⟨C', hC'⟩ := exists_mul_le he hz hR C
  exact ⟨C', fun a t ha => (hC a (mem_closedBall_zero_iff.2 ha) _ _ (isSmoothField_slice hz t)
    (isSmoothField_slice hw t)).trans (hC' t _ (Real.sqrt_nonneg _))⟩

end PhaseAtlas

end FurtherProofs.MonopoleKnot
