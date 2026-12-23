/-
Sections and forms over the closed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSign
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity

/-!
# Sections over the closed disc

The inversion of the half plane exchanges the origin and infinity.  Sections, forms and terms of
order zero that are smooth at infinity are bounded there, with the decay of their types, and a
Cauchy-Riemann operator carries sections to forms.  A solution of the equation that has a limit at
infinity is smooth there.

## Main definitions

* `KnotContact.closedSectionSpace`, `KnotContact.closedTargetSpace`: the spaces.

## Main results

* `KnotContact.dbarOperator_mem_closedTargets`: the operators.
* `KnotContact.exists_norm_le_of_closed`: bounds at infinity.
* `KnotContact.mem_closedSections_of_tendsto`: regularity at infinity.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (uniqueDiffOn_upperHalf isClosed_upperHalf)

theorem invert_ne_zero {z : ℂ} (hz : z ≠ 0) : invert z ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 one_ne_zero) hz

theorem invert_invert {z : ℂ} (hz : z ≠ 0) : invert (invert z) = z := by
  rw [invert, invert]
  field_simp

theorem norm_invert (z : ℂ) : ‖invert z‖ = ‖z‖⁻¹ := by
  rw [invert, norm_div, norm_neg, norm_one, one_div]

theorem invert_mem_upperHalf {z : ℂ} (hz : z ∈ upperHalf) : invert z ∈ upperHalf := by
  have h : (0 : ℝ) ≤ z.im := hz
  show 0 ≤ (invert z).im
  rw [invert, neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg h (Complex.normSq_nonneg z)

theorem invert_ofReal (s : ℝ) : invert s = ((-1 / s : ℝ) : ℂ) := by
  simp [invert]

/-- The derivative of the inversion. -/
theorem hasFDerivAt_invert {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt invert ((z ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
  have h := ((hasDerivAt_inv hz).neg.hasFDerivAt).restrictScalars ℝ
  have e : (-(fun w : ℂ => w⁻¹)) = invert := funext fun w => by simp [invert, neg_div]
  rw [← e]
  refine h.congr_fderiv ?_
  ext
  simp [mul_comm]

theorem contDiffAt_invert {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ invert z := by
  have h : ContDiffAt ℂ ∞ (fun w : ℂ => -1 / w) z := contDiffAt_const.div contDiffAt_id hz
  exact h.restrict_scalars ℝ

section Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map that is smooth off the origin, in the inverted coordinate. -/
theorem contDiffOn_comp_invert {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f upperHalf) :
    ContDiffOn ℝ ∞ (fun z => f (invert z)) (upperHalf \ {0}) :=
  hf.comp (fun _ hz => (contDiffAt_invert hz.2).contDiffWithinAt) fun _ hz =>
    invert_mem_upperHalf hz.1

/-- The derivative in the inverted coordinate. -/
theorem fderivWithin_comp_invert {f : ℂ → F} {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0)
    (hf : DifferentiableWithinAt ℝ f upperHalf (invert z)) (v : ℂ) :
    fderivWithin ℝ (fun z => f (invert z)) upperHalf z v =
      fderivWithin ℝ f upperHalf (invert z) ((z ^ 2)⁻¹ * v) := by
  have h : fderivWithin ℝ (fun z => f (invert z)) upperHalf z = _ :=
    (hf.hasFDerivWithinAt.comp z (hasFDerivAt_invert h0).hasFDerivWithinAt
      fun w hw => invert_mem_upperHalf hw).fderivWithin (uniqueDiffOn_upperHalf z hz)
  rw [h]
  simp

/-- Near a point other than the origin two maps that agree there have the same derivative. -/
theorem fderivWithin_congr_of_ne {f g : ℂ → F} (h : ∀ z ∈ upperHalf, z ≠ 0 → g z = f z) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    fderivWithin ℝ g upperHalf z = fderivWithin ℝ f upperHalf z := by
  refine Filter.EventuallyEq.fderivWithin_eq ?_ (h z hz h0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)]
    with w hw hw0
  exact h w hw hw0

end Real

/-- A map that is continuous on the half plane is bounded if it is so near infinity, by a continuous
map in the inverted coordinate. -/
theorem exists_norm_le_of_closed {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
    {f : ℂ → F} {g : ℂ → F'} (hf : ContinuousOn f upperHalf) (hg : ContinuousOn g upperHalf)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → ‖f (invert z)‖ ≤ ‖g z‖) :
    ∃ C : ℝ, ∀ z ∈ upperHalf, ‖f z‖ ≤ C := by
  have hk : IsCompact (upperHalf ∩ Metric.closedBall 0 1) :=
    (isCompact_closedBall _ _).inter_left isClosed_upperHalf
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hf.mono inter_subset_left)
  obtain ⟨C', hC'⟩ := hk.exists_bound_of_continuousOn (hg.mono inter_subset_left)
  refine ⟨max C C', fun z hz => ?_⟩
  rcases le_total ‖z‖ 1 with h1 | h1
  · exact (hC z ⟨hz, mem_closedBall_zero_iff.2 h1⟩).trans (le_max_left _ _)
  · have h0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    have h2 := h _ (invert_mem_upperHalf hz) (invert_ne_zero h0)
    rw [invert_invert h0] at h2
    exact (h2.trans (hC' (invert z) ⟨invert_mem_upperHalf hz, mem_closedBall_zero_iff.2 (by
      rw [norm_invert]
      exact inv_le_one_of_one_le₀ h1)⟩)).trans (le_max_right _ _)

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem norm_invertForm (f : ℂ → F) (z : ℂ) : ‖invertForm f z‖ = (‖z‖ ^ 2)⁻¹ * ‖f (invert z)‖ := by
  rw [invertForm, norm_smul, norm_inv, norm_pow, RCLike.norm_conj]

/-- Forms that are continuous over the closed disc decay at infinity with the square of the
distance. -/
theorem exists_norm_le_of_form {f g : ℂ → F} (hf : ContinuousOn f upperHalf)
    (hg : ContinuousOn g upperHalf) (h : ∀ z ∈ upperHalf, z ≠ 0 → g z = invertForm f z) :
    ∃ C : ℝ, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖f z‖ ≤ C := by
  have hc : ContinuousOn (fun z => ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • f z) upperHalf :=
    ContinuousOn.smul (by fun_prop) hf
  have hc' : ContinuousOn (fun z => ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • g z) upperHalf :=
    ContinuousOn.smul (by fun_prop) hg
  have key (z : ℂ) (e : F) : ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • e‖ = (1 + ‖z‖ ^ 2) * ‖e‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨C, hC⟩ := exists_norm_le_of_closed (f := fun z => ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • f z‖)
    (g := fun z => ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • g z‖) hc.norm hc'.norm fun z hz h0 => by
      have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
      simp only [key]
      rw [h z hz h0, norm_invertForm, norm_invert]
      refine le_of_eq (congrArg norm ?_)
      field_simp
      ring
  refine ⟨C, fun z hz => ?_⟩
  have h1 : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by positivity
  simpa only [key, norm_mul, norm_norm, Real.norm_of_nonneg h1] using hC z hz

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- In the inverted coordinate a smooth form is smooth off the origin. -/
theorem contDiffWithinAt_invertForm {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f upperHalf) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) : ContDiffWithinAt ℝ ∞ (invertForm f) upperHalf z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ((starRingEnd ℂ) z ^ 2)⁻¹) z :=
    (Complex.conjCLE.contDiff.contDiffAt.pow 2).inv
      (pow_ne_zero 2 ((map_ne_zero (starRingEnd ℂ)).2 h0))
  exact h1.contDiffWithinAt.smul ((hf _ (invert_mem_upperHalf hz)).comp z
    (contDiffAt_invert h0).contDiffWithinAt fun w hw => invert_mem_upperHalf hw)

/-- Forms that vanish far out are smooth at infinity. -/
theorem exists_invertForm_of_far {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f upperHalf) {R : ℝ}
    (h : ∀ z ∈ upperHalf, R ≤ ‖z‖ → f z = 0) :
    ∃ g, ContDiffOn ℝ ∞ g upperHalf ∧ ∀ z ∈ upperHalf, z ≠ 0 → g z = invertForm f z := by
  refine ⟨invertForm f, fun z hz => ?_, fun _ _ _ => rfl⟩
  by_cases h0 : z = 0
  · subst h0
    have h1 : ∀ w ∈ upperHalf, ‖w‖ < (max R 1)⁻¹ → invertForm f w = 0 := fun w hw hwR => by
      by_cases hw0 : w = 0
      · simp [invertForm, hw0]
      · rw [invertForm, h _ (invert_mem_upperHalf hw), smul_zero]
        rw [norm_invert]
        exact (le_max_left R 1).trans ((lt_inv_comm₀ (norm_pos_iff.2 hw0) (by positivity)).1 hwR).le
    refine (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      (h1 0 hz (by rw [norm_zero]; positivity))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (ε := (max R 1)⁻¹) (by positivity))] with w hw hw'
    exact h1 w hw (mem_ball_zero_iff.1 hw')
  · exact contDiffWithinAt_invertForm hf hz h0

end Complex

variable {B : ℂ → Vec →L[ℝ] Vec} {ξ f : ℂ → Vec} {z : ℂ}

/-- The values of a Cauchy-Riemann operator on the half plane. -/
theorem dbarOperator_apply (B : ℂ → Vec →L[ℝ] Vec) (ξ : ℂ → Vec) (hz : z ∈ upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z = fderivWithin ℝ ξ upperHalf z 1 +
      Complex.I • fderivWithin ℝ ξ upperHalf z Complex.I + B z (ξ z) :=
  if_pos (puncturedHalf_elim0 ▸ hz)

/-- The type `(0, 1)` of the values. -/
theorem apply_mul_add_smul (A : ℂ →L[ℝ] Vec) (c : ℂ) : A (c * 1) + Complex.I • A (c * Complex.I) =
    (starRingEnd ℂ) c • (A 1 + Complex.I • A Complex.I) := by
  have h (w : ℂ) : A w = w.re • A 1 + w.im • A Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [map_add, ← map_smul, ← map_smul]
    simp
  rw [h (c * 1), h (c * Complex.I)]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, mul_one, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub, Complex.mul_im, add_zero]
  apply Complex.ext <;> simp <;> ring

/-- A Cauchy-Riemann operator in the inverted coordinate. -/
theorem invertForm_dbarOperator (hz : z ∈ upperHalf) (h0 : z ≠ 0)
    (hξ : DifferentiableWithinAt ℝ ξ upperHalf (invert z)) :
    invertForm (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ) z =
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (invertForm B) (fun z => ξ (invert z)) z := by
  rw [invertForm, dbarOperator_apply _ _ (invert_mem_upperHalf hz), dbarOperator_apply _ _ hz,
    fderivWithin_comp_invert hz h0 hξ, fderivWithin_comp_invert hz h0 hξ, apply_mul_add_smul,
    smul_add, map_inv₀, map_pow]
  rfl

/-- **The operators** carry sections to forms. -/
theorem dbarOperator_mem_closedTargets (hB : B ∈ closedPotentials) (hξ : ξ ∈ closedSections) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ ∈ closedTargets := by
  have key {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec} (hB : ContDiffOn ℝ ∞ B upperHalf)
      (hξ : ContDiffOn ℝ ∞ ξ upperHalf) :
      ContDiffOn ℝ ∞ (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ) upperHalf := by
    have h := hξ.fderivWithin uniqueDiffOn_upperHalf (m := ∞) (by simp)
    exact (((h.clm_apply contDiffOn_const).add ((h.clm_apply contDiffOn_const).const_smul _)).add
      (hB.clm_apply hξ)).congr fun z hz => dbarOperator_apply _ _ hz
  obtain ⟨hB, b, hb, hbB⟩ := hB
  obtain ⟨-, hs, -, g, hg, -, hgξ⟩ := hξ
  refine ⟨fun z hz => if_neg (by rwa [puncturedHalf_elim0]), key hB hs, _, key hb hg,
    fun z hz h0 => ?_⟩
  rw [invertForm_dbarOperator hz h0
      ((hs _ (invert_mem_upperHalf hz)).differentiableWithinAt (by simp)),
    dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz, fderivWithin_congr_of_ne hgξ hz h0,
    hgξ z hz h0, hbB z hz h0]

/-- The sections over the closed disc. -/
def closedSectionSpace : Submodule ℝ (ℂ → Vec) where
  carrier := closedSections
  zero_mem' := ⟨fun _ _ => rfl, contDiffOn_const, fun _ _ => rfl, 0, contDiffOn_const, fun _ => rfl,
    fun _ _ _ => rfl⟩
  add_mem' := by
    rintro ξ η ⟨h0, hs, hr, g, hg, hgr, hgξ⟩ ⟨h0', hs', hr', g', hg', hgr', hgη⟩
    exact ⟨fun z hz => by rw [Pi.add_apply, h0 z hz, h0' z hz, add_zero], hs.add hs',
      fun s i => by simp [hr, hr'], g + g', hg.add hg', fun i => by simp [hgr, hgr'],
      fun z hz h => by rw [Pi.add_apply, Pi.add_apply, hgξ z hz h, hgη z hz h]⟩
  smul_mem' := by
    rintro c ξ ⟨h0, hs, hr, g, hg, hgr, hgξ⟩
    exact ⟨fun z hz => by rw [Pi.smul_apply, h0 z hz, smul_zero], hs.const_smul c,
      fun s i => by simp [hr], c • g, hg.const_smul c, fun i => by simp [hgr],
      fun z hz h => by rw [Pi.smul_apply, Pi.smul_apply, hgξ z hz h]⟩

/-- The forms over the closed disc. -/
def closedTargetSpace : Submodule ℝ (ℂ → Vec) where
  carrier := closedTargets
  zero_mem' := ⟨fun _ _ => rfl, contDiffOn_const, 0, contDiffOn_const,
    fun _ _ _ => by simp [invertForm]⟩
  add_mem' := by
    rintro f f' ⟨h0, hs, g, hg, hgf⟩ ⟨h0', hs', g', hg', hgf'⟩
    exact ⟨fun z hz => by rw [Pi.add_apply, h0 z hz, h0' z hz, add_zero], hs.add hs', g + g',
      hg.add hg', fun z hz h => by
        rw [Pi.add_apply, hgf z hz h, hgf' z hz h]
        simp [invertForm]⟩
  smul_mem' := by
    rintro c f ⟨h0, hs, g, hg, hgf⟩
    exact ⟨fun z hz => by rw [Pi.smul_apply, h0 z hz, smul_zero], hs.const_smul c, c • g,
      hg.const_smul c, fun z hz h => by
        rw [Pi.smul_apply, hgf z hz h, invertForm, invertForm, Pi.smul_apply, smul_comm]⟩

/-- Smooth terms of order zero that vanish far out. -/
theorem mem_closedPotentials_of_far (hB : ContDiffOn ℝ ∞ B upperHalf) {R : ℝ}
    (h : ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = 0) : B ∈ closedPotentials :=
  ⟨hB, exists_invertForm_of_far hB h⟩

/-- Smooth forms that vanish far out. -/
theorem mem_closedTargets_of_far (hf : ContDiffOn ℝ ∞ f upperHalf) (h0 : ∀ z ∉ upperHalf, f z = 0)
    {R : ℝ} (h : ∀ z ∈ upperHalf, R ≤ ‖z‖ → f z = 0) : f ∈ closedTargets :=
  ⟨h0, hf, exists_invertForm_of_far hf h⟩

/-- **Regularity at infinity.**  A solution of the equation with real boundary values that has a
limit at infinity is smooth there. -/
theorem mem_closedSections_of_tendsto (hB : B ∈ closedPotentials) (hf : f ∈ closedTargets)
    (h0 : ∀ z ∉ upperHalf, ξ z = 0) (hs : ContDiffOn ℝ ∞ ξ upperHalf)
    (hr : ∀ (s : ℝ) i, (ξ s i).im = 0) (he : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ = f) {a : Vec}
    (ha : Tendsto ξ (Bornology.cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 a)) : ξ ∈ closedSections := by
  classical
  obtain ⟨hBs, b, hb, hbB⟩ := hB
  obtain ⟨-, -, φ, hφ, hφf⟩ := hf
  set g : ℂ → Vec := Function.update (fun z => ξ (invert z)) 0 a with hg
  have hgne : ∀ z, z ≠ 0 → g z = ξ (invert z) := fun z hz => Function.update_of_ne hz _ _
  have hge {z : ℂ} (hz : z ≠ 0) : g =ᶠ[𝓝 z] fun z => ξ (invert z) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hgne w hw
  have hlim : Tendsto g (𝓝[upperHalf \ {0}] 0) (𝓝 a) := by
    have h1 : Tendsto invert (𝓝[upperHalf \ {0}] 0) (Bornology.cobounded ℂ ⊓ 𝓟 upperHalf) := by
      refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
      · simp only [norm_invert]
        exact (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero).mono_left
          (nhdsWithin_mono _ fun z hz => hz.2)
      · filter_upwards [self_mem_nhdsWithin] with z hz using invert_mem_upperHalf hz.1
    refine (ha.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hgne z hz.2).symm
  have hsm {z : ℂ} (hz : z ∈ upperHalf) (h : z ≠ 0) : ContDiffWithinAt ℝ ∞ g upperHalf z :=
    (((hs _ (invert_mem_upperHalf hz)).comp z (contDiffAt_invert h).contDiffWithinAt
      fun w hw => invert_mem_upperHalf hw).congr_of_eventuallyEq
        ((hge h).filter_mono nhdsWithin_le_nhds) (hgne z h))
  have hcont : ContinuousOn g upperHalf := fun z hz => by
    by_cases h : z = 0
    · subst h
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hg, Function.update_self]
      exact hlim
    · exact (hsm hz h).continuousWithinAt
  have hreal : ∀ s : ℝ, ∀ i, (g s i).im = 0 := by
    have h1 : ∀ s : ℝ, s ≠ 0 → ∀ i, (g s i).im = 0 := fun s hs i => by
      rw [hgne _ (Complex.ofReal_ne_zero.2 hs), invert_ofReal]
      exact hr _ i
    intro s i
    by_cases h : s = 0
    · subst h
      have h2 : Tendsto (fun s : ℝ => (g s i).im) (𝓝[≠] 0) (𝓝 (a i).im) := by
        refine (Complex.continuous_im.tendsto _).comp (((continuous_apply i).tendsto _).comp
          (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)))
        · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact ⟨le_of_eq (Complex.ofReal_im s).symm, Complex.ofReal_ne_zero.2 hs⟩
      have h3 : Tendsto (fun s : ℝ => (g s i).im) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs using (h1 s hs i).symm)
      rw [hg, Complex.ofReal_zero, Function.update_self]
      exact tendsto_nhds_unique h2 h3
    · exact h1 s h i
  have hin : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ g z ∧
      fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I + b z (g z) = φ z := fun z hz => by
    have h1 : z ≠ 0 := fun h => by simp [h] at hz
    have h2 : z ∈ upperHalf := hz.le
    have h3 : upperHalf ∈ 𝓝 z := by
      rw [← mem_interior_iff_mem_nhds, ScaledHalfPlane.interior_upperHalf]
      exact hz
    refine ⟨(hsm h2 h1).contDiffAt h3, ?_⟩
    have h4 := invertForm_dbarOperator (B := B) h2 h1
      ((hs _ (invert_mem_upperHalf h2)).differentiableWithinAt (by simp))
    rw [he, ← hφf z h2 h1, dbarOperator_apply _ _ h2, ← hbB z h2 h1, ← hgne z h1,
      ← fderivWithin_congr_of_ne (fun z _ hz => hgne z hz) h2 h1, fderivWithin_of_mem_nhds h3] at h4
    exact h4.symm
  refine ⟨h0, hs, hr, g, fun z hz => ?_, fun i => by simpa using hreal 0 i, fun z _ h => hgne z h⟩
  by_cases h : z = 0
  · subst h
    have h5 := ScaledHalfPlane.contDiffWithinAt_of_real (X := ∅) (B := b) (f := φ) (v := g)
      (by simpa using hb) (by simpa using hφ) (by simpa using hcont) (fun s _ => hreal s) hin
      (s := 0) (by simp)
    simpa using h5
  · exact hsm hz h

end KnotContact

end
