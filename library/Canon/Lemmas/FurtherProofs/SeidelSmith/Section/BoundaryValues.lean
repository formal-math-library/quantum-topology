/-
Holomorphic functions determined by their values on the boundary.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Boundary values of holomorphic functions

A holomorphic function on the disc that is real on the circle is constant; one on a strip that is
real on the edges and tends to zero at the ends is zero.  A holomorphic function that vanishes on an
open part of the boundary is zero.

## Main results

* `SeidelSmith.exists_eqOn_const_of_im_eq_zero`, `SeidelSmith.eq_zero_of_im_eq_zero_on_edges`:
  functions that are real on the boundary.
* `SeidelSmith.eq_zero_of_eq_zero_on_arc`, `SeidelSmith.exists_eventually_eq_zero_of_edge`:
  functions that vanish on a part of the boundary.
* `SeidelSmith.forall_of_eventually`: unique continuation.
-/

open Set Metric Filter
open scoped Topology

namespace SeidelSmith

/-! ### Real functions -/

/-- A holomorphic function on a convex open set that takes real values is constant. -/
theorem eq_of_im_eq_zero {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (him : ∀ z ∈ U, (g z).im = 0) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) : g z = g w := by
  have hd : ∀ z ∈ U, fderiv ℂ g z = 0 := fun z hz => by
    have hz' := hg.differentiableAt (hU.mem_nhds hz)
    obtain ⟨h1, h2⟩ := differentiableAt_complex_iff_differentiableAt_real.1 hz'
    have h3 : ∀ v, (fderiv ℝ g z v).im = 0 := fun v => by
      have h4 := (Complex.imCLM.hasFDerivAt.comp z h1.hasFDerivAt).fderiv
      have h5 : Complex.imCLM ∘ g =ᶠ[𝓝 z] fun _ => 0 := eventually_of_mem (hU.mem_nhds hz) him
      have h6 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h4.symm.trans h5.fderiv_eq)
      simpa using h6
    have h4 : fderiv ℝ g z 1 = 0 := by
      refine Complex.ext ?_ (h3 1)
      have := h3 Complex.I
      rw [h2] at this
      simpa using this
    ext
    rw [hz'.fderiv_restrictScalars ℝ] at h4
    simpa using h4
  exact hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hg
    (fun w hw => by rw [fderivWithin_of_isOpen hU hw, hd w hw]) hz hw

/-- A function that is continuous on the closed unit disc, holomorphic inside and real on the circle
is constant. -/
theorem exists_eqOn_const_of_im_eq_zero {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hr : ∀ z ∈ sphere (0 : ℂ) 1, (g z).im = 0) : ∀ z ∈ closedBall (0 : ℂ) 1, g z = g 0 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hle : ∀ c : ℂ, c.re = 0 → ∀ z ∈ closedBall (0 : ℂ) 1, (c * g z).re ≤ 0 := by
    intro c hc z hz
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => Complex.exp (c * g z))
      isBounded_ball ⟨((differentiableOn_const c).mul hg.1).cexp,
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hg.2))⟩ (C := 1)
      (fun w hw => ?_) (by rwa [hcl])
    · rwa [Complex.norm_exp, Real.exp_le_one_iff] at h
    · rw [frontier_ball _ one_ne_zero] at hw
      simp [Complex.norm_exp, hc, hr w hw]
  have him : ∀ z ∈ closedBall (0 : ℂ) 1, (g z).im = 0 := fun z hz => by
    have h1 := hle Complex.I (by simp) z hz
    have h2 := hle (-Complex.I) (by simp) z hz
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2
    linarith
  have hconst : EqOn g (fun _ => g 0) (ball 0 1) := fun z hz =>
    eq_of_im_eq_zero isOpen_ball (convex_ball 0 1) hg.1
      (fun w hw => him w (ball_subset_closedBall hw)) hz (mem_ball_self one_pos)
  have h := hconst.of_subset_closure hg.2 continuousOn_const subset_closure subset_rfl
  rwa [hcl] at h

/-- A function that is continuous on the closed strip, holomorphic inside, real on the edges and
tends to zero at the ends is zero. -/
theorem eq_zero_of_im_eq_zero_on_edges {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo 0 1))
    (hr : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (g z).im = 0)
    (hlim : Tendsto g (comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 1)) (𝓝 0)) :
    ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → g z = 0 := by
  have hcl : closure (Complex.re ⁻¹' Ioo (0 : ℝ) 1) = Complex.re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hle : ∀ c : ℂ, c.re = 0 → ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (c * g z).re ≤ 0 := by
    intro c hc z hz
    have hedge : ∀ w : ℂ, w.re = 0 ∨ w.re = 1 → ‖Complex.exp (c * g w)‖ ≤ 1 := fun w hw => by
      simp [Complex.norm_exp, hc, hr w hw]
    have h := PhragmenLindelof.vertical_strip (f := fun z => Complex.exp (c * g z)) (C := 1)
      ⟨((differentiableOn_const c).mul hg.1).cexp,
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hg.2))⟩
      ⟨0, by positivity, 0, ?_⟩ (fun w hw => hedge w (.inl hw)) (fun w hw => hedge w (.inr hw))
      hz.1 hz.2
    · rwa [Complex.norm_exp, Real.exp_le_one_iff] at h
    · have h1 := (Complex.continuous_exp.tendsto _).comp (hlim.const_mul c)
      simpa using h1.isBigO_one ℝ
  have him : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (g z).im = 0 := fun z hz => by
    have h1 := hle Complex.I (by simp) z hz
    have h2 := hle (-Complex.I) (by simp) z hz
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2
    linarith
  have h0 : EqOn g (fun _ => 0) (Complex.re ⁻¹' Ioo 0 1) := fun z hz => by
    have hU : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage Complex.continuous_re
    have hc : Convex ℝ (Complex.re ⁻¹' Ioo (0 : ℝ) 1) :=
      (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm
    have h1 : Tendsto (fun t : ℝ => g (⟨z.re, t⟩ : ℂ)) atTop (𝓝 0) := by
      refine hlim.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_abs_atTop_atTop,
        tendsto_principal.2 (Eventually.of_forall fun t => hz)⟩)
    refine tendsto_nhds_unique ?_ h1
    refine tendsto_const_nhds.congr fun t => ?_
    exact eq_of_im_eq_zero hU hc hg.1 (fun w hw => him w (Ioo_subset_Icc_self hw)) hz hz
  have h := h0.of_subset_closure hg.2 continuousOn_const subset_closure subset_rfl
  rw [hcl] at h
  exact fun z hz => h hz

/-! ### Functions that vanish on a part of the boundary -/

/-- A holomorphic function vanishes at a point where a second function is larger than one in
absolute value, if on the boundary the first vanishes wherever the second is larger than one. -/
theorem eq_zero_of_weight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set ℂ}
    (hU : Bornology.IsBounded U) {g : ℂ → V} {e : ℂ → ℂ} (hg : DiffContOnCl ℂ g U)
    (he : DiffContOnCl ℂ e U) (hfr : ∀ w ∈ frontier U, g w = 0 ∨ ‖e w‖ ≤ 1) {z : ℂ} (hz : z ∈ U)
    (hez : 1 < ‖e z‖) : g z = 0 := by
  obtain ⟨M, hM⟩ := ((hU.isCompact_closure).image_of_continuousOn hg.2).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_image_of_mem g (subset_closure hz)))
  have key : ∀ k : ℕ, ‖g z‖ ≤ M * (‖e z‖⁻¹) ^ k := fun k => by
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => e w ^ k • g w) hU
      ⟨(he.1.pow k).smul hg.1, (he.2.pow k).smul hg.2⟩ (C := M) (fun w hw => ?_)
      (subset_closure hz)
    · rw [norm_smul, norm_pow] at h
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h
    · rw [norm_smul, norm_pow]
      rcases hfr w hw with h | h
      · simpa [h] using hM0
      · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)).trans
          (hM _ (mem_image_of_mem g (frontier_subset_closure hw)))
  have hlim : Tendsto (fun k : ℕ => M * (‖e z‖⁻¹) ^ k) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hez)).const_mul M
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim key)

/-- A function that is holomorphic on the part of the unit disc to the right of a vertical line,
continuous on its closure and zero on the circle is zero. -/
theorem eq_zero_of_eq_zero_on_arc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : ℂ → V}
    {c : ℝ} (hg : DiffContOnCl ℂ g (ball 0 1 ∩ {z | c < z.re}))
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, c ≤ z.re → g z = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, c < z.re → g z = 0 := by
  intro z hz hcz
  set U : Set ℂ := ball 0 1 ∩ {z | c < z.re} with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hcl : closure U ⊆ closedBall 0 1 ∩ {z | c ≤ z.re} :=
    closure_minimal
      (inter_subset_inter ball_subset_closedBall fun w hw => (show c < w.re from hw).le)
      (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re))
  have hd : Differentiable ℂ fun w : ℂ => Complex.exp (w - ((c + z.re) / 2 : ℝ)) :=
    (differentiable_id.sub_const _).cexp
  refine eq_zero_of_weight (isBounded_ball.subset inter_subset_left) hg hd.diffContOnCl
    (fun w hw => ?_) (z := z) ⟨hz, hcz⟩ ?_
  · have hwc := hcl (frontier_subset_closure hw)
    have hwU : w ∉ U := fun h => hw.2 (hUo.interior_eq.symm ▸ h)
    by_cases hw1 : ‖w‖ = 1
    · exact .inl (h0 w (by simpa using hw1) hwc.2)
    · have hwb : w ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hwc.1) hw1)
      have hwr : w.re = c := le_antisymm (not_lt.1 fun h => hwU ⟨hwb, h⟩) hwc.2
      right
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, Complex.ofReal_re, hwr]
      linarith
  · rw [Complex.norm_exp, Real.one_lt_exp_iff, Complex.sub_re, Complex.ofReal_re]
    linarith

/-- A function that is holomorphic on the left half of a small disc about a point of the line
`re z = 1`, continuous on the closure and zero on this line vanishes near some point. -/
theorem exists_eventually_eq_zero_of_edge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : ℂ → V} {z₀ : ℂ} (hz₀ : z₀.re = 1) {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ g (ball z₀ r ∩ {z | z.re < 1}))
    (hc : ContinuousOn g (ball z₀ r ∩ {z | z.re ≤ 1})) (h0 : ∀ z ∈ ball z₀ r, z.re = 1 → g z = 0) :
    ∃ z ∈ ball z₀ r, z.re < 1 ∧ ∀ᶠ w in 𝓝 z, g w = 0 := by
  set ρ : ℝ := √(1 + r ^ 2 / 4) with hρ
  have hρ2 : ρ ^ 2 = 1 + r ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hρ1 : 1 < ρ := by
    rw [hρ, Real.lt_sqrt zero_le_one]
    nlinarith
  set U : Set ℂ := ball (z₀ + 1) ρ ∩ {z | z.re < 1} with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hcl : closure U ⊆ closedBall (z₀ + 1) ρ ∩ {z | z.re ≤ 1} :=
    closure_minimal
      (inter_subset_inter ball_subset_closedBall fun w hw => (show w.re < 1 from hw).le)
      (isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const))
  have hball : ∀ w ∈ closedBall (z₀ + 1) ρ ∩ {z | z.re ≤ 1}, w ∈ ball z₀ r := fun w hw => by
    have h1 : ‖w - (z₀ + 1)‖ ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hw.1) 2
    have h2 : w.re ≤ 1 := hw.2
    rw [mem_ball_iff_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 ⊢
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im, hz₀] at h1 ⊢
    nlinarith
  have hne : ∀ w ∈ {z : ℂ | z.re ≤ 1}, w - (z₀ + 1) ≠ 0 := fun w hw h => by
    have h1 := congrArg Complex.re h
    have h2 : w.re ≤ 1 := hw
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, hz₀, Complex.zero_re] at h1
    linarith
  have key : ∀ z ∈ U, g z = 0 := by
    intro z hz
    refine eq_zero_of_weight (e := fun w => ρ / (w - (z₀ + 1)))
      (isBounded_ball.subset inter_subset_left)
      ⟨hd.mono fun w hw => ⟨hball w (hcl (subset_closure hw)), hw.2⟩,
        hc.mono fun w hw => ⟨hball w (hcl hw), (hcl hw).2⟩⟩
      ⟨(differentiableOn_const _).div (differentiableOn_id.sub_const _) fun w hw =>
          hne w (hcl (subset_closure hw)).2,
        continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun w hw =>
          hne w (hcl hw).2⟩ (fun w hw => ?_) hz ?_
    · have hwc := hcl (frontier_subset_closure hw)
      have hwU : w ∉ U := fun h => hw.2 (hUo.interior_eq.symm ▸ h)
      rcases (show w.re ≤ 1 from hwc.2).lt_or_eq with h | h
      · have h1 : ρ ≤ ‖w - (z₀ + 1)‖ := not_lt.1 fun h' => hwU ⟨mem_ball_iff_norm.2 h', h⟩
        right
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact div_le_one_of_le₀ h1 (norm_nonneg _)
      · exact .inl (h0 w (hball w hwc) h)
    · have h1 : ‖z - (z₀ + 1)‖ < ρ := mem_ball_iff_norm.1 hz.1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        one_lt_div (norm_pos_iff.2 (hne z (show z.re < 1 from hz.2).le))]
      exact h1
  have hmem : z₀ - ((ρ - 1) / 2 : ℝ) ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, show z₀ - ((ρ - 1) / 2 : ℝ) - (z₀ + 1) = ((-(ρ + 1) / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · rw [mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re, hz₀]
      linarith
  exact ⟨_, hball _ (hcl (subset_closure hmem)), hmem.2, eventually_of_mem (hUo.mem_nhds hmem) key⟩

/-- **Unique continuation.**  Let a property of the points of a connected open set be given, near
each point at which it accumulates, by the vanishing of a holomorphic function.  If it holds near
one point, it holds everywhere. -/
theorem forall_of_eventually {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {Ω : Set ℂ} (hΩ : IsPreconnected Ω) {P : ℂ → Prop}
    (hloc : ∀ z ∈ Ω, (∃ᶠ w in 𝓝 z, P w) → ∃ r > 0, ∃ g : ℂ → V, DifferentiableOn ℂ g (ball z r) ∧
      ∀ w ∈ ball z r, P w ↔ g w = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (h : ∀ᶠ w in 𝓝 z₀, P w) :
    ∀ z ∈ Ω, P z := by
  have hsub : Ω ⊆ {z | ∀ᶠ w in 𝓝 z, P w} := by
    refine hΩ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨z₀, hz₀, h⟩ ?_
    rintro z ⟨hz, hzΩ⟩
    obtain ⟨r, hr, g, hg, hgP⟩ := hloc z hzΩ
      ((mem_closure_iff_frequently.1 hz).mono fun v hv => hv.self_of_nhds)
    obtain ⟨v, hv, hvr⟩ := mem_closure_iff_nhds.1 hz _ (ball_mem_nhds z hr)
    have h0 := (hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z r).isPreconnected hv (by
        filter_upwards [hvr, isOpen_ball.mem_nhds hv] with w hw hwr using (hgP w hwr).1 hw)
    exact eventually_of_mem (ball_mem_nhds z hr) fun w hw => (hgP w hw).2 (h0 hw)
  exact fun z hz => (hsub hz).self_of_nhds

end SeidelSmith
