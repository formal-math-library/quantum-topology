import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.DiscValues
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Coordinates of strips

The coordinate of a holomorphic strip in a plane is a holomorphic function on the disc.  If its
boundary values far away lie on the two coordinate axes and the two diagonals, it is bounded.  If it
has values in a half-plane and on the edge of the half-plane over one half of the circle, it moves
along the edge in one direction only.

Here the boundary values lie on the line `x + y = 0` and on the union of the axes, shifted along the
diagonal near the origin, where it may be smoothed inside two of the quadrants.

## Main definitions

* `SymplecticKhovanov.cross`: the axes with the two quadrants near the origin.
* `SymplecticKhovanov.diagonalShift`: the shift.

## Main results

* `SymplecticKhovanov.norm_le_of_cross`: the bound.
* `SymplecticKhovanov.re_sub_im_le_of_cross`: the direction.
* `SymplecticKhovanov.eq_of_mem_cross`: the common points of the line and the shifted axes.
-/

open Set Metric Filter Topology

namespace SymplecticKhovanov

variable {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))

/-- Rays are not bounded. -/
theorem not_isBounded_ray (p : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ¬Bornology.IsBounded ((fun r : ℝ => p + r * v) '' Ici 0) := fun hb => by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hv' := norm_pos_iff.2 hv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_image_of_mem _ self_mem_Ici))
  have hr : 0 ≤ (C + ‖p‖ + 1) / ‖v‖ := by positivity
  have h1 := hC _ (mem_image_of_mem _ hr)
  have h2 := norm_sub_norm_le ((((C + ‖p‖ + 1) / ‖v‖ : ℝ) : ℂ) * v) (-p)
  rw [sub_neg_eq_add, add_comm _ p, norm_neg, norm_mul, Complex.norm_of_nonneg hr,
    div_mul_cancel₀ _ hv'.ne'] at h2
  linarith

include hc hd

/-- A holomorphic function on the disc that is not constant has no values in the closure of the set
of the points that can be joined to infinity off the values on the circle. -/
theorem notMem_closure_of_isPreconnected (hf : ¬∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c)
    {A : Set ℂ} (h : ∀ p ∈ A, ∃ U : Set ℂ, p ∈ U ∧ IsPreconnected U ∧ ¬Bornology.IsBounded U ∧
      ∀ z ∈ sphere (0 : ℂ) 1, f z ∉ U) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f z ∉ closure A := by
  intro hzA
  obtain ⟨_, ⟨w, hw, rfl⟩, hwA⟩ := mem_closure_iff.1 hzA _ (isOpen_image_ball hc hd hf)
    (mem_image_of_mem f hz)
  obtain ⟨U, hpU, hU, hu, hs⟩ := h _ hwA
  exact notMem_of_isPreconnected hc hd hf hU hu hs (ball_subset_closedBall hw) hpU

omit hc hd in
/-- The maximum principle for the real part. -/
theorem re_le_of_forall_frontier {U : Set ℂ} (hU : Bornology.IsBounded U) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g U) {C : ℝ} (h : ∀ z ∈ frontier U, (g z).re ≤ C) {z : ℂ}
    (hz : z ∈ closure U) : (g z).re ≤ C := by
  simpa [Complex.norm_exp] using Complex.norm_le_of_forall_mem_frontier_norm_le hU
    (f := fun z => Complex.exp (g z)) (C := Real.exp C)
    ⟨hg.1.cexp, hg.2.cexp⟩ (fun z hz => by simpa [Complex.norm_exp] using h z hz) hz

omit hc hd in
/-- A holomorphic function with real values has derivative zero. -/
theorem deriv_eq_zero_of_im_eq_zero {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, (f z).im = 0) {z : ℂ}
    (hz : z ∈ U) (hf : DifferentiableAt ℂ f z) : deriv f z = 0 := by
  have h1 := Complex.imCLM.hasFDerivAt.comp z (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h2 : HasFDerivAt (Complex.imCLM ∘ f) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const 0 z).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h)
  have h3 := DFunLike.congr_fun (h1.unique h2)
  exact Complex.ext (by simpa using h3 Complex.I) (by simpa using h3 1)

omit hd in
/-- **The bound.** Let a continuous function on the disc be holomorphic where its values are large.
If its large values on the circle lie on the axes and the diagonals, it has none, provided that one
value is small. -/
theorem norm_le_of_pow_four_real {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, ρ < ‖f z‖ → DifferentiableAt ℂ f z)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ρ < ‖f z‖ → (f z ^ 4).im = 0)
    (h0 : ∃ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ ρ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖f z‖ ≤ ρ := by
  obtain ⟨w, hw, hw'⟩ := h0
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  let U : Set ℂ := ball 0 1 ∩ {z | ρ < ‖f z‖}
  have hU : IsOpen U :=
    (hc.mono ball_subset_closedBall).norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hUc : closure U ⊆ closedBall 0 1 := hcl ▸ closure_mono inter_subset_left
  have hU' : ∀ z ∈ closure U, ρ ≤ ‖f z‖ := fun z hz => by
    have h : MapsTo (fun z => ‖f z‖) U (Ici ρ) := fun z hz => mem_Ici.2 (mem_ofPred.1 hz.2).le
    have h' := h.closure_of_continuousOn (hc.mono hUc).norm hz
    rwa [isClosed_Ici.closure_eq] at h'
  have h0' : ∀ z ∈ closure U, f z ^ 4 ≠ 0 := fun z hz =>
    pow_ne_zero 4 (norm_pos_iff.1 (hρ.trans_le (hU' z hz)))
  let g (z : ℂ) : ℂ := f z ^ 4 + (ρ ^ 8 : ℝ) / f z ^ 4
  have hgi (z : ℂ) : (g z).im = (f z ^ 4).im * (1 - ρ ^ 8 / ‖f z‖ ^ 8) := by
    rw [show ‖f z‖ ^ 8 = (‖f z‖ ^ 4) ^ 2 by ring, ← norm_pow, ← Complex.normSq_eq_norm_sq]
    simp only [g, Complex.add_im, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hg : DiffContOnCl ℂ g U := by
    refine ⟨fun z hz => ?_, ?_⟩
    · have h := (hd z hz.1 hz.2).pow 4
      exact (h.add ((differentiableAt_const _).div h
        (h0' z (subset_closure hz)))).differentiableWithinAt
    · have h := (hc.mono hUc).pow 4
      exact h.add (continuousOn_const.div h h0')
  have hgf : ∀ z ∈ frontier U, (g z).im = 0 := fun z hz => by
    rw [hgi]
    rcases (hU' z (frontier_subset_closure hz)).eq_or_lt with h | h
    · rw [← h, div_self (pow_pos hρ 8).ne', sub_self, mul_zero]
    · have h3 : ‖z‖ ≤ 1 := by simpa using hUc (frontier_subset_closure hz)
      have h5 : ‖z‖ = 1 := h3.eq_of_not_lt fun h5 =>
        (hU.frontier_eq ▸ hz).2 ⟨by simpa using h5, h⟩
      rw [hs z (by simpa using h5) h, zero_mul]
  have h1 : ∀ z ∈ U, (f z ^ 4).im = 0 := fun z hz => by
    have h3 := re_le_of_forall_frontier (g := fun z => Complex.I * g z) (C := 0)
      (isBounded_ball.subset inter_subset_left) (hg.const_smul Complex.I)
      (fun z hz => by simp [hgf z hz]) (subset_closure hz)
    have h4 := re_le_of_forall_frontier (g := fun z => -Complex.I * g z) (C := 0)
      (isBounded_ball.subset inter_subset_left) (hg.const_smul (-Complex.I))
      (fun z hz => by simp [hgf z hz]) (subset_closure hz)
    have h5 : (g z).im = 0 := by
      simp at h3 h4
      linarith
    refine (mul_eq_zero.1 ((hgi z).symm.trans h5)).resolve_right (sub_ne_zero.2 (ne_of_gt ?_))
    exact (div_lt_one (pow_pos (hρ.trans hz.2) 8)).2 (pow_lt_pow_left₀ hz.2 hρ.le (by norm_num))
  have h2 : ∀ z ∈ U, deriv f z = 0 := fun z hz => by
    have h3 := deriv_eq_zero_of_im_eq_zero hU h1 hz ((hd z hz.1 hz.2).pow 4)
    rw [((hd z hz.1 hz.2).hasDerivAt.fun_pow 4).deriv] at h3
    simpa [norm_pos_iff.1 (hρ.trans hz.2)] using h3
  have h3 : MapsTo f (ball 0 1) {p | ‖p‖ ≤ ρ} := by
    intro v hv
    by_contra hn
    replace hn : ρ < ‖f v‖ := not_le.1 hn
    have hA : IsOpen (ball 0 1 ∩ f ⁻¹' {f v}) := isOpen_iff.2 fun u hu => by
      obtain ⟨r, hr, h⟩ := isOpen_iff.1 hU u ⟨hu.1, hn.trans_eq (congrArg norm hu.2).symm⟩
      refine ⟨r, hr, fun t ht => ⟨(h ht).1, ?_⟩⟩
      exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u r).isPreconnected
        (fun z hz => (hd z (h hz).1 (h hz).2).differentiableWithinAt) (fun z hz => h2 z (h hz)) ht
        (mem_ball_self hr)).trans hu.2
    have hA' := (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hA
      ⟨v, hv, hv, rfl⟩ fun u hu => ⟨hu.2, ?_⟩
    · have h4 : EqOn f (fun _ => f v) (closedBall 0 1) :=
        EqOn.of_subset_closure (fun u hu => (hA' hu).2) hc continuousOn_const
          ball_subset_closedBall hcl.ge
      exact hn.not_ge ((congrArg norm (h4 hw)).symm.trans_le hw')
    · have h : MapsTo f (ball 0 1 ∩ f ⁻¹' {f v}) {f v} := fun z hz => hz.2
      have h' := h.closure_of_continuousOn (hc.mono (hcl ▸ closure_mono inter_subset_left)) hu.1
      rwa [closure_singleton] at h'
  have h4 := h3.closure_of_continuousOn (s := ball 0 1) (by rwa [hcl])
  rw [hcl, (isClosed_le continuous_norm continuous_const).closure_eq] at h4
  exact h4 hz

/-- A holomorphic function on the disc with imaginary values on the circle is constant. -/
theorem exists_eq_of_re_eq_zero (h : ∀ z ∈ sphere (0 : ℂ) 1, (f z).re = 0) :
    ∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c := by
  by_contra hf
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hg : DiffContOnCl ℂ f (ball 0 1) := ⟨hd, by rwa [hcl]⟩
  have h1 : f '' ball 0 1 ⊆ Complex.re ⁻¹' {0} := by
    rintro _ ⟨z, hz, rfl⟩
    refine le_antisymm (re_le_of_forall_frontier isBounded_ball hg (fun w hw => (h w ?_).le)
      (subset_closure hz)) (neg_nonpos.1 (re_le_of_forall_frontier (g := fun z => -f z)
        isBounded_ball hg.neg (fun w hw => ?_) (subset_closure hz)))
    · rwa [frontier_ball _ one_ne_zero] at hw
    · rw [frontier_ball _ one_ne_zero] at hw
      simp [h w hw]
  have h2 := interior_maximal h1 (isOpen_image_ball hc hd hf)
  rw [Complex.interior_preimage_re, interior_singleton] at h2
  exact h2 (mem_image_of_mem f (mem_ball_self one_pos))

/-- **The direction.** A holomorphic function on the disc with values in the left half-plane that
are imaginary over the right half of the circle goes up there, if it is not constant. -/
theorem im_le_im_of_re_nonpos (h : ∀ z ∈ sphere (0 : ℂ) 1, (f z).re ≤ 0)
    (h' : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (f z).re = 0) :
    (f (-Complex.I)).im ≤ (f Complex.I).im ∧ ((f (-Complex.I)).im = (f Complex.I).im →
      ∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  let r (z : ℂ) : ℂ := -starRingEnd ℂ z
  have hr : ∀ z, ‖r z‖ = ‖z‖ := fun z => by simp [r]
  have hr' : Continuous r := by fun_prop
  let g (z : ℂ) : ℂ := f z - starRingEnd ℂ (f (r z))
  have hgc : ContinuousOn g (closedBall 0 1) := hc.sub (Complex.continuous_conj.comp_continuousOn
    (hc.comp hr'.continuousOn fun z hz => by simpa [hr] using hz))
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz => by
    have h1 : DifferentiableAt ℂ f (-starRingEnd ℂ z) :=
      hd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz))
    have h2 : DifferentiableAt ℂ (fun w => f (-w)) (starRingEnd ℂ z) :=
      h1.comp _ differentiableAt_id.neg
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).sub
      (differentiableAt_conj_conj_iff.2 h2)).differentiableWithinAt
  have hi : ∀ z : ℂ, z.re = 0 → (g z).re = 0 := fun z hz => by
    have h1 : r z = z := Complex.ext (by simp [r, hz]) (by simp [r])
    simp [g, h1]
  have hg : ∀ z ∈ ball (0 : ℂ) 1, 0 < z.re → 0 ≤ (g z).re := by
    intro z hz hz'
    have hU : IsOpen (ball (0 : ℂ) 1 ∩ {z | 0 < z.re}) :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hUc : closure (ball (0 : ℂ) 1 ∩ {z | 0 < z.re}) ⊆ closedBall 0 1 :=
      hcl ▸ closure_mono inter_subset_left
    have h1 := re_le_of_forall_frontier (g := fun z => -g z)
      (isBounded_ball.subset inter_subset_left)
      (DiffContOnCl.neg ⟨hgd.mono inter_subset_left, hgc.mono hUc⟩) (C := 0) (fun w hw => ?_)
      (subset_closure (⟨hz, hz'⟩ : z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.re}))
    · simpa using h1
    · have h2 : 0 ≤ w.re := closure_minimal (t := Complex.re ⁻¹' Ici 0)
        (fun v hv => (show (0 : ℝ) < v.re from hv.2).le)
        (isClosed_Ici.preimage Complex.continuous_re) (frontier_subset_closure hw)
      have h3 : ‖w‖ ≤ 1 := by simpa using hUc (frontier_subset_closure hw)
      suffices 0 ≤ (g w).re by simpa using this
      rcases h2.eq_or_lt with h4 | h4
      · exact (hi w h4.symm).ge
      have h5 : ‖w‖ = 1 := h3.eq_of_not_lt fun h5 =>
        (hU.frontier_eq ▸ hw).2 ⟨by simpa using h5, h4⟩
      have h6 := h (r w) (by simpa [hr] using h5)
      have h7 := h' w (by simpa using h5) h2
      simpa [g, h7] using h6
  have hm : MonotoneOn (fun y : ℝ => (g (y * Complex.I)).im) (Icc (-1) 1) := by
    have hy : ∀ y : ℝ, ‖(y : ℂ) * Complex.I‖ = |y| := fun y => by simp
    have hD : ∀ y ∈ interior (Icc (-1 : ℝ) 1), ∃ d : ℂ, 0 ≤ d.re ∧
        HasDerivAt (fun y : ℝ => (g (y * Complex.I)).im) d.re y := fun y hy' => by
      rw [interior_Icc] at hy'
      have h1 : (y : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 := by simpa [hy] using abs_lt.2 hy'
      have h2 := (hgd.differentiableAt (isOpen_ball.mem_nhds h1)).hasDerivAt
      have h3 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I y :=
        (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).congr_deriv (by simp)
      have h4 : HasDerivAt (fun x : ℝ => (y : ℂ) * Complex.I + x) 1 0 :=
        Complex.ofRealCLM.hasDerivAt.const_add _
      have h5 : HasDerivAt g (deriv g (y * Complex.I)) (y * Complex.I + (0 : ℝ)) := by
        simpa using h2
      have h6 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (h2.scomp y h3)
      have h7 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (HasDerivAt.scomp (h := fun x : ℝ => (y : ℂ) * Complex.I + x) 0 h5 h4)
      refine ⟨deriv g (y * Complex.I), ?_, h6.congr_deriv (by simp)⟩
      rw [one_smul] at h7
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h7).mono_left (nhdsGT_le_nhdsNE 0)) ?_
      have h8 : ∀ᶠ x : ℝ in 𝓝[>] 0, (y : ℂ) * Complex.I + x ∈ ball (0 : ℂ) 1 :=
        (h4.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa using h1))).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [h8, self_mem_nhdsWithin] with x hx hx0
      have h9 := hg _ hx (by simpa using hx0)
      have h10 := hi (y * Complex.I) (by simp)
      simpa [slope_def_field, h10] using div_nonneg h9 (le_of_lt hx0)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Complex.continuous_im.comp_continuousOn
      (hgc.comp (by fun_prop) fun y hy' => by simpa [hy] using abs_le.2 hy'))
      (fun y hy' => ?_) fun y hy' => ?_
    · obtain ⟨d, -, h1⟩ := hD y hy'
      exact h1.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h0, h1⟩ := hD y hy'
      exact h1.deriv ▸ h0
  have h1 : (g (((1 : ℝ) : ℂ) * Complex.I)).im = 2 * (f Complex.I).im := by
    simp [g, r, two_mul]
  have h2 : (g (((-1 : ℝ) : ℂ) * Complex.I)).im = 2 * (f (-Complex.I)).im := by
    simp [g, r, two_mul]
  have h3 := hm (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) (by norm_num)
  refine ⟨by linarith, fun h4 => exists_eq_of_re_eq_zero hc hd fun z hz => ?_⟩
  have h5 : EqOn g (fun _ => g 0) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1)
      (AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hgd.analyticOnNhd isOpen_ball)
        analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self one_pos) ?_) hgc continuousOn_const ball_subset_closedBall hcl.ge
    have h6 : ∀ t ∈ Icc (-1 : ℝ) 1, (g (t * Complex.I)).im = 2 * (f Complex.I).im := fun t ht =>
      le_antisymm (h1 ▸ hm ht (right_mem_Icc.2 (by norm_num)) ht.2)
        (h4 ▸ h2 ▸ hm (left_mem_Icc.2 (by norm_num)) ht ht.1)
    have h7 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
        nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t ht using by simpa using ne_of_gt ht⟩
    refine h7.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h8 := h6 0 (by norm_num)
    have h9 := h6 t ⟨by linarith [ht.1], ht.2.le⟩
    simp only [Complex.ofReal_zero, zero_mul] at h8
    exact Complex.ext ((hi _ (by simp)).trans (hi 0 rfl).symm) (h9.trans h8.symm)
  rcases le_total 0 z.re with h6 | h6
  · exact h' z hz h6
  · have h7 := congrArg Complex.re (h5 (sphere_subset_closedBall hz))
    have h8 := h' (r z) (by simpa [hr] using hz) (by simpa [r] using h6)
    have h9 := hi 0 rfl
    simp only [g, Complex.sub_re, Complex.conj_re, h8] at h7 h9
    simpa using h7.trans h9

/-- A holomorphic function on the disc with values on the line `x + y = 0` over the right half of
the circle, and on the curve `x + y = φ |x - y|` or below the line over the left half, is below the
line. -/
theorem re_add_im_nonpos {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ici 0))
    (hα : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (f z).re + (f z).im = 0)
    (hβ : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → 0 < (f z).re + (f z).im →
      (f z).re + (f z).im = φ |(f z).re - (f z).im|) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (f z).re + (f z).im ≤ 0 := by
  by_cases hf : ∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c
  · obtain ⟨c, h⟩ := hf
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    rw [h z hz, ← h 1 (sphere_subset_closedBall h1)]
    exact (hα 1 h1 (by simp)).le
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, 0 < (f z).re + (f z).im →
      (f z).re + (f z).im = φ |(f z).re - (f z).im| := fun z hz h => by
    rcases le_total z.re 0 with h' | h'
    · exact hβ z hz h' h
    · exact absurd (hα z hz h') h.ne'
  have hray (p : ℂ) (a b : ℝ) (hv : a ≠ 0) (h : ∀ r : ℝ, 0 ≤ r → 0 < p.re + p.im + r * (a + b) ∧
      p.re + p.im + r * (a + b) ≠ φ |p.re - p.im + r * (a - b)|) :
      ∃ U : Set ℂ, p ∈ U ∧ IsPreconnected U ∧ ¬Bornology.IsBounded U ∧
        ∀ z ∈ sphere (0 : ℂ) 1, f z ∉ U := by
    refine ⟨(fun r : ℝ => p + r * (⟨a, b⟩ : ℂ)) '' Ici 0, ⟨0, self_mem_Ici, by simp⟩,
      isPreconnected_Ici.image _ (by fun_prop),
      not_isBounded_ray p fun h => hv (congrArg Complex.re h), ?_⟩
    rintro u hu ⟨r, hr, hu'⟩
    have h1 : (f u).re = p.re + r * a := by simp [← hu']
    have h2 : (f u).im = p.im + r * b := by simp [← hu']
    have h3 : (f u).re + (f u).im = p.re + p.im + r * (a + b) := by rw [h1, h2]; ring
    have h4 : (f u).re - (f u).im = p.re - p.im + r * (a - b) := by rw [h1, h2]; ring
    exact (h r hr).2 (h3 ▸ h4 ▸ hs u hu (h3 ▸ (h r hr).1))
  have h1 : MapsTo f (ball 0 1) {p | p.re + p.im ≤ 0} := by
    intro v hv
    by_contra hn
    replace hn : 0 < (f v).re + (f v).im := not_le.1 hn
    refine notMem_closure_of_isPreconnected hc hd hf
      (A := {p | 0 < p.re + p.im ∧ p.re + p.im ≠ φ |p.re - p.im|}) (fun p ⟨hp, hp'⟩ => ?_) hv ?_
    · rcases hp'.lt_or_gt with h | h
      · rcases le_total 0 (p.re - p.im) with h' | h'
        · refine hray p 1 (-1) one_ne_zero fun r hr => ⟨by simpa using hp, ne_of_lt ?_⟩
          rw [abs_of_nonneg h'] at h
          rw [abs_of_nonneg (by linarith)]
          have h1 := hφ (a := p.re - p.im) (b := p.re - p.im + r * (1 - -1)) h'
            (mem_Ici.2 (by linarith)) (by linarith)
          linarith
        · refine hray p (-1) 1 (by norm_num) fun r hr => ⟨by simpa using hp, ne_of_lt ?_⟩
          rw [abs_of_nonpos h'] at h
          rw [abs_of_nonpos (by linarith)]
          have h1 := hφ (a := -(p.re - p.im)) (b := -(p.re - p.im + r * (-1 - 1)))
            (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) (by linarith)
          linarith
      · refine hray p 1 1 one_ne_zero fun r hr => ⟨by linarith, ne_of_gt ?_⟩
        rw [sub_self, mul_zero, add_zero]
        linarith
    · by_cases h : (f v).re + (f v).im = φ |(f v).re - (f v).im|
      · have h1 : Tendsto (fun ε : ℝ => f v + ε * (⟨1, 1⟩ : ℂ)) (𝓝[>] 0) (𝓝 (f v)) :=
          (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto h1 ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have h2 : (f v + ε * (⟨1, 1⟩ : ℂ)).re = (f v).re + ε := by simp
        have h3 : (f v + ε * (⟨1, 1⟩ : ℂ)).im = (f v).im + ε := by simp
        rw [h2, h3, add_sub_add_right_eq_sub, ← h]
        exact ⟨by linarith, by linarith⟩
      · exact subset_closure ⟨hn, h⟩
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h2 := h1.closure_of_continuousOn (s := ball 0 1) (by rwa [hcl])
  have h3 : IsClosed {p : ℂ | p.re + p.im ≤ 0} :=
    isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const
  rw [hcl, h3.closure_eq] at h2
  exact h2 hz

/-- **The direction of a letter.** -/
theorem re_sub_im_le {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ici 0))
    (hα : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (f z).re + (f z).im = 0)
    (hβ : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → 0 < (f z).re + (f z).im →
      (f z).re + (f z).im = φ |(f z).re - (f z).im|) :
    (f Complex.I).re - (f Complex.I).im ≤ (f (-Complex.I)).re - (f (-Complex.I)).im ∧
      ((f Complex.I).re - (f Complex.I).im = (f (-Complex.I)).re - (f (-Complex.I)).im →
        ∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c) := by
  have h1 (z : ℂ) : ((1 - Complex.I) * f z).re = (f z).re + (f z).im := by simp
  have h2 (z : ℂ) : ((1 - Complex.I) * f z).im = (f z).im - (f z).re := by simp; ring
  have h3 := im_le_im_of_re_nonpos (f := fun z => (1 - Complex.I) * f z)
    (hc.const_smul (1 - Complex.I)) (hd.const_smul (1 - Complex.I))
    (fun z hz => h1 z ▸ re_add_im_nonpos hc hd hφ hα hβ (sphere_subset_closedBall hz))
    fun z hz h => (h1 z).trans (hα z hz h)
  rw [h2, h2] at h3
  refine ⟨by linarith [h3.1], fun h => ?_⟩
  obtain ⟨c, hc'⟩ := h3.2 (by linarith)
  have h4 : (1 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  exact ⟨(1 - Complex.I)⁻¹ * c, fun z hz => by rw [← hc' z hz, inv_mul_cancel_left₀ h4]⟩

/-! ### Shifted crosses -/

/-- The two axes, with the quadrants `0 ≤ xy` near the origin. -/
def cross : Set ℂ := {ζ | 0 ≤ ζ.re * ζ.im ∧ (1 / 2 ≤ ‖ζ‖ → ζ.re * ζ.im = 0)}

/-- The shift of the plane along the diagonal, by `r (1 + i)` near the origin. -/
noncomputable def diagonalShift (r : ℝ) (ζ : ℂ) : ℂ :=
  ζ - (r * Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) : ℝ) * (1 + Complex.I)

omit hc hd in
theorem re_diagonalShift (r : ℝ) (ζ : ℂ) : (diagonalShift r ζ).re =
    ζ.re - r * Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) := by
  simp [diagonalShift]

omit hc hd in
theorem im_diagonalShift (r : ℝ) (ζ : ℂ) : (diagonalShift r ζ).im =
    ζ.im - r * Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) := by
  simp [diagonalShift]

omit hc hd in
/-- Points of the cross lie on the axes or are near the origin. -/
theorem mul_eq_zero_or_of_mem_cross {ζ : ℂ} (h : ζ ∈ cross) :
    ζ.re * ζ.im = 0 ∨ ζ.re ^ 2 + ζ.im ^ 2 < 1 / 4 := by
  refine or_iff_not_imp_right.2 fun h' => h.2 (le_of_sq_le_sq ?_ (norm_nonneg ζ))
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith

omit hd in
/-- A function on the disc with boundary values on the line and on shifted crosses that is
holomorphic where its values are large has small values only. -/
theorem norm_le_of_cross {ρ : ℝ} (hρ : 5 ≤ ρ)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, ρ < ‖f z‖ → DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, (f z).re + (f z).im = 0 ∨
      ∃ r ∈ Icc (0 : ℝ) 1, f z ∈ diagonalShift r '' cross)
    (he : ∃ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ ρ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖f z‖ ≤ ρ := by
  refine norm_le_of_pow_four_real hc (by linarith) hd (fun z hz hρz => ?_) he hz
  have key (w : ℂ) : (w ^ 4).im = 4 * (w.re * w.im) * ((w.re - w.im) * (w.re + w.im)) := by
    simp [pow_succ]
    ring
  rcases hb z hz with h | ⟨r, hr, ζ, hζ, h⟩
  · rw [key, h, mul_zero, mul_zero]
  have h1 : ‖f z‖ ^ 2 = (f z).re ^ 2 + (f z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h2 : 25 < (f z).re ^ 2 + (f z).im ^ 2 := by nlinarith
  have h3 := Real.smoothTransition.nonneg (9 - (ζ.re - ζ.im) ^ 2)
  have h4 : 0 ≤ r * Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) := mul_nonneg hr.1 h3
  have h5 : r * Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2) ≤ 1 :=
    mul_le_one₀ hr.2 h3 (Real.smoothTransition.le_one _)
  rw [← h, re_diagonalShift, im_diagonalShift] at h2
  have h6 : 9 < ζ.re ^ 2 + ζ.im ^ 2 := by
    nlinarith [sq_nonneg (ζ.re + ζ.im + 3 * (r * Real.smoothTransition (9 - (ζ.re - ζ.im) ^ 2))),
      sq_nonneg (ζ.re - ζ.im)]
  have h7 := (mul_eq_zero_or_of_mem_cross hζ).resolve_right (by linarith)
  have h8 : f z = ζ := by
    rw [← h, diagonalShift, Real.smoothTransition.zero_of_nonpos (by nlinarith)]
    simp
  rw [h8, key, h7, mul_zero, zero_mul]

/-- The coordinate `x - y` of the ends does not increase, and the function is constant if it is the
same at both ends. -/
theorem re_sub_im_le_of_cross
    (hα : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (f z).re + (f z).im = 0)
    (hβ : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → f z ∈ diagonalShift 1 '' cross) :
    (f Complex.I).re - (f Complex.I).im ≤ (f (-Complex.I)).re - (f (-Complex.I)).im ∧
      ((f Complex.I).re - (f Complex.I).im = (f (-Complex.I)).re - (f (-Complex.I)).im →
        ∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c) := by
  refine re_sub_im_le hc hd (φ := fun t => t - 2 * Real.smoothTransition (9 - t ^ 2))
    (fun a ha b hb hab => ?_) hα fun z hz hz' h => ?_
  · have h1 := Real.smoothTransition.monotone (a := 9 - b ^ 2) (b := 9 - a ^ 2)
      (by nlinarith [mem_Ici.1 ha])
    change a - _ ≤ b - _
    linarith
  · obtain ⟨ζ, hζ, h'⟩ := hβ z hz hz'
    rw [← h', re_diagonalShift, im_diagonalShift] at h ⊢
    rw [sub_sub_sub_cancel_right, sq_abs]
    have h3 := Real.smoothTransition.nonneg (9 - (ζ.re - ζ.im) ^ 2)
    rcases mul_eq_zero_or_of_mem_cross hζ with h4 | h4
    · have h5 : |ζ.re + ζ.im| = |ζ.re - ζ.im| := (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
      rw [← h5, abs_of_nonneg (by linarith)]
      ring
    · rw [Real.smoothTransition.one_of_one_le (by nlinarith [sq_nonneg (ζ.re + ζ.im)])] at h
      nlinarith [sq_nonneg (ζ.re - ζ.im), sq_nonneg (ζ.re + ζ.im - 2)]

omit hc hd in
/-- The common points of the line and the shifted cross. -/
theorem eq_of_mem_cross {ζ : ℂ} (h : ζ.re + ζ.im = 0) (h' : ζ ∈ diagonalShift 1 '' cross) :
    ζ = 1 - Complex.I ∨ ζ = -1 + Complex.I := by
  obtain ⟨w, hw, rfl⟩ := h'
  rw [re_diagonalShift, im_diagonalShift] at h
  have h1 := Real.smoothTransition.le_one (9 - (w.re - w.im) ^ 2)
  have h2 := Real.smoothTransition.nonneg (9 - (w.re - w.im) ^ 2)
  have h3 : Real.smoothTransition (9 - (w.re - w.im) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [hw.1])
  rw [h3] at h
  have h4 := (mul_eq_zero_or_of_mem_cross hw).resolve_right (by nlinarith [sq_nonneg (w.re - w.im)])
  rw [diagonalShift, h3]
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact Or.inr (Complex.ext (by simp [h5]) (by simp; linarith))
  · exact Or.inl (Complex.ext (by simp; linarith) (by simp [h5]))

end SymplecticKhovanov
