/-
Second derivatives of the time on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.HessianBound

/-!
# Second derivatives of the time on necks

The time on a long neck has bounded second derivatives, with the bounds of the times on its halves.
A function of the time divided by the length of the neck has small first and second derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasHessianBound.comp_div`: functions of the time.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.hasHessianBound`: cut-offs on two
  manifolds.
* `FurtherProofs.InstantonKnot.LongNeck.hasHessianBound_time`: the time on a long neck.
* `FurtherProofs.InstantonKnot.IsEndTime.exists_hasHessianBound`: the time on some of the ends of
  a manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {j : OpenPartialHomeomorph L M} {f g : M → ℝ} {c D D' r : ℝ}
  {p : ℝ → ℝ}

/-- Functions which agree near a point have the same second derivative there. -/
private theorem gradient_gradient_congr {x : M} (h : f =ᶠ[𝓝 x] g) :
    (trivial T ℝ).forms.gradient ((trivial T ℝ).gradient f) x =
      (trivial T ℝ).forms.gradient ((trivial T ℝ).gradient g) x :=
  gradient_congr (h.eventuallyEq_nhds.mono fun _ hy => gradient_congr hy)

/-- Second derivatives on two manifolds. -/
private theorem gradient_gradient_comp (hj : T'.IsIdentification T j) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {x : L} (hx : x ∈ j.source) :
    (trivial T' ℝ).forms.gradient ((trivial T' ℝ).gradient (f ∘ j)) x =
      (trivial T ℝ).forms.gradient ((trivial T ℝ).gradient f) (j x) := by
  have h1 := isIdentification_trivial ℝ hj
  have hf' : (trivial T ℝ).IsSmooth f := isSmooth_trivial.2 hf
  rw [← h1.forms.gradient_comp hx ((isSmooth_gradient hf').isDiffAt _)]
  refine gradient_congr ?_
  filter_upwards [j.open_source.mem_nhds hx] with z hz
  exact h1.gradient_comp hz (hf'.isDiffAt _)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the sum with a constant. -/
private theorem gradient_sub_const (hf : ContMDiff I 𝓘(ℝ) ∞ f) (a : ℝ) :
    (trivial T ℝ).gradient (fun x => f x - a) = (trivial T ℝ).gradient f := by
  funext x
  ext i
  simp only [sub_eq_add_neg]
  refine (deriv_trivial i _ x).trans ((frameDeriv_fun_add _ _ (hf.mdifferentiableAt (by simp))
    mdifferentiableAt_const).trans ?_)
  rw [frameDeriv_fun_const, add_zero]
  exact (deriv_trivial i f x).symm

omit [FiniteDimensional ℝ E] in
/-- The derivative of the opposite of a section, which need not be smooth. -/
private theorem gradient_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : MetricBundle T V) (w : M → V) :
    F.gradient (fun x => -w x) = fun x => -F.gradient w x := by
  funext x
  ext i : 1
  have h1 : F.read (T.index x) (fun x => -w x) = -F.read (T.index x) w :=
    funext fun y => map_neg _ _
  have h2 : frameDeriv T.frame i (-F.read (T.index x) w) x =
      -frameDeriv T.frame i (F.read (T.index x) w) x :=
    congrArg (fun A : TangentSpace I x →L[ℝ] V => A (T.frame i x)) mfderiv_neg
  simp only [gradient_apply, MetricBundle.deriv, h1, h2, Pi.neg_apply, map_neg, PiLp.neg_apply]
  rw [← neg_add, map_neg]

/-- The second derivative of a constant is zero. -/
private theorem gradient_gradient_const (c : ℝ) (x : M) :
    (trivial T ℝ).forms.gradient ((trivial T ℝ).gradient fun _ => c) x = 0 := by
  have h1 : ((trivial T ℝ).gradient fun _ => c) = 0 := by
    funext y
    ext i
    exact (deriv_trivial i _ y).trans (frameDeriv_fun_const _ _ _ _)
  rw [h1]
  exact gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])

namespace MetricFrame

/-- The time in the other direction. -/
theorem HasHessianBound.neg (h : T.HasHessianBound f c) : T.HasHessianBound (fun x => -f x) c := by
  refine ⟨h.nonneg, fun x => ?_⟩
  rw [gradient_neg, gradient_neg, norm_neg]
  exact h.norm_le x

/-- **Functions of the time, divided by the length of the neck.** -/
theorem HasHessianBound.comp_div (hf : T.HasHessianBound f c) (ht : T.IsNeckTime f)
    (hp : ContDiff ℝ ∞ p) (hD : ∀ t, |_root_.deriv p t| ≤ D)
    (hD' : ∀ t, |_root_.deriv (_root_.deriv p) t| ≤ D') (hr : 0 < r) (a : ℝ) :
    T.HasHessianBound (fun x => p (f x / r + a)) (D' / r ^ 2 + D * c / r) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hD0' : 0 ≤ D' := (abs_nonneg _).trans (hD' 0)
  have hc := hf.nonneg
  refine ⟨by positivity, fun x => ?_⟩
  -- the derivative of the function of the time
  set q : ℝ → ℝ := fun t => _root_.deriv p (t + a) / r
  have hq : ContDiff ℝ ∞ q :=
    ((hp.iterate_deriv 1).comp (contDiff_id.add contDiff_const)).div_const r
  have hq' (t : ℝ) : |_root_.deriv q t| ≤ D' / r := by
    rw [deriv_div_const, deriv_comp_add_const, abs_div, abs_of_pos hr]
    gcongr
    exact hD' _
  have hd (t : ℝ) : HasDerivAt (fun t => p (t / r + a)) (q (t / r)) t := by
    have h1 := (hp.differentiable (by simp)).differentiableAt.hasDerivAt (x := t / r + a)
    exact (h1.comp t (((hasDerivAt_id t).div_const r).add_const a)).congr_deriv (mul_one_div _ _)
  have h1 : (trivial T ℝ).gradient (fun x => p (f x / r + a)) =
      fun x => q (f x / r) • (trivial T ℝ).gradient f x := by
    funext x
    ext i
    refine (deriv_trivial i _ x).trans ((frameDeriv_comp_real (p := fun t => p (t / r + a))
      (hd _).differentiableAt (ht.contMDiff.mdifferentiableAt (by simp)) i).trans ?_)
    rw [(hd _).deriv]
    exact congrArg (_ * ·) (deriv_trivial (T := T) i f x).symm
  have h2 := gradient_smul (θ := fun x => q (f x / r))
    ((hq.contMDiff.comp (ht.contMDiff.div_const r)).mdifferentiableAt (by simp))
    ((isSmooth_gradient (isSmooth_trivial (T := T).2 ht.contMDiff)).isDiffAt x)
  have h3 : ‖(trivial T ℝ).gradient f x‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (ht.sum_sq_frameDeriv_le x)
    rw [gradient_apply, deriv_trivial, Real.norm_eq_abs, sq_abs]
  rw [h1, h2, add_comm (D' / r ^ 2)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_div_right_comm]
    refine mul_le_mul ?_ (hf.norm_le x) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr]
    gcongr
    exact hD _
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [tensorDeriv_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
    refine (mul_le_mul (ht.sum_sq_frameDeriv_comp_le hr hq hq' x)
      (pow_le_one₀ (norm_nonneg _) h3) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    rw [mul_one, div_div, ← sq]

/-- The bound of the second derivative of a cut-off on both manifolds. -/
theorem IsSharedCutoff.hasHessianBound {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
    (h : T'.IsSharedCutoff T j δ χ χ') (hc : T.HasHessianBound χ' c) : T'.HasHessianBound χ c := by
  refine ⟨hc.nonneg, fun x => ?_⟩
  by_cases hx : x ∈ j.source
  · have h1 : χ =ᶠ[𝓝 x] χ' ∘ j := by
      filter_upwards [j.open_source.mem_nhds hx] with z hz
      exact (h.apply_eq z hz).symm
    rw [gradient_gradient_congr h1, gradient_gradient_comp h.toIsIdentification h.contMDiff' hx]
    exact hc.norm_le _
  · have h1 : χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' =>
        hx (h.tsupport_subset h')] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [gradient_gradient_congr h1, gradient_gradient_const, norm_zero]
    exact hc.nonneg

/-- The second derivative of the time on a half of a neck. -/
private theorem IsNeckHalf.norm_gradient_le {s : L → ℝ} {σ : M → ℝ}
    (h : T'.IsNeckHalf T j s σ r) (hs : T'.IsNeckTime s) (hσ : T.IsNeckTime σ)
    (hc : T'.HasHessianBound s c) {y : M} (hy : σ y < r) :
    ‖(trivial T ℝ).forms.gradient ((trivial T ℝ).gradient σ) y‖ ≤ c := by
  have hyj : y ∈ j.target := h.target_eq ▸ hy
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hyj, j.right_inv hyj⟩
  have h1 : σ ∘ j =ᶠ[𝓝 x] fun x => s x - r := by
    filter_upwards [j.open_source.mem_nhds hx] with z hz
    exact h.apply_eq z (by rwa [h.source_eq] at hz)
  rw [← gradient_gradient_comp h.toIsIdentification hσ.contMDiff hx, gradient_gradient_congr h1,
    gradient_sub_const hs.contMDiff]
  exact hc.norm_le x

end MetricFrame

/-- The second derivative of the cut-offs on the line. -/
def neckBend : ℝ := ⨆ t, |_root_.deriv (_root_.deriv neckLeft) t|

theorem abs_deriv_deriv_neckLeft_le (t : ℝ) :
    |_root_.deriv (_root_.deriv neckLeft) t| ≤ neckBend := by
  have h1 : HasCompactSupport (_root_.deriv neckLeft) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun t ht => ?_
    have h2 {a : ℝ} (h : neckLeft =ᶠ[𝓝 t] fun _ => a) : _root_.deriv neckLeft t = 0 :=
      h.deriv_eq.trans (deriv_const _ _)
    rcases lt_or_ge t (-1 / 2) with h | h
    · exact h2 (a := 1) (by
        filter_upwards [Iio_mem_nhds h] with s hs using neckLeft_eq_one (le_of_lt hs))
    · exact h2 (a := 0) (by
        filter_upwards [Ioi_mem_nhds (not_le.1 fun h' => ht ⟨h, h'⟩)] with s hs
          using neckLeft_eq_zero (le_of_lt hs))
  obtain ⟨C, hC⟩ := ((contDiff_neckLeft.iterate_deriv 1).continuous_deriv
    (by simp)).bounded_above_of_compact_support h1.deriv
  refine le_ciSup (f := fun t => |_root_.deriv (_root_.deriv neckLeft) t|) ⟨C, ?_⟩ t
  rintro _ ⟨t, rfl⟩
  exact hC t

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ} {c' : ℝ}

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- The second derivative of the cut-off on the left half. -/
theorem LongNeck.hasHessianBound (X : LongNeck T' s T'' s' T r) (hc : T.HasHessianBound X.time c) :
    T.HasHessianBound (fun y => neckLeft (X.time y / r))
      (neckBend / r ^ 2 + neckSlope * c / r) := by
  simpa only [add_zero] using hc.comp_div X.isNeckTime contDiff_neckLeft abs_deriv_neckLeft_le
    abs_deriv_deriv_neckLeft_le X.pos 0

/-- The second derivative of the time on a long neck is that of the times on the halves. -/
theorem LongNeck.hasHessianBound_time (X : LongNeck T' s T'' s' T r) (hs : T'.HasHessianBound s c)
    (hs' : T''.HasHessianBound s' c') : T.HasHessianBound X.time (max c c') := by
  refine ⟨hs.nonneg.trans (le_max_left _ _), fun y => ?_⟩
  rcases lt_or_ge (X.time y) r with hy | hy
  · exact (X.isNeckHalf_left.norm_gradient_le X.isNeckTime_left X.isNeckTime hs hy).trans
      (le_max_left _ _)
  · have h1 := X.isNeckHalf_right.norm_gradient_le X.isNeckTime_right X.isNeckTime.neg hs' (y := y)
      (by linarith [X.pos])
    rw [gradient_neg, gradient_neg, norm_neg] at h1
    exact h1.trans (le_max_right _ _)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁} {T₁ : MetricFrame I M (n + 1)}
  {κ K : Type*} {Φ : κ → T₁.End J} {i : K → κ} {τ σ : M → ℝ}

/-- The time on some of the ends has a bounded second derivative. -/
theorem IsEndTime.exists_hasHessianBound [Finite κ] (hΦ : IsEndSystem τ Φ)
    (h : IsEndTime (fun k => Φ (i k)) σ) : ∃ c, T₁.HasHessianBound σ c := by
  have hg := isSmooth_gradient (isSmooth_gradient (isSmooth_trivial (T := T₁).2 h.contMDiff))
  obtain ⟨C, hC⟩ := (hΦ.isCompact_le 4).exists_bound_of_continuousOn hg.continuous_norm.continuousOn
  obtain ⟨C', hC'⟩ := hΦ.isSecondExhaustion.exists_bound_gradient
  refine ⟨max |C| |C'|, le_max_of_le_left (abs_nonneg C), fun x => ?_⟩
  rcases le_or_gt (τ x) 4 with hx | hx
  · exact (norm_norm _).symm.trans_le ((hC x hx).trans ((le_abs_self C).trans (le_max_left _ _)))
  obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (zero_lt_four.trans hx)
  have h1 := (Φ k).map.open_target.mem_nhds ((Φ k).map.map_source hp)
  by_cases hk : k ∈ range i
  · obtain ⟨l, rfl⟩ := hk
    have h2 : σ =ᶠ[𝓝 ((Φ (i l)).map p)] fun y => τ y - 3 := by
      filter_upwards [h1, (isOpen_lt continuous_const hΦ.contMDiff.continuous).mem_nhds hx]
        with y hy hy4
      have hq := (Φ (i l)).map.map_target hy
      rw [← (Φ (i l)).map.right_inv hy] at hy4 ⊢
      rw [hΦ.apply_map _ _ hq] at hy4
      rw [h.apply_map l _ hq, hΦ.apply_map _ _ hq, lateTime_of_ge (by linarith)]
      ring
    rw [gradient_gradient_congr h2, gradient_sub_const hΦ.contMDiff]
    exact (hC' _).trans ((le_abs_self C').trans (le_max_right _ _))
  · have h2 : σ =ᶠ[𝓝 ((Φ k).map p)] fun _ => -1 := by
      filter_upwards [h1] with y hy
      refine h.eq_neg_one y fun hy' => ?_
      obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
      exact disjoint_left.1 (hΦ.disjoint fun h' => hk ⟨l, h'⟩) hl hy
    rw [gradient_gradient_congr h2, gradient_gradient_const, norm_zero]
    exact le_max_of_le_left (abs_nonneg C)

end FurtherProofs.InstantonKnot
