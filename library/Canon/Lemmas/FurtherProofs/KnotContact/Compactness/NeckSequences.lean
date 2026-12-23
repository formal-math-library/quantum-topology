/-
Sequences of curves on necks that come near to a cylinder.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitAction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StripCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits

/-!
# Curves near a cylinder on short pieces of a neck

On necks of the strip let a sequence of curves come nearer and nearer, on short pieces, to
translates of the cylinder over a chord.  Then it does so with all derivatives, and the derivatives
of quantities that do not see the scalings of the covectors are bounded.

## Main definition

* `KnotContact.Compactness.IsNeckSequence`: such sequences of curves.

## Main results

* `KnotContact.Compactness.IsNeckSequence.eventually_exists_le`: all derivatives come near.
* `KnotContact.Compactness.IsNeckSequence.hasRate_comp`: bounded derivatives.
-/

open Set Filter Topology Metric
open scoped ContDiff Nat Pointwise

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {i : Chord L × Bool}

/-- Cylinders over chords in terms of their beginnings and actions. -/
theorem stripCylinder_apply (i : Chord L × Bool) (w : ℂ) : stripCylinder i w =
    flowCylinder (cylinderStart i) ((chordCylinders L).action i) w := by
  rw [stripCylinder_eq, cylinderStart]
  cases i.2 <;> simp [reebFlow]

theorem chordCylinders_map_exp (i : Chord L × Bool) {w : ℂ} (hw : w ∈ endStrip) :
    (chordCylinders L).map i (Complex.exp w) = stripCylinder i w := by
  simp only [chordCylinders, stripCylinder, halfLog_exp hw.1 hw.2]

theorem norm_stripCylinder (i : Chord L × Bool) (w : ℂ) :
    ‖(stripCylinder i w).2‖ = Real.exp ((chordCylinders L).action i / Real.pi * w.re) := by
  rw [stripCylinder_apply, flowCylinder, norm_smul,
    show ‖(cylinderStart i).2‖ = 1 from i.1.norm_start, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Bounds of the derivatives, in the coordinate `log z`, of the difference from a cylinder on the
half circle of radius one. -/
theorem exists_norm_endDifference_le (i : Chord L × Bool) (k : ℕ) :
    ∃ C : ℝ, ∀ (f : ℂ → Phase) (D : Set ℂ), IsOpen D → D ⊆ {0}ᶜ →
      ContDiffOn ℝ ∞ f (D ∩ upperHalf) → ∀ w ∈ endStrip, w.re = 0 → Complex.exp w ∈ D →
        ∀ ε : ℝ, (∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (fun z => f z - (chordCylinders L).map i z)
          upperHalf (Complex.exp w)‖ ≤ ε) →
            ‖iteratedFDerivWithin ℝ k (endDifference f 0 1 (stripCylinder i)) endStrip w‖ ≤
              C * ε := by
  set κ := (chordCylinders L).action i / Real.pi with hκ
  set P : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Space Space).prod 0
  set Q : Phase →L[ℝ] Phase := (0 : Phase →L[ℝ] Space).prod (ContinuousLinearMap.snd ℝ Space Space)
  set A : ℂ → Phase →L[ℝ] Phase := fun w => P + Real.exp (-(κ * w.re)) • Q
  have hA : ContDiff ℝ ∞ A := contDiff_const.add
    ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff).neg).smul contDiff_const)
  have hE : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  -- the half circle is compact
  have hK : IsCompact (endStrip ∩ {w | w.re = 0}) := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).image
      (f := fun t : ℝ => (t * Complex.I : ℂ)) (by fun_prop)).of_isClosed_subset ?_ fun w hw => ?_
    · exact ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)).inter
          (isClosed_eq Complex.continuous_re continuous_const)
    · exact ⟨w.im, hw.1, Complex.ext (by simpa using hw.2.symm) (by simp)⟩
  have hb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F} (hg : ContDiff ℝ ∞ g)
      (j : ℕ) : ∃ M : ℝ, ∀ w ∈ endStrip ∩ {w | w.re = 0},
        ‖iteratedFDerivWithin ℝ j g endStrip w‖ ≤ M :=
    hK.exists_bound_of_continuousOn ((hg.contDiffOn.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) uniqueDiffOn_endStrip).mono inter_subset_left)
  choose M hM using hb hA
  choose N hN using hb hE
  set B := 1 + ∑ j ∈ Finset.range (k + 1), |N j|
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hB (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : N j ≤ B ^ j := by
    have h1 : |N j| ≤ ∑ j ∈ Finset.range (k + 1), |N j| :=
      Finset.single_le_sum (f := fun j => |N j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))
    exact (le_abs_self _).trans (h1.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ hB1 (Nat.one_le_iff_ne_zero.1 hj))))
  refine ⟨∑ j ∈ Finset.range (k + 1), k.choose j * M j * ((k - j)! * B ^ (k - j)),
    fun f D hD hD0 hf w hw hw0 hwD ε hε => ?_⟩
  have hU : IsOpen (Complex.exp ⁻¹' D) := hD.preimage Complex.continuous_exp
  have hu : UniqueDiffOn ℝ (endStrip ∩ Complex.exp ⁻¹' D) := uniqueDiffOn_endStrip.inter hU
  have hw' : w ∈ endStrip ∩ Complex.exp ⁻¹' D := ⟨hw, hwD⟩
  have hmaps : MapsTo Complex.exp (endStrip ∩ Complex.exp ⁻¹' D) (upperHalf ∩ D) :=
    fun w hw => ⟨by simpa using exp_mem_upperHalf hw.1 0, hw.2⟩
  have hS {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F) (j : ℕ) :
      iteratedFDerivWithin ℝ j g (endStrip ∩ Complex.exp ⁻¹' D) w =
        iteratedFDerivWithin ℝ j g endStrip w := iteratedFDerivWithin_inter_open hU hwD
  set r : ℂ → Phase := fun z => f z - (chordCylinders L).map i z
  have hr : ContDiffOn ℝ ∞ r (upperHalf ∩ D) := by
    refine (hf.mono fun z hz => ⟨hz.2, hz.1⟩).sub fun z hz => ?_
    rw [funext fun z => chordCylinders_map i z]
    exact (contDiffAt_flowStrip hz.1 (by simpa using hD0 hz.2)).contDiffWithinAt
  have h1 : EqOn (endDifference f 0 1 (stripCylinder i)) (fun w => A w (r (Complex.exp w)))
      (endStrip ∩ Complex.exp ⁻¹' D) := fun w hw => by
    simp only [endDifference, A, r, P, Q, chordCylinders_map_exp i hw.1, one_smul,
      norm_stripCylinder, ← Real.exp_neg]
    refine Prod.ext ?_ ?_ <;> simp [hκ]
  have h2 (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j (fun w => r (Complex.exp w)) endStrip w‖ ≤ j ! * B ^ j * ε := by
    rw [← hS, mul_right_comm]
    refine norm_iteratedFDerivWithin_comp_le (N := ∞) hr hE.contDiffOn (by exact_mod_cast le_top)
      (UniqueDiffOn.inter (fun z => uniqueDiffWithinAt_upper) hD) hu hmaps hw' (fun l hl => ?_)
      fun l hl hlj => ?_
    · rw [iteratedFDerivWithin_inter_open hD hwD]
      exact hε l (hl.trans hj)
    · rw [hS]
      exact (hN l w ⟨hw, hw0⟩).trans (hB l hl (hlj.trans hj))
  rw [← hS, iteratedFDerivWithin_congr h1 hw']
  refine (norm_iteratedFDerivWithin_clm_apply (N := ∞) hA.contDiffOn
    (hr.comp hE.contDiffOn hmaps) hu hw' (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [hS, mul_assoc _ _ ε]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hM j w ⟨hw, hw0⟩) (Nat.cast_nonneg _)) ?_
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hM j w ⟨hw, hw0⟩)))
  have h3 := h2 (k - j) (Nat.sub_le _ _)
  rwa [← hS] at h3

theorem stripCylinder_add (i : Chord L × Bool) (a : ℝ) (w : ℂ) : stripCylinder i (a + w) =
    scaleFibre (Real.exp ((chordCylinders L).action i / Real.pi * a)) (stripCylinder i w) := by
  rw [stripCylinder_apply, stripCylinder_apply]
  refine Prod.ext ?_ ?_
  · simp [flowCylinder, scaleFibre]
  · simp [flowCylinder, scaleFibre, mul_add, Real.exp_add, mul_smul]

/-- The difference from a cylinder in coordinates that are moved along the strip. -/
theorem endDifference_comp_mul (i : Chord L × Bool) (u : ℂ → Phase) (x a : ℝ) {s : ℝ} (hs : 0 < s)
    (w : ℂ) : endDifference u x s (stripCylinder i) (a + w) =
      endDifference (fun z => scaleFibre
        (s * Real.exp ((chordCylinders L).action i / Real.pi * a))⁻¹ (u (x + Real.exp a * z))) 0 1
          (stripCylinder i) w := by
  set c := Real.exp ((chordCylinders L).action i / Real.pi * a)
  have hc : 0 < c := Real.exp_pos _
  have h1 : (x : ℂ) + Complex.exp (a + w) = x + Real.exp a * Complex.exp w := by
    rw [Complex.exp_add, Complex.ofReal_exp]
  simp only [endDifference, h1, stripCylinder_add, one_smul, Complex.ofReal_zero, zero_add]
  refine Prod.ext rfl ?_
  simp only [scaleFibre]
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_pos hs hc).le, mul_inv, mul_comm, mul_smul,
    smul_sub, inv_smul_smul₀ (mul_pos hs hc).ne']

/-- Curves on necks that come nearer and nearer, on short pieces, to translates of the cylinder
`i`. -/
structure IsNeckSequence (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (i : Chord L × Bool)
    (T : ℕ → Target) (u : ℕ → ℂ → Phase) (x t t' : ℕ → ℝ) : Prop where
  mem : ∀ n, T n ∈ 𝒯
  length : ∀ n, t n + 2 ≤ t' n
  isBoundedCurve : ∀ n, IsBoundedCurve (T n) L R upperHalf
    {z | Real.exp (t n) < ‖z - x n‖ ∧ ‖z - x n‖ < Real.exp (t' n)} (u n)
  near : ∀ η > 0, ∀ᶠ n in atTop, ∀ τ, t n < τ → τ + 1 < t' n →
    IsNearTranslate ((chordCylinders L).map i) η (u n) (x n) (Real.exp τ) (Real.exp (τ + 1))

variable {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x t t' : ℕ → ℝ}

/-- **Slices are near translates of the chord.** -/
theorem IsNeckSequence.eventually_slice_near (hu : IsNeckSequence 𝒯 L R i T u x t t') {θ : ℝ}
    (hθ : 1 / 2 < θ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a : ℝ,
      θ ≤ neckDepth (t n) (t' n) a → ∃ s : ℝ, 0 < s ∧ ∀ b ∈ Icc 0 Real.pi,
        relDist (u n (x n + Complex.exp (a + b * Complex.I)))
          (scaleFibre s (stripCylinder i (b * Complex.I))) ≤ ε := by
  filter_upwards [hu.near ε hε] with n hn a ha
  have h1 : θ ≤ a - t n := ha.trans (min_le_left _ _)
  have h2 : θ ≤ t' n - a := ha.trans (min_le_right _ _)
  obtain ⟨s, hs, hs'⟩ := hn (a - 1 / 2) (by linarith) (by linarith)
  refine ⟨s * Real.exp ((chordCylinders L).action i / Real.pi * a), by positivity, fun b hb => ?_⟩
  have hw : (a + b * Complex.I : ℂ) ∈ endStrip := by simpa [endStrip] using hb
  have h3 := hs' (x n + Complex.exp (a + b * Complex.I)) (exp_mem_upperHalf hw _)
    (by simp [Complex.norm_exp]) (by simp [Complex.norm_exp]; linarith)
  rw [add_sub_cancel_left, chordCylinders_map_exp i hw, stripCylinder_add] at h3
  simpa [scaleFibre, smul_smul] using h3

/-- **Curves near a cylinder are near it with all derivatives.** -/
theorem IsNeckSequence.eventually_exists_le (hu : IsNeckSequence 𝒯 L R i T u x t t')
    (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {θ : ℝ} (hθ : 1 / 2 < θ) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ endStrip, θ ≤ neckDepth (t n) (t' n) w → ∃ s : ℝ, 0 < s ∧
      ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (endDifference (u n) (x n) s (stripCylinder i)) endStrip w‖
        ≤ ε := by
  by_contra hcon
  set κ := (chordCylinders L).action i / Real.pi with hκ
  set V := (chordCylinders L).map i with hV
  have hsel (m : ℕ) : ∃ n, (∃ w ∈ endStrip, θ ≤ neckDepth (t n) (t' n) w ∧ (∀ s : ℝ, 0 < s →
      ∃ j ≤ k, ε < ‖iteratedFDerivWithin ℝ j (endDifference (u n) (x n) s (stripCylinder i))
        endStrip w‖) ∧ IsNearTranslate V (1 / (m + 1)) (u n) (x n) (Real.exp (w.re - 1 / 2))
          (Real.exp (w.re + 1 / 2))) := by
    obtain ⟨n, hn, hn'⟩ := ((not_eventually.1 hcon).and_eventually
      (hu.near (1 / (m + 1)) (by positivity))).exists
    push Not at hn
    obtain ⟨w, hw, hwd, hws⟩ := hn
    have h1 : θ ≤ w.re - t n := hwd.trans (min_le_left _ _)
    have h2 : θ ≤ t' n - w.re := hwd.trans (min_le_right _ _)
    have h3 := hn' (w.re - 1 / 2) (by linarith) (by linarith)
    rw [show w.re - 1 / 2 + 1 = w.re + 1 / 2 by ring] at h3
    exact ⟨n, w, hw, hwd, hws, h3⟩
  choose N w hw hwd hws s hs hsn using hsel
  set D : Set ℂ := {z | Real.exp (-(1 / 2)) < ‖z‖ ∧ ‖z‖ < Real.exp (1 / 2)} with hD
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hD0 : D ⊆ {0}ᶜ := fun z hz h0 => by
    rw [mem_singleton_iff.1 h0] at hz
    exact (norm_zero (E := ℂ) ▸ hz.1).not_gt (Real.exp_pos _)
  set c : ℕ → ℝ := fun m => s m * Real.exp (κ * (w m).re)
  have hc (m : ℕ) : 0 < c m := mul_pos (hs m) (Real.exp_pos _)
  set f : ℕ → ℂ → Phase := fun m z =>
    scaleFibre (c m)⁻¹ (u (N m) (x (N m) + Real.exp (w m).re * z))
  have hcurve (m : ℕ) : IsBoundedCurve ((T (N m)).scale (c m)⁻¹⁻¹) L R upperHalf D (f m) := by
    refine ((hu.isBoundedCurve (N m)).comp_affine h hL (hu.mem (N m)) (Real.exp_pos (w m).re)
      (x (N m)) (inv_pos.2 (hc m))).mono hDo fun z hz => ?_
    have h1 : θ ≤ (w m).re - t (N m) := (hwd m).trans (min_le_left _ _)
    have h2 : θ ≤ t' (N m) - (w m).re := (hwd m).trans (min_le_right _ _)
    have h3 : ‖(x (N m) : ℂ) + Real.exp (w m).re * z - x (N m)‖ = Real.exp (w m).re * ‖z‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    show _ < _ ∧ _ < _
    rw [h3]
    constructor
    · refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hz.1 (Real.exp_pos _))
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    · refine (mul_lt_mul_of_pos_left hz.2 (Real.exp_pos _)).trans_le ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
  have hlog {z : ℂ} (hz : z ∈ upperHalf) : Complex.log z ∈ endStrip := by
    constructor <;> rw [Complex.log_im]
    exacts [Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z]
  have hnear (m : ℕ) {z : ℂ} (hz : z ∈ D ∩ upperHalf) : relDist (f m z) (V z) ≤ 1 / (m + 1) := by
    have h0 : z ≠ 0 := hD0 hz.1
    have h1 : V (Real.exp (w m).re * z) = scaleFibre (Real.exp (κ * (w m).re)) (V z) := by
      conv_lhs => rw [← Complex.exp_log h0, Complex.ofReal_exp, ← Complex.exp_add]
      conv_rhs => rw [← Complex.exp_log h0]
      rw [hV, chordCylinders_map_exp i (hlog hz.2), chordCylinders_map_exp i (by
        simpa [endStrip] using hlog hz.2), stripCylinder_add]
    have h2 : ‖(x (N m) : ℂ) + Real.exp (w m).re * z - x (N m)‖ = Real.exp (w m).re * ‖z‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 := hsn m (x (N m) + Real.exp (w m).re * z) (by
        show 0 ≤ (_ : ℂ).im
        rw [im_affine]
        exact mul_nonneg (Real.exp_pos _).le hz.2) (by
        rw [h2, sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul_of_nonneg_left hz.1.1.le (Real.exp_pos _).le) (by
        rw [h2, Real.exp_add]
        exact mul_le_mul_of_nonneg_left hz.1.2.le (Real.exp_pos _).le)
    rw [add_sub_cancel_left, h1] at h3
    have h4 : scaleFibre (s m) (scaleFibre (Real.exp (κ * (w m).re)) (V z)) =
        scaleFibre (c m) (V z) := by
      simp [scaleFibre, smul_smul, c]
    rwa [h4, ← relDist_scaleFibre (inv_pos.2 (hc m)), scaleFibre_inv_scaleFibre (hc m).ne'] at h3
  have hVs : ContDiffOn ℝ ∞ V (D ∩ upperHalf) := fun z hz => by
    rw [hV, funext fun z => chordCylinders_map i z]
    exact (contDiffAt_flowStrip hz.2 (by simpa using hD0 hz.1)).contDiffWithinAt
  have hV0 (z : ℂ) : V z ∈ punctured := by
    rw [hV, chordCylinders_map]
    exact flowStrip_snd_ne_zero (x := cylinderStart i) i.1.norm_start one_ne_zero z
  have hlim : TendstoSmoothlyOn upperHalf D f V := by
    refine h.tendstoSmoothlyOn hL (.inr rfl) hDo
      (fun m => h.scale_mem _ (hu.mem (N m)) _ (inv_pos.2 (inv_pos.2 (hc m)))) (fun z hz => ?_)
      hVs.continuousOn (fun z _ => hV0 z) ?_
    · obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo z hz.1
      exact ⟨r, hr, .of_forall fun m => (hcurve m).toIsCurve.mono isOpen_ball hrD⟩
    · refine (tendstoUniformlyOn_of_relDist (B := Real.exp |κ|) (fun z _ => hV0 z)
        (fun z hz => ?_) fun δ hδ => ?_).tendstoLocallyUniformlyOn
      · have h0 : z ≠ 0 := hD0 hz.1
        have h1 := norm_pos_iff.2 h0
        rw [← Complex.exp_log h0, hV, chordCylinders_map_exp i (hlog hz.2), norm_stripCylinder,
          Complex.log_re, Real.exp_le_exp]
        refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_right
          (abs_nonneg κ) (abs_le.2 ⟨?_, ?_⟩)))
        · linarith [(Real.lt_log_iff_exp_lt h1).2 hz.1.1]
        · linarith [(Real.log_lt_iff_lt_exp h1).2 hz.1.2]
      · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ]
          with m hm z hz
        exact (hnear m hz).trans hm
  -- all derivatives converge on the half circle
  have hK : IsCompact {z | z ∈ upperHalf ∧ ‖z‖ = 1} :=
    (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset (isClosed_upperHalf.inter
      (isClosed_eq continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  have hKD : {z | z ∈ upperHalf ∧ ‖z‖ = 1} ⊆ D ∩ upperHalf := fun z hz =>
    ⟨⟨by rw [hz.2, ← Real.exp_zero, Real.exp_lt_exp]; norm_num,
      by rw [hz.2, Real.one_lt_exp_iff]; norm_num⟩, hz.1⟩
  choose C hC using exists_norm_endDifference_le (L := L) i
  set B := 1 + ∑ j ∈ Finset.range (k + 1), |C j|
  have hB0 : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hB (j : ℕ) (hj : j ≤ k) : C j ≤ B := by
    have h1 : |C j| ≤ ∑ j ∈ Finset.range (k + 1), |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact (le_abs_self _).trans (h1.trans (le_add_of_nonneg_left zero_le_one))
  have hsmall : ∀ᶠ m in atTop, ∀ l ∈ Finset.range (k + 1), ∀ z, z ∈ upperHalf ∧ ‖z‖ = 1 →
      ‖iteratedFDerivWithin ℝ l (fun z => f m z - V z) upperHalf z‖ ≤ ε / B := by
    refine (Finset.eventually_all _).2 fun l _ => ?_
    have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((hlim l).mono hKD)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 (ε / B) (div_pos hε hB0)] with m hm z hz
    have h2 {g : ℂ → Phase} (hg : ContDiffOn ℝ ∞ g (D ∩ upperHalf)) :
        ContDiffWithinAt ℝ l g upperHalf z :=
      ((hg z (hKD hz)).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
        (hDo.mem_nhds (hKD hz).1)) self_mem_nhdsWithin)).of_le (by exact_mod_cast le_top)
    rw [fun_iteratedFDerivWithin_sub_apply (h2 (hcurve m).contDiffOn) (h2 hVs)
      (fun z hz => uniqueDiffWithinAt_upper hz) hz.1, ← dist_eq_norm, dist_comm]
    exact (hm z hz).le
  obtain ⟨m, hm⟩ := hsmall.exists
  obtain ⟨j, hj, hjε⟩ := hws m (s m) (hs m)
  refine hjε.not_ge ?_
  have h1 : ((w m).re : ℂ) +ᵥ endStrip = endStrip := by
    ext z
    simp [mem_vadd_set_iff_neg_vadd_mem, endStrip]
  have h2 : ((w m).re : ℂ) + (w m).im * Complex.I = w m := Complex.re_add_im (w m)
  have hw' : ((w m).im * Complex.I : ℂ) ∈ endStrip := by simpa [endStrip] using hw m
  have h3 := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (s := endStrip)
    (f := endDifference (u (N m)) (x (N m)) (s m) (stripCylinder i)) j ((w m).re : ℂ)
    ((w m).im * Complex.I)
  rw [h1, h2] at h3
  rw [← h3, funext fun z => endDifference_comp_mul i (u (N m)) (x (N m)) (w m).re (hs m) z]
  have h4 : Complex.exp ((w m).im * Complex.I) ∈ upperHalf ∧
      ‖Complex.exp ((w m).im * Complex.I)‖ = 1 :=
    ⟨by simpa using exp_mem_upperHalf hw' 0, Complex.norm_exp_ofReal_mul_I _⟩
  refine (hC j (f m) D hDo hD0 (hcurve m).contDiffOn _ hw' (by simp) (hKD h4).1 (ε / B)
    fun l hl => hm l (Finset.mem_range.2 (Nat.lt_succ_of_le (hl.trans hj))) _ h4).trans ?_
  refine (mul_le_mul_of_nonneg_right (hB j hj) (div_pos hε hB0).le).trans_eq ?_
  field_simp

/-- The curves in the coordinate of the strip. -/
theorem IsNeckSequence.isBoundedCurve_strip (hu : IsNeckSequence 𝒯 L R i T u x t t')
    (h : IsFamily 𝒯) (n : ℕ) : IsBoundedCurve (T n) L R endStrip
      {w | 0 < neckDepth (t n) (t' n) w} fun w => u n (x n + Complex.exp w) :=
  (hu.isBoundedCurve n).comp_exp (h.apply_apply _ (hu.mem n))

/-- The curve normalised by a translate of the cylinder is the difference from it and an affine
map. -/
theorem scaleFibre_eq_endDifference_add (i : Chord L × Bool) (u : ℂ → Phase) (x : ℝ) {s : ℝ}
    (hs : 0 < s) (w : ℂ) :
    scaleFibre (s * Real.exp ((chordCylinders L).action i / Real.pi * w.re))⁻¹
      (u (x + Complex.exp w)) = endDifference u x s (stripCylinder i) w + (cylinderStart i +
        Complex.imCLM.smulRight
          (((chordCylinders L).action i / Real.pi) • (cylinderStart i).2, (0 : Space)) w) := by
  have h1 := Real.exp_pos ((chordCylinders L).action i / Real.pi * w.re)
  simp only [endDifference, norm_smul, norm_stripCylinder, Real.norm_of_nonneg hs.le]
  rw [stripCylinder_apply]
  refine Prod.ext ?_ ?_
  · simp [flowCylinder, scaleFibre]
    module
  · simp only [flowCylinder, scaleFibre, smul_sub, smul_smul, Prod.snd_add,
      inv_mul_cancel₀ (mul_pos hs h1).ne', one_smul]
    simp

theorem IsNeckSequence.contDiffOn_endDifference (hu : IsNeckSequence 𝒯 L R i T u x t t')
    (h : IsFamily 𝒯) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (endDifference (u n) (x n) s (stripCylinder i)) (neck (t n) (t' n)) := by
  have h1 := (hu.isBoundedCurve_strip h n).contDiffOn
  rw [inter_comm] at h1
  have h2 : ContDiff ℝ ∞ fun w : ℂ =>
      (s * Real.exp ((chordCylinders L).action i / Real.pi * w.re))⁻¹ :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff))).inv
      fun w => (mul_pos hs (Real.exp_pos _)).ne'
  exact ((h1.fst.prodMk (h2.contDiffOn.smul h1.snd)).sub (contDiff_const.add
    (ContinuousLinearMap.contDiff _)).contDiffOn).congr fun w _ =>
      eq_sub_of_add_eq (scaleFibre_eq_endDifference_add i (u n) (x n) hs w).symm

theorem IsNeckSequence.contDiffOn_comp (hu : IsNeckSequence 𝒯 L R i T u x t t') (h : IsFamily 𝒯)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : Phase → F}
    (hΦ : ContDiffOn ℝ ∞ Φ punctured) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun w => Φ (u n (x n + Complex.exp w))) (neck (t n) (t' n)) := by
  have h1 := hu.isBoundedCurve_strip h n
  exact hΦ.comp (h1.contDiffOn.mono fun w hw => ⟨hw.2, hw.1⟩) fun w hw => h1.mapsTo ⟨hw.2, hw.1⟩

/-- **Quantities that do not see the scalings have bounded derivatives on necks.** -/
theorem IsNeckSequence.hasRate_comp (hu : IsNeckSequence 𝒯 L R i T u x t t') (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) {θ : ℝ} (hθ : 1 / 2 < θ) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : Phase → F} (hΦ : ContDiffOn ℝ ∞ Φ punctured)
    (hΦc : ∀ c : ℝ, 0 < c → ∀ y, Φ (scaleFibre c y) = Φ y) (k : ℕ) :
    HasRate t t' θ (fun n w => Φ (u n (x n + Complex.exp w))) k 0 := by
  have hU : UniqueDiffOn ℝ punctured := isOpen_punctured.uniqueDiffOn
  set e := (cylinderStart i).2 with he
  have he1 : ‖e‖ = 1 := i.1.norm_start
  set K : Set Phase := closedBall 0 R ×ˢ closedBall e (1 / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK' : K ⊆ punctured := fun y hy h0 => by
    have h1 := mem_closedBall_iff_norm.1 hy.2
    rw [h0, zero_sub, norm_neg, he1] at h1
    norm_num at h1
  have hb (j : ℕ) : ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ j Φ punctured y‖ ≤ C :=
    hK.exists_bound_of_continuousOn ((hΦ.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hU).mono hK')
  choose C hC using hb
  set A : ℂ →L[ℝ] Phase := Complex.imCLM.smulRight
    (((chordCylinders L).action i / Real.pi) • e, (0 : Space))
  refine ⟨k ! * (∑ j ∈ Finset.range (k + 1), |C j|) * (1 + ‖A‖) ^ k, ?_⟩
  filter_upwards [hu.eventually_exists_le h hL hθ k (half_pos one_pos)] with n hn w hw hd
  obtain ⟨s, hs, hE⟩ := hn w hw hd
  have hd0 : 0 < neckDepth (t n) (t' n) w := (by linarith : 0 < θ).trans_le hd
  have ho := isOpen_neckDepth (t n) (t' n)
  have hS {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℂ → G) (j : ℕ) :
      iteratedFDerivWithin ℝ j g endStrip w = iteratedFDerivWithin ℝ j g (neck (t n) (t' n)) w :=
    (iteratedFDerivWithin_inter_open ho hd0).symm
  have hu' : UniqueDiffOn ℝ (neck (t n) (t' n)) := uniqueDiffOn_endStrip.inter ho
  set f : ℂ → Phase := fun w => endDifference (u n) (x n) s (stripCylinder i) w +
    (cylinderStart i + A w) with hf
  have hfs (w : ℂ) : f w = scaleFibre
      (s * Real.exp ((chordCylinders L).action i / Real.pi * w.re))⁻¹ (u n (x n + Complex.exp w)) :=
    (scaleFibre_eq_endDifference_add i _ _ hs w).symm
  have hpos (w : ℂ) : 0 < (s * Real.exp ((chordCylinders L).action i / Real.pi * w.re))⁻¹ :=
    inv_pos.2 (mul_pos hs (Real.exp_pos _))
  have hfu (w : ℂ) : Φ (u n (x n + Complex.exp w)) = Φ (f w) := by
    rw [hfs, hΦc _ (hpos w)]
  have hcurve := hu.isBoundedCurve_strip h n
  have hmaps : MapsTo f (neck (t n) (t' n)) punctured := fun w hw => by
    rw [hfs]
    exact smul_ne_zero (hpos w).ne' (hcurve.mapsTo ⟨hw.2, hw.1⟩)
  have hfc : ContDiffOn ℝ ∞ f (neck (t n) (t' n)) := (hu.contDiffOn_endDifference h n hs).add
    (contDiff_const.add A.contDiff).contDiffOn
  have hfK : f w ∈ K := by
    constructor
    · rw [hfs, mem_closedBall_zero_iff]
      exact hcurve.norm_le w ⟨hd0, hw⟩
    · rw [mem_closedBall_iff_norm]
      have h1 := (norm_iteratedFDerivWithin_zero (𝕜 := ℝ)).symm.trans_le (hE 0 (Nat.zero_le k))
      refine le_trans ?_ ((_root_.norm_snd_le _).trans h1)
      simp [hf, A, he]
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one, hS, funext hfu]
  refine norm_iteratedFDerivWithin_comp_le hΦ hfc (by exact_mod_cast le_top) hU hu' hmaps
    ⟨hw, hd0⟩ (fun j hj => (hC j _ hfK).trans ?_) fun j hj hjk => ?_
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  · rw [hf, fun_iteratedFDerivWithin_add_apply
      ((hu.contDiffOn_endDifference h n hs _ ⟨hw, hd0⟩).of_le (by exact_mod_cast le_top))
      (contDiff_const.add A.contDiff).contDiffWithinAt hu' ⟨hw, hd0⟩]
    have h1 := hE j hjk
    rw [hS] at h1
    refine (norm_add_le _ _).trans ((add_le_add (h1.trans ?_)
      (FloerAnalysis.norm_iteratedFDerivWithin_affine_le_pow A (cylinderStart i) hu' le_rfl hj
        ⟨hw, hd0⟩)).trans (pow_add_pow_le zero_le_one (norm_nonneg A) (by omega)))
    rw [one_pow]
    norm_num

end KnotContact.Compactness
