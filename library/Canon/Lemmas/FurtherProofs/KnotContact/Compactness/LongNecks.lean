/-
Exponential convergence to cylinders at the ends of a curve.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ExponentialNecks

/-!
# Longer and longer necks

A curve that tends to a cylinder at a point of the real line or at infinity is near cylinders on
longer and longer necks.  So the estimates for necks pass to the end, with the same exponent for all
curves.

## Main results

* `KnotContact.Compactness.IsNeckSetting.exists_endDifference_le`: the estimates at a point of the
  real line and at infinity.
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ} {T : Target}
  {i : Chord L × Bool} {u : ℂ → Phase} {a s : ℝ}

/-- The difference from a cylinder as an affine function of the inverse of its factor. -/
theorem endDifference_flowCylinder {x₀ : Phase} (hx₀ : ‖x₀.2‖ = 1) (A : ℝ) (hs : 0 < s) :
    endDifference u a s (flowCylinder x₀ A) =
      (fun w => ((u (a + Complex.exp w)).1 - (x₀.1 + (w.im / Real.pi * A) • x₀.2), -x₀.2)) +
        s⁻¹ • fun w => ((0, (Real.exp (A / Real.pi * w.re))⁻¹ • (u (a + Complex.exp w)).2) :
          Phase) := by
  funext w
  have he := Real.exp_pos (A / Real.pi * w.re)
  have hn : ‖(s * Real.exp (A / Real.pi * w.re)) • x₀.2‖ = s * Real.exp (A / Real.pi * w.re) := by
    rw [norm_smul, hx₀, mul_one, Real.norm_of_nonneg (mul_pos hs he).le]
  refine Prod.ext (by simp [endDifference, flowCylinder]) ?_
  simp only [endDifference, flowCylinder, hn, smul_sub, smul_smul, Pi.add_apply, Pi.smul_apply,
    Prod.snd_add, Prod.smul_snd]
  rw [inv_mul_cancel₀ (mul_pos hs he).ne', one_smul, mul_inv, sub_eq_neg_add]

/-- The difference from a cylinder and the distance. -/
theorem norm_endDifference_le (u : ℂ → Phase) (a s : ℝ) (U : ℂ → Phase) (w : ℂ) :
    ‖endDifference u a s U w‖ ≤ relDist (u (a + Complex.exp w)) (scaleFibre s (U w)) := by
  have h : ‖(endDifference u a s U w).2‖ =
      ‖(scaleFibre s (U w)).2‖⁻¹ * ‖(u (a + Complex.exp w)).2 - (scaleFibre s (U w)).2‖ := by
    simp [endDifference, scaleFibre, norm_smul]
  refine max_le (le_add_of_nonneg_right (by positivity)) (h.trans_le ?_)
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- Factors of cylinders near one curve at points `m n` have one limit. -/
theorem tendsto_inv_factor {x₀ : Phase} (hx₀ : ‖x₀.2‖ = 1) {A : ℝ} (hs : 0 < s) {σ : ℕ → ℝ}
    (hσ : ∀ n, 0 < σ n) {m : ℕ → ℂ}
    (h1 : Tendsto (fun n => endDifference u a s (flowCylinder x₀ A) (m n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => endDifference u a (σ n) (flowCylinder x₀ A) (m n)) atTop (𝓝 0)) :
    Tendsto (fun n => (σ n)⁻¹) atTop (𝓝 s⁻¹) := by
  set v : ℕ → Space := fun n =>
    (Real.exp (A / Real.pi * (m n).re))⁻¹ • (u (a + Complex.exp (m n))).2
  have e1 (r : ℝ) (hr : 0 < r) (n : ℕ) :
      (endDifference u a r (flowCylinder x₀ A) (m n)).2 = r⁻¹ • v n - x₀.2 := by
    rw [endDifference_flowCylinder hx₀ A hr]
    simp [v, sub_eq_neg_add]
  have h3 : Tendsto (fun n => s⁻¹ * ‖v n‖) atTop (𝓝 1) := by
    have := (h1.snd_nhds.add_const x₀.2).norm
    simpa [e1 s hs, norm_smul, abs_of_pos hs, hx₀] using this
  have h4 : Tendsto (fun n => (σ n)⁻¹ * ‖v n‖) atTop (𝓝 1) := by
    have := (h2.snd_nhds.add_const x₀.2).norm
    simpa [e1 _ (hσ _), norm_smul, abs_of_pos (hσ _), hx₀] using this
  have h5 := (h4.div h3 one_ne_zero).mul_const s⁻¹
  rw [div_one, one_mul] at h5
  refine h5.congr' ((h3.eventually_ne one_ne_zero).mono fun n hn => ?_)
  have : ‖v n‖ ≠ 0 := right_ne_zero_of_mul hn
  simp only [Pi.div_apply]
  field_simp

/-- **Limits of necks.** -/
theorem norm_iteratedFDerivWithin_le_of_necks {x₀ : Phase} (hx₀ : ‖x₀.2‖ = 1) {A : ℝ} (hs : 0 < s)
    {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) {m : ℕ → ℂ}
    (h1 : Tendsto (fun n => endDifference u a s (flowCylinder x₀ A) (m n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => endDifference u a (σ n) (flowCylinder x₀ A) (m n)) atTop (𝓝 0))
    {j : ℕ} {w : ℂ} (hw : w ∈ endStrip)
    (hu : ContDiffWithinAt ℝ j (fun w => u (a + Complex.exp w)) endStrip w) {B : ℕ → ℝ} {b : ℝ}
    (hB : Tendsto B atTop (𝓝 b)) (h : ∀ᶠ n in atTop, ‖iteratedFDerivWithin ℝ j
      (endDifference u a (σ n) (flowCylinder x₀ A)) endStrip w‖ ≤ B n) :
    ‖iteratedFDerivWithin ℝ j (endDifference u a s (flowCylinder x₀ A)) endStrip w‖ ≤ b := by
  have hP : ContDiffWithinAt ℝ j (fun w => ((u (a + Complex.exp w)).1 -
      (x₀.1 + (w.im / Real.pi * A) • x₀.2), -x₀.2)) endStrip w := by
    have him : ContDiff ℝ j fun w : ℂ => x₀.1 + (w.im / Real.pi * A) • x₀.2 :=
      contDiff_const.add (((Complex.imCLM.contDiff.div_const _).mul contDiff_const).smul
        contDiff_const)
    exact (hu.fst.sub him.contDiffWithinAt).prodMk contDiffWithinAt_const
  have hQ : ContDiffWithinAt ℝ j (fun w => ((0, (Real.exp (A / Real.pi * w.re))⁻¹ •
      (u (a + Complex.exp w)).2) : Phase)) endStrip w := by
    have hre : ContDiff ℝ j fun w : ℂ => (Real.exp (A / Real.pi * w.re))⁻¹ :=
      (contDiff_const.mul Complex.reCLM.contDiff).exp.inv fun w => (Real.exp_pos _).ne'
    exact contDiffWithinAt_const.prodMk (hre.contDiffWithinAt.smul hu.snd)
  have hS := uniqueDiffOn_endStrip
  have key (r : ℝ) (hr : 0 < r) := (congrArg (fun f => iteratedFDerivWithin ℝ j f endStrip w)
    (endDifference_flowCylinder (u := u) (a := a) hx₀ A hr)).trans
      ((iteratedFDerivWithin_add_apply hP (hQ.const_smul r⁻¹) hS hw).trans
        (congrArg _ (iteratedFDerivWithin_const_smul_apply (a := r⁻¹) hQ hS hw)))
  have hlim := ((tendsto_inv_factor hx₀ hs hσ h1 h2).smul_const
    (iteratedFDerivWithin ℝ j (fun w => ((0, (Real.exp (A / Real.pi * w.re))⁻¹ •
      (u (a + Complex.exp w)).2) : Phase)) endStrip w)).const_add
    (iteratedFDerivWithin ℝ j (fun w => ((u (a + Complex.exp w)).1 -
      (x₀.1 + (w.im / Real.pi * A) • x₀.2), -x₀.2)) endStrip w)
  rw [key s hs]
  exact le_of_tendsto_of_tendsto hlim.norm hB (h.mono fun n hn => by rwa [key _ (hσ n)] at hn)

/-- The estimate on longer and longer necks passes to the limit. -/
theorem norm_iteratedFDerivWithin_le_of_long {x₀ : Phase} (hx₀ : ‖x₀.2‖ = 1) {A : ℝ} (hs : 0 < s)
    {t t' : ℕ → ℝ} (ht : Tendsto (fun n => t' n - t n) atTop atTop) {k : ℕ} {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, ∃ σ : ℝ, 0 < σ ∧ ∀ j ≤ k, ∀ w ∈ endStrip, t n + 1 ≤ w.re → w.re ≤ t' n - 1 →
      ‖iteratedFDerivWithin ℝ j (endDifference u a σ (flowCylinder x₀ A)) endStrip w‖ ≤
        ε * (Real.exp (-δ * (w.re - t n)) + Real.exp (-δ * (t' n - w.re))))
    (hm : Tendsto (fun n => endDifference u a s (flowCylinder x₀ A) (((t n + t' n) / 2 : ℝ) : ℂ))
      atTop (𝓝 0)) {j : ℕ} (hj : j ≤ k) {w : ℂ} (hw : w ∈ endStrip)
    (hu : ContDiffWithinAt ℝ j (fun w => u (a + Complex.exp w)) endStrip w)
    (hwt : ∀ᶠ n in atTop, t n + 1 ≤ w.re ∧ w.re ≤ t' n - 1) {b : ℝ} (hb : Tendsto (fun n =>
      ε * (Real.exp (-δ * (w.re - t n)) + Real.exp (-δ * (t' n - w.re)))) atTop (𝓝 b)) :
    ‖iteratedFDerivWithin ℝ j (endDifference u a s (flowCylinder x₀ A)) endStrip w‖ ≤ b := by
  choose σ hσ hσb using h
  refine norm_iteratedFDerivWithin_le_of_necks hx₀ hs hσ hm ?_ hw hu hb
    (hwt.mono fun n hn => hσb n j hj w hw hn.1 hn.2)
  have h0 : Tendsto (fun n => ε * (2 * Real.exp (-(δ / 2) * (t' n - t n)))) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg
      (neg_neg_of_pos (half_pos hδ)))).const_mul 2).const_mul ε
    simpa using this
  refine squeeze_zero_norm' ((ht.eventually_ge_atTop 2).mono fun n hn => ?_) h0
  have h1 := hσb n 0 (Nat.zero_le k) (((t n + t' n) / 2 : ℝ) : ℂ)
    ⟨by simp, by simp [Real.pi_pos.le]⟩
    (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)
  rw [norm_iteratedFDerivWithin_zero, Complex.ofReal_re] at h1
  refine h1.trans_eq ?_
  rw [two_mul]
  congr 3 <;> ring

/-- A curve in the coordinate of a strip. -/
theorem IsCurve.contDiffWithinAt_exp {J : Phase → Phase →L[ℝ] Phase} {D : Set ℂ}
    (hu : IsCurve J L upperHalf D u) {w : ℂ} (hw : w ∈ endStrip) (h : a + Complex.exp w ∈ D) :
    ContDiffWithinAt ℝ ∞ (fun w => u (a + Complex.exp w)) endStrip w :=
  ((hu.contDiffOn _ ⟨h, exp_mem_upperHalf hw a⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hu.isOpen.mem_nhds h)) self_mem_nhdsWithin)).comp w
      (contDiff_const.add Complex.contDiff_exp).contDiffWithinAt fun _ hv => exp_mem_upperHalf hv a

/-- The difference from a cylinder at points of the positive half line. -/
theorem tendsto_endDifference {l : Filter ℂ} (h : Tendsto (fun z =>
    relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a)))) l (𝓝 0)) {m : ℕ → ℝ}
    (hm : Tendsto (fun n => (a + Complex.exp (m n) : ℂ)) atTop l) :
    Tendsto (fun n => endDifference u a s (stripCylinder i) (m n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => (norm_endDifference_le u a s _ _).trans_eq ?_) (h.comp hm)
  have h1 : (chordCylinders L).map i (a + Complex.exp (m n) - a) = stripCylinder i (m n) := by
    rw [add_sub_cancel_left]
    change stripCylinder i (halfLog _) = _
    rw [halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
  simp only [Function.comp_apply, h1]

/-- **The estimate at an end.**  Curves near the cylinder over a nondegenerate chord that tend to
it, at a point of the real line or at infinity, do so exponentially, with one exponent. -/
theorem IsNeckSetting.exists_endDifference_le {𝒯 : Set Target} {r : ℝ}
    (hN : IsNeckSetting 𝒯 L R i r) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (s t : ℝ), 0 < s →
      (∀ a : ℝ, IsBoundedCurve T L R upperHalf (ball (a : ℂ) (Real.exp t) \ {(a : ℂ)}) u →
        (∀ z ∈ upperHalf, z ≠ a → ‖z - a‖ < Real.exp t →
          relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))) ≤ η) →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))))
          (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) →
        ∀ j ≤ k, ∀ w ∈ endStrip, w.re ≤ t - 1 →
          ‖iteratedFDerivWithin ℝ j (endDifference u a s (stripCylinder i)) endStrip w‖ ≤
            ε * Real.exp (-(r / 96) * (t - w.re))) ∧
      (IsBoundedCurve T L R upperHalf (closedBall 0 (Real.exp t))ᶜ u →
        (∀ z ∈ upperHalf, Real.exp t < ‖z‖ →
          relDist (u z) (scaleFibre s ((chordCylinders L).map i z)) ≤ η) →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i z)))
          (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) →
        ∀ j ≤ k, ∀ w ∈ endStrip, t + 1 ≤ w.re →
          ‖iteratedFDerivWithin ℝ j (endDifference u 0 s (stripCylinder i)) endStrip w‖ ≤
            ε * Real.exp (-(r / 96) * (w.re - t))) := by
  obtain ⟨η, hη, h⟩ := hN.exists_iteratedFDerivWithin_endDifference_le k hε
  obtain ⟨δ, hδ'⟩ : ∃ δ, r / 96 = δ := ⟨_, rfl⟩
  have hδ : 0 < δ := hδ' ▸ div_pos hN.pos (by norm_num)
  rw [hδ'] at h ⊢
  have hx₀ : ‖(bif i.2 then reebFlow i.1.length i.1.start else i.1.start).2‖ = 1 := by
    cases i.2 <;> exact i.1.norm_start
  have hopen (b b' : ℝ) (c : ℂ) : IsOpen {z : ℂ | b < ‖z - c‖ ∧ ‖z - c‖ < b'} :=
    (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-δ * (1 + n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_left _ 1
      tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hδ))
  refine ⟨η, hη, fun T hT u s t hs => ⟨fun a hu hnear hlim j hj w hw hwt => ?_,
    fun hu hnear hlim j hj w hw hwt => ?_⟩⟩
  · have h' := fun n : ℕ => h T hT u a (w.re - 1 - n) t (by linarith [n.cast_nonneg (α := ℝ)])
      (hu.mono (hopen _ _ _) fun z hz => ⟨mem_ball_iff_norm.2 hz.2, fun h0 =>
        (Real.exp_pos _).not_ge (hz.1.le.trans_eq (by rw [h0, sub_self, norm_zero]))⟩)
      fun τ _ hτ => ⟨s, hs, fun z hz h1 h2 => hnear z hz (fun h0 => (Real.exp_pos τ).not_ge
        (h1.trans_eq (by rw [h0, sub_self, norm_zero]))) (h2.trans_lt (Real.exp_lt_exp.2 hτ))⟩
    have hat : Tendsto (fun n : ℕ => t - (w.re - 1 - n)) atTop atTop :=
      (tendsto_atTop_add_const_left _ (t - w.re + 1) tendsto_natCast_atTop_atTop).congr fun n => by
        ring
    have hbot : Tendsto (fun n : ℕ => (w.re - 1 - n + t) / 2) atTop atBot :=
      (tendsto_atBot_add_const_left _ t (hat.const_mul_atTop_of_neg
        (neg_neg_of_pos one_half_pos))).congr fun n => by ring
    have hm := tendsto_endDifference hlim (m := fun n : ℕ => (w.re - 1 - n + t) / 2) <| by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ⟨exp_mem_upperHalf ?_ a, by simp⟩⟩
      · simpa using ((Complex.continuous_ofReal.tendsto 0).comp
          (Real.tendsto_exp_atBot.comp hbot)).const_add (a : ℂ)
      · exact ⟨by simp, by simp [Real.pi_pos.le]⟩
    rw [stripCylinder_eq] at h' hm ⊢
    refine norm_iteratedFDerivWithin_le_of_long hx₀ hs hat hδ h' hm hj hw
      ((hu.toIsCurve.contDiffWithinAt_exp hw ⟨?_, by simp⟩).of_le (by exact_mod_cast le_top))
      (.of_forall fun n => ⟨by linarith [n.cast_nonneg (α := ℝ)], hwt⟩) ?_
    · rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp, Real.exp_lt_exp]
      linarith
    · have := (hexp.add_const (Real.exp (-δ * (t - w.re)))).const_mul ε
      rw [zero_add] at this
      exact this.congr fun n => by ring_nf
  · have h' := fun n : ℕ => h T hT u 0 t (w.re + 1 + n) (by linarith [n.cast_nonneg (α := ℝ)])
      (hu.mono (hopen _ _ _) fun z hz => by simpa using hz.1)
      fun τ hτ _ => ⟨s, hs, fun z hz h1 h2 => by
        simpa using hnear z hz ((Real.exp_lt_exp.2 hτ).trans_le (by simpa using h1))⟩
    have hat : Tendsto (fun n : ℕ => w.re + 1 + n - t) atTop atTop :=
      (tendsto_atTop_add_const_left _ (w.re + 1 - t) tendsto_natCast_atTop_atTop).congr fun n => by
        ring
    have hm := tendsto_endDifference (a := 0) (i := i) (by simpa using hlim)
      (m := fun n : ℕ => (t + (w.re + 1 + n)) / 2) <| by
      have htop : Tendsto (fun n : ℕ => (t + (w.re + 1 + n)) / 2) atTop atTop :=
        (tendsto_atTop_add_const_left _ t (hat.atTop_mul_const one_half_pos)).congr fun n => by ring
      refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_,
        tendsto_principal.2 (.of_forall fun n => exp_mem_upperHalf ?_ 0)⟩
      · simpa [Complex.norm_exp] using htop
      · exact ⟨by simp, by simp [Real.pi_pos.le]⟩
    rw [stripCylinder_eq] at h' hm ⊢
    refine norm_iteratedFDerivWithin_le_of_long hx₀ hs hat hδ h' hm hj hw
      ((hu.toIsCurve.contDiffWithinAt_exp hw ?_).of_le (by exact_mod_cast le_top))
      (.of_forall fun n => ⟨hwt, by linarith [n.cast_nonneg (α := ℝ)]⟩) ?_
    · rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.ofReal_zero, zero_add, Complex.norm_exp,
        Real.exp_le_exp]
      linarith
    · have := (hexp.const_add (Real.exp (-δ * (w.re - t)))).const_mul ε
      rw [add_zero] at this
      exact this.congr fun n => by ring_nf

/-- The estimate for one cylindrical structure. -/
theorem exists_endDifference_le (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hi : i.1.IsNondegenerate) (R : ℝ) :
    ∃ δ > 0, ∀ (k : ℕ), ∀ ε > 0, ∃ η > 0, ∀ T ∈ cylindricalTargets J, ∀ (u : ℂ → Phase) (s t : ℝ),
      0 < s →
      (∀ a : ℝ, IsBoundedCurve T L R upperHalf (ball (a : ℂ) (Real.exp t) \ {(a : ℂ)}) u →
        (∀ z ∈ upperHalf, z ≠ a → ‖z - a‖ < Real.exp t →
          relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))) ≤ η) →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))))
          (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) →
        ∀ j ≤ k, ∀ w ∈ endStrip, w.re ≤ t - 1 →
          ‖iteratedFDerivWithin ℝ j (endDifference u a s (stripCylinder i)) endStrip w‖ ≤
            ε * Real.exp (-δ * (t - w.re))) ∧
      (IsBoundedCurve T L R upperHalf (closedBall 0 (Real.exp t))ᶜ u →
        (∀ z ∈ upperHalf, Real.exp t < ‖z‖ →
          relDist (u z) (scaleFibre s ((chordCylinders L).map i z)) ≤ η) →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i z)))
          (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) →
        ∀ j ≤ k, ∀ w ∈ endStrip, t + 1 ≤ w.re →
          ‖iteratedFDerivWithin ℝ j (endDifference u 0 s (stripCylinder i)) endStrip w‖ ≤
            ε * Real.exp (-δ * (w.re - t))) := by
  obtain ⟨r, hN⟩ := (isFamily_cylindricalTargets hJ).exists_isNeckSetting (fun _ hT => ⟨J, hJ, hT⟩)
    hL hi R
  exact ⟨r / 96, div_pos hN.pos (by norm_num), fun k ε hε => hN.exists_endDifference_le k hε⟩

end KnotContact.Compactness

end
