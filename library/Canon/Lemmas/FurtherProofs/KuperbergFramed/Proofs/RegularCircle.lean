/-
A smooth circle whose velocity vanishes at one point, on a smooth arc, with a regular parameter.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Regular parameters

A closed curve may be a smooth map whose velocity vanishes at one point, though its image is a
smooth circle. It then has a parameter in which it is a smooth embedding, and this changes nothing
off a small arc about the point.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSmoothEmbedding_of_arc`: the new parameter.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

/-- An increasing smooth function whose derivative vanishes at most at zero is changed near zero to
one without critical points. -/
theorem exists_regular_of_strictMonoOn {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Ioo (-r) r)) (hmono : StrictMonoOn w (Ioo (-r) r))
    (hd : ∀ s ∈ Ioo (-r) r, s ≠ 0 → deriv w s ≠ 0) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ ∞ v (Ioo (-r) r) ∧ StrictMonoOn v (Ioo (-r) r) ∧
      (∀ s ∈ Ioo (-r) r, deriv v s ≠ 0) ∧ ∀ s, r / 2 ≤ |s| → v s = w s := by
  let β : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set k : ℝ → ℝ := fun s => s * β s with hk
  have hks : ContDiff ℝ ∞ k := contDiff_id.mul β.contDiff
  have hk0 : ∀ s, r / 2 ≤ |s| → k s = 0 := fun s hs => by
    rw [hk]
    show s * β s = 0
    rw [β.zero_of_le_dist (by simpa using hs), mul_zero]
  have hnn : ∀ s ∈ Ioo (-r) r, 0 ≤ deriv w s := fun s hs =>
    (hmono.monotoneOn.mono Subset.rfl).derivWithin_nonneg.trans_eq
      (derivWithin_of_isOpen isOpen_Ioo hs)
  have hpos : ∀ s ∈ Ioo (-r) r, s ≠ 0 → 0 < deriv w s := fun s hs h0 =>
    (hnn s hs).lt_of_ne (hd s hs h0).symm
  -- bounds on the compact ring
  have hwc : ContinuousOn (deriv w) (Ioo (-r) r) :=
    hw.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ s, r / 4 ≤ |s| → |s| ≤ r / 2 → m ≤ deriv w s := by
    have hK : IsCompact {s : ℝ | r / 4 ≤ |s| ∧ |s| ≤ r / 2} :=
      (isCompact_Icc (a := -(r / 2)) (b := r / 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_abs).inter
          (isClosed_le continuous_abs continuous_const)) fun s hs => abs_le.1 hs.2
    have hsub : {s : ℝ | r / 4 ≤ |s| ∧ |s| ≤ r / 2} ⊆ Ioo (-r) r := fun s hs =>
      abs_lt.1 (hs.2.trans_lt (by linarith))
    obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn ⟨r / 4, by
      rw [mem_ofPred_eq, abs_of_pos (by positivity)]
      exact ⟨le_rfl, by linarith⟩⟩ (hwc.mono hsub)
    exact ⟨deriv w s₀, hpos s₀ (hsub hs₀) fun h => by simp [h] at hs₀; linarith [hs₀.1],
      fun s h1 h2 => hmin ⟨h1, h2⟩⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ s, |s| ≤ r / 2 → |deriv k s| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(r / 2)) (b := r / 2)).exists_bound_of_continuousOn
      (hks.continuous_deriv (by simp)).continuousOn
    exact ⟨B, fun s hs => hB s (abs_le.1 hs)⟩
  set η : ℝ := m / (|B| + 1) / 2 with hη
  have hB0 : 0 < |B| + 1 := by positivity
  have hη0 : 0 < η := by positivity
  have hηB : η * (|B| + 1) < m := by
    rw [hη]
    field_simp
    linarith
  have hdw : ∀ s ∈ Ioo (-r) r, DifferentiableAt ℝ w s := fun s hs =>
    (hw.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hdv : ∀ s ∈ Ioo (-r) r, deriv (fun s => w s + η * k s) s = deriv w s + η * deriv k s :=
    fun s hs => ((hdw s hs).hasDerivAt.add
      ((hks.differentiable (by simp) s).hasDerivAt.const_mul η)).deriv
  have hvpos : ∀ s ∈ Ioo (-r) r, 0 < deriv (fun s => w s + η * k s) s := fun s hs => by
    rw [hdv s hs]
    rcases lt_or_ge |s| (r / 4) with h1 | h1
    · have hk1 : deriv k s = 1 := by
        have hev : k =ᶠ[𝓝 s] id := by
          filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h1] with t ht
          show t * β t = t
          rw [β.one_of_mem_closedBall (by simpa using ht.le), mul_one]
        rw [hev.deriv_eq, deriv_id]
      rw [hk1, mul_one]
      linarith [hnn s hs]
    · rcases le_or_gt |s| (r / 2) with h2 | h2
      · have h3 := hB s h2
        have h4 := neg_abs_le (deriv k s)
        have h5 : η * |deriv k s| ≤ η * |B| :=
          mul_le_mul_of_nonneg_left (h3.trans (le_abs_self B)) hη0.le
        have h6 : -(η * |deriv k s|) ≤ η * deriv k s := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left h4 hη0.le
        linarith [hm' s h1 h2, mul_add η |B| 1]
      · have hk1 : deriv k s = 0 := by
          have hev : k =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt h2]
              with t ht using hk0 t ht.le
          rw [hev.deriv_eq, deriv_const]
        rw [hk1, mul_zero, add_zero]
        exact hpos s hs fun h => by simp [h] at h1; linarith
  have hvs : ContDiffOn ℝ ∞ (fun s => w s + η * k s) (Ioo (-r) r) :=
    hw.add (contDiff_const.mul hks).contDiffOn
  refine ⟨fun s => w s + η * k s, hvs, ?_, fun s hs => (hvpos s hs).ne', fun s hs => by
    simp [hk0 s hs]⟩
  exact strictMonoOn_of_deriv_pos (convex_Ioo _ _) hvs.continuousOn fun s hs =>
    hvpos s (by rwa [interior_Ioo] at hs)

/-- An injective smooth function whose derivative vanishes at most at zero is changed near zero to
one without critical points and with the same values. -/
theorem exists_regular_of_injOn {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Ioo (-r) r)) (hinj : InjOn w (Ioo (-r) r))
    (hd : ∀ s ∈ Ioo (-r) r, s ≠ 0 → deriv w s ≠ 0) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ ∞ v (Ioo (-r) r) ∧ InjOn v (Ioo (-r) r) ∧
      (∀ s ∈ Ioo (-r) r, deriv v s ≠ 0) ∧ (∀ s, r / 2 ≤ |s| → v s = w s) ∧
      v '' Ioo (-r) r = w '' Ioo (-r) r := by
  wlog hmono : StrictMonoOn w (Ioo (-r) r) generalizing w
  · have hanti := (hw.continuousOn.strictMonoOn_of_injOn_Ioo (by linarith) hinj).resolve_left hmono
    obtain ⟨v, h1, h2, h3, h4, h5⟩ := this (w := -w) hw.neg (neg_injective.injOn.comp hinj
      (mapsTo_univ _ _)) (fun s hs h0 => by
        rw [deriv.neg']
        exact neg_ne_zero.2 (hd s hs h0)) hanti.neg
    refine ⟨-v, h1.neg, neg_injective.injOn.comp h2 (mapsTo_univ _ _), fun s hs => ?_,
      fun s hs => by rw [Pi.neg_apply, h4 s hs, Pi.neg_apply, neg_neg], ?_⟩
    · rw [deriv.neg']
      exact neg_ne_zero.2 (h3 s hs)
    · have h6 : ∀ u : ℝ → ℝ, (-u) '' Ioo (-r) r = -(u '' Ioo (-r) r) := fun u => by
        rw [← image_neg_eq_neg, image_image]
        rfl
      rw [h6, h5, h6, neg_neg]
  obtain ⟨v, hv, hvm, hvd, hvw⟩ := exists_regular_of_strictMonoOn hr hw hmono hd
  refine ⟨v, hv, hvm.injOn, hvd, hvw, ?_⟩
  have key : ∀ {u u' : ℝ → ℝ}, StrictMonoOn u (Ioo (-r) r) → ContinuousOn u' (Ioo (-r) r) →
      (∀ s, r / 2 ≤ |s| → u s = u' s) → u '' Ioo (-r) r ⊆ u' '' Ioo (-r) r := by
    rintro u u' hu hu' he _ ⟨s, hs, rfl⟩
    rcases le_or_gt (r / 2) |s| with h | h
    · exact ⟨s, hs, (he s h).symm⟩
    have h1 := abs_lt.1 h
    have hl : -(r / 2) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    have hr' : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    have hsub : Icc (-(r / 2)) (r / 2) ⊆ Ioo (-r) r := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨t, ht, he'⟩ := intermediate_value_Icc (by linarith) (hu'.mono hsub)
      (show u s ∈ Icc (u' (-(r / 2))) (u' (r / 2)) by
        rw [← he _ (by rw [abs_neg, abs_of_pos (by positivity)]),
          ← he _ (by rw [abs_of_pos (by positivity)])]
        exact ⟨(hu hl hs h1.1).le, (hu hs hr' h1.2).le⟩)
    exact ⟨t, hsub ht, he'⟩
  exact (key hvm hw.continuousOn hvw).antisymm
    (key hmono hv.continuousOn fun s hs => (hvw s hs).symm)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {c : Circle → M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a periodic curve is periodic. -/
theorem mfderiv_add_ne_zero {A : ℝ → M} {τ s : ℝ} (hA : ∀ t, A (t + τ) = A t)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) A (s + τ))
    (h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) A s ≠ 0) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) A (s + τ) ≠ 0 := fun h0 => by
  have h2 := HasMFDerivAt.comp (g := A) (f := fun t : ℝ => t + τ) s hd.hasMFDerivAt
    ((contDiff_id.add contDiff_const).contMDiff.mdifferentiableAt (n := ∞)
      (by simp)).hasMFDerivAt
  rw [show A ∘ (fun t => t + τ) = A from funext hA] at h2
  refine h (h2.mfderiv.trans ?_)
  rw [h0]
  exact ContinuousLinearMap.zero_comp _

/-- **Regular parameters.** A simple closed curve, smooth and with a velocity off its base point,
which near the base point runs on a smooth arc, has the image of a smoothly embedded circle that
agrees with it off a given arc about the base point. -/
theorem exists_isSmoothEmbedding_of_arc (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s))
    (hv : ∀ s ∈ Ioo 0 (2 * π), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) s ≠ 0)
    {ρ : ℝ → M} {w : ℝ → ℝ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hw : ContDiffOn ℝ ∞ w (Ioo (-r₀) r₀))
    (hρ : ∀ s ∈ Ioo (-r₀) r₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ ρ (w s) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ρ (w s) ≠ 0)
    (hρw : ∀ s ∈ Ioo (-r₀) r₀, c (Circle.exp s) = ρ (w s)) :
    ∃ a : Circle → M, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a ∧ range a = range c ∧
      ∀ z : Circle, δ ≤ |Complex.arg z| → a z = c z := by
  classical
  set γ : ℝ → M := fun s => c (Circle.exp s) with hγ
  have hπ := Real.pi_pos
  -- a small arc
  set r : ℝ := min r₀ (min δ 1) with hrdef
  have hr : 0 < r := by positivity
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Ioo (-r) r ⊆ Ioo (-r₀) r₀ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hγρ : ∀ s, |s| < r → ρ (w s) = γ s := fun s hs => (hρw s (hsub (abs_lt.1 hs))).symm
  have hexp : ∀ {s t : ℝ}, |s| ≤ π → |t| < π → γ s = γ t → s = t := fun {s t} hs ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj h)
    have h2 := abs_le.1 hs
    have h3 := abs_lt.1 ht
    have h4 : m = 0 := by
      have h5 : (-1 : ℝ) < m := by
        by_contra h6
        nlinarith [not_lt.1 h6]
      have h6 : (m : ℝ) < 1 := by
        by_contra h6
        nlinarith [not_lt.1 h6]
      have h7 : (-1 : ℤ) < m := by exact_mod_cast h5
      have h8 : m < 1 := by exact_mod_cast h6
      omega
    rw [hm, h4]
    simp
  have hws : ContDiffOn ℝ ∞ w (Ioo (-r) r) := hw.mono hsub
  have hwi : InjOn w (Ioo (-r) r) := fun s hs t ht h => by
    refine hexp ((abs_lt.2 hs).le.trans (by linarith [Real.two_le_pi]))
      ((abs_lt.2 ht).trans (by linarith [Real.two_le_pi])) ?_
    rw [← hγρ s (abs_lt.2 hs), ← hγρ t (abs_lt.2 ht), h]
  have hv' : ∀ s, |s| ≤ π → s ≠ 0 → mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s ≠ 0 := fun s hs h0 => by
    have h2 := abs_le.1 hs
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · have h4 := mfderiv_add_ne_zero (A := γ) (τ := -(2 * π)) (s := s + 2 * π)
        (fun t => congrArg c (by rw [← sub_eq_add_neg, Circle.exp_sub_two_pi]))
        (hc.mdifferentiable (by simp) _) (hv _ ⟨by linarith, by linarith⟩)
      rwa [add_neg_cancel_right] at h4
    · exact hv s ⟨h3, by linarith⟩
  have hwd : ∀ s ∈ Ioo (-r) r, s ≠ 0 → deriv w s ≠ 0 := fun s hs h0 hd => by
    refine hv' s ((abs_lt.2 hs).le.trans (by linarith [Real.two_le_pi])) h0 ?_
    have hws' : DifferentiableAt ℝ w s :=
      (hws.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
    have h2 : HasFDerivAt w (0 : ℝ →L[ℝ] ℝ) s := by
      have h3 := hws'.hasDerivAt.hasFDerivAt
      rw [hd] at h3
      exact h3.congr_fderiv (by ext; simp)
    have h4 : ρ ∘ w =ᶠ[𝓝 s] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hγρ t (abs_lt.2 ht)
    have h5 := HasMFDerivAt.comp (g := ρ) (f := w) s
      ((hρ s (hsub hs)).1.mdifferentiableAt (by simp)).hasMFDerivAt h2.hasMFDerivAt
    refine (h5.congr_of_eventuallyEq h4.symm).mfderiv.trans ?_
    exact ContinuousLinearMap.comp_zero _
  obtain ⟨v, hvs, hvi, hvd, hvw, him⟩ := exists_regular_of_injOn hr hws hwi hwd
  have hvmem : ∀ s, |s| < r → ∃ t, |t| < r ∧ v s = w t := fun s hs => by
    obtain ⟨t, ht, h⟩ := him.le (mem_image_of_mem v (abs_lt.1 hs))
    exact ⟨t, abs_lt.2 ht, h.symm⟩
  set a : Circle → M := fun z =>
    if |Complex.arg z| < r then ρ (v (Complex.arg z)) else c z with ha
  have hac : ∀ z : Circle, r / 2 ≤ |Complex.arg z| → a z = c z := fun z hz => by
    by_cases h : |Complex.arg z| < r
    · rw [ha]
      simp only [if_pos h]
      rw [hvw _ hz, hγρ _ h]
      exact congrArg c (Circle.exp_arg z)
    · exact if_neg h
  have hain : ∀ z : Circle, |Complex.arg z| < r →
      ∃ t, |t| < r ∧ v (Complex.arg z) = w t ∧ a z = γ t := fun z hz => by
    obtain ⟨t, ht, h⟩ := hvmem _ hz
    exact ⟨t, ht, h, (if_pos hz).trans (by rw [h, hγρ t ht])⟩
  have hlt : ∀ {t : ℝ}, |t| < r → |t| < π := fun h => h.trans (by linarith [Real.two_le_pi])
  have hargπ : ∀ z : Circle, |Complex.arg z| ≤ π := fun z => Complex.abs_arg_le_pi _
  have hγarg : ∀ z : Circle, γ (Complex.arg z) = c z := fun z => congrArg c (Circle.exp_arg z)
  have hai : Injective a := by
    have key : ∀ z z' : Circle, |Complex.arg z| < r → a z = a z' → z = z' := fun z z' hz h => by
      obtain ⟨t, ht, hvt, hat⟩ := hain z hz
      by_cases hz' : |Complex.arg z'| < r
      · obtain ⟨t', ht', hvt', hat'⟩ := hain z' hz'
        have h2 := hexp (hlt ht).le (hlt ht') (hat.symm.trans (h.trans hat'))
        exact Circle.injective_arg (hvi (abs_lt.1 hz) (abs_lt.1 hz') (by rw [hvt, hvt', h2]))
      · have h2 := hexp (hargπ z') (hlt ht)
          ((hγarg z').trans ((if_neg hz').symm.trans (h.symm.trans hat)))
        exact absurd (h2 ▸ ht) hz'
    intro z z' h
    by_cases hz : |Complex.arg z| < r
    · exact key z z' hz h
    by_cases hz' : |Complex.arg z'| < r
    · exact (key z' z hz' h.symm).symm
    · exact hinj ((if_neg hz).symm.trans (h.trans (if_neg hz')))
  have har : range a = range c := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      by_cases hz : |Complex.arg z| < r
      · obtain ⟨t, -, -, hat⟩ := hain z hz
        exact ⟨Circle.exp t, hat.symm⟩
      · exact ⟨z, (if_neg hz).symm⟩
    · rintro _ ⟨z, rfl⟩
      by_cases hz : |Complex.arg z| < r
      · obtain ⟨t, ht, hvt⟩ := him.ge (mem_image_of_mem w (abs_lt.1 hz))
        have ht' := abs_lt.2 ht
        have h2 : Complex.arg (Circle.exp t) = t :=
          Circle.arg_exp (abs_lt.1 (hlt ht')).1 (abs_lt.1 (hlt ht')).2.le
        refine ⟨Circle.exp t, (if_pos (by rwa [h2])).trans ?_⟩
        rw [h2, hvt, hγρ _ hz, hγarg]
      · exact ⟨z, if_neg hz⟩
  -- the new circle is smooth and has a velocity
  have hsm : ∀ s, |s| ≤ π → ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a ∘ Circle.exp) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (a ∘ Circle.exp) s ≠ 0 := by
    intro s hs
    rcases lt_or_ge |s| r with h | h
    · have hev : a ∘ Circle.exp =ᶠ[𝓝 s] ρ ∘ v := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 h)] with t ht
        have ht' := abs_lt.2 ht
        have h2 : Complex.arg (Circle.exp t) = t :=
          Circle.arg_exp (abs_lt.1 (hlt ht')).1 (abs_lt.1 (hlt ht')).2.le
        rw [comp_apply, ha]
        simp only [h2, if_pos ht', comp_apply]
      have hvs' : ContDiffAt ℝ ∞ v s := hvs.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 h))
      obtain ⟨h2, h3⟩ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ ρ (v s) ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ρ (v s) ≠ 0 := by
        obtain ⟨t, ht, hvt⟩ := hvmem s h
        rw [hvt]
        exact hρ t (hsub (abs_lt.1 ht))
      refine ⟨(h2.comp s hvs'.contMDiffAt).congr_of_eventuallyEq hev, fun h0 => h3 ?_⟩
      have h4 := HasMFDerivAt.comp (g := ρ) (f := v) s (h2.mdifferentiableAt (by simp)).hasMFDerivAt
        (hvs'.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasMFDerivAt
      have h5 := (h4.congr_of_eventuallyEq hev).mfderiv
      rw [h0] at h5
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ρ (v s)
      have h6 : L (deriv v s) = 0 := by
        have h7 : (0 : EuclideanSpace ℝ (Fin 3)) = L ((1 : ℝ) • deriv v s) :=
          DFunLike.congr_fun h5 (1 : ℝ)
        rw [h7, one_smul]
      show L = 0
      refine ContinuousLinearMap.ext fun t => ?_
      rw [← div_mul_cancel₀ t (hvd s (abs_lt.1 h)), ← smul_eq_mul, map_smul, h6, smul_zero]
      rfl
    · have hcos : Real.cos s < Real.cos (r / 2) := by
        rw [← Real.cos_abs s]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hs (by linarith)
      have hev : a ∘ Circle.exp =ᶠ[𝓝 s] γ := by
        filter_upwards [Real.continuous_cos.continuousAt.eventually_lt continuousAt_const hcos]
          with t ht
        refine hac _ (not_lt.1 fun h2 => ht.not_ge ?_)
        have h3 : Real.cos t = Real.cos (Complex.arg (Circle.exp t)) := by
          have h4 := congrArg (fun z : Circle => (z : ℂ).re) (Circle.exp_arg (Circle.exp t))
          simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using h4.symm
        rw [h3, ← Real.cos_abs (Complex.arg _)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) h2.le
      refine ⟨(hc s).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      exact hv' s hs fun h0 => by simp [h0] at h; linarith
  have hall : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a ∘ Circle.exp) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (a ∘ Circle.exp) s ≠ 0 := by
    intro s
    obtain ⟨h2, h3⟩ := hsm (Complex.arg (Circle.exp s)) (hargπ _)
    set s₁ := Complex.arg (Circle.exp s) with hs₁
    have hτ : Circle.exp (s - s₁) = 1 := by
      rw [Circle.exp_sub, hs₁, Circle.exp_arg, div_self']
    have hper : ∀ t, (a ∘ Circle.exp) (t + (s - s₁)) = (a ∘ Circle.exp) t := fun t => by
      rw [comp_apply, Circle.exp_add, hτ, mul_one, comp_apply]
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a ∘ Circle.exp) s := by
      have h5 : (a ∘ Circle.exp) ∘ (fun t => t - (s - s₁)) = a ∘ Circle.exp := funext fun t => by
        rw [comp_apply, ← hper, sub_add_cancel]
      rw [← h5]
      exact ContMDiffAt.comp s (by simpa using h2)
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine ⟨h4, ?_⟩
    have h5 := mfderiv_add_ne_zero (s := s₁) hper (by
      rw [add_sub_cancel]
      exact h4.mdifferentiableAt (by simp)) h3
    rwa [add_sub_cancel] at h5
  refine ⟨a, ?_, har, fun z hz => hac z (by linarith)⟩
  have h := Manifold.isSmoothEmbedding_circleDescent (γ := a ∘ Circle.exp) (by simp)
    (fun s => (hall s).1) (Circle.periodic_exp.comp a) (fun s => (hall s).2) fun s t hst => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hai hst)
      exact ⟨m, by linarith⟩
  rwa [Manifold.circleDescent_comp_exp] at h

end FurtherProofs.KuperbergFramed
