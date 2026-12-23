/-
Adapted coordinates about a cut of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutTrivialisation

/-!
# Adapted coordinates about a cut

The coordinates of the transport about a cut of an open book can be changed near the core so that
they do not depend on the page there.

## Main results

* `FurtherProofs.ContactClass.exists_adaptedCoordinate`
-/

open scoped ContDiff Topology ComplexConjugate
open Set Complex

namespace FurtherProofs.ContactClass

/-- The rectangle is open. -/
theorem isOpen_cutBox (δ : ℝ) : IsOpen (cutBox δ) :=
  (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

/-- The coordinates of the transport, changed near the core so that they are polar coordinates on
the nearby pages, too. -/
theorem exists_adaptedCoordinate {δ : ℝ} (hδ : 0 < δ) {γ : ℝ × ℂ → ℂ}
    (hγ : ContDiffOn ℝ ∞ γ (univ ×ˢ cutBox δ)) (hp : ∀ b ζ, γ (b + 2 * Real.pi, ζ) = γ (b, ζ))
    (hI : ∀ b, ∀ w : ℝ, |w| < 1 → γ (b, w * I) = (3 / 2 - w) * exp (b * I)) :
    ∃ r ∈ Ioo 0 δ, ∃ g : ℝ × ℂ → ℂ, ContDiffOn ℝ ∞ g (univ ×ˢ cutBox r) ∧
      (∀ b ζ, g (b + 2 * Real.pi, ζ) = g (b, ζ)) ∧
      (∀ b, ∀ ζ ∈ cutBox r, ∃ ζ' ∈ cutBox r, ζ'.im = ζ.im ∧ g (b, ζ) = γ (b, ζ')) ∧
      (∀ b ζ, r / 2 ≤ |ζ.re| ∨ 3 / 4 ≤ |ζ.im| → g (b, ζ) = γ (b, ζ)) ∧
      (∀ b ζ, |ζ.re| ≤ r / 4 → |ζ.im| ≤ 5 / 8 → g (b, ζ) = (3 / 2 - ζ.im) * exp (b * I)) ∧
      (∀ b, ∀ ζ ∈ cutBox r, 5 / 8 ≤ |ζ.im| → |ζ.im| < 7 / 8 → ‖g (b, ζ)‖ < 1 ∨ 2 < ‖g (b, ζ)‖) ∧
      ∀ b, ∀ ζ ∈ cutBox r, |ζ.im| < 7 / 8 →
        (conj (fderiv ℝ g (b, ζ) (0, I)) * fderiv ℝ g (b, ζ) (1, 0)).im ≠ 0 := by
  have hO : IsOpen (univ ×ˢ cutBox δ : Set (ℝ × ℂ)) := isOpen_univ.prod (isOpen_cutBox δ)
  -- the cut-off functions
  let μ : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  let ν : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ w ∈ Icc (-1 : ℝ) 1, ‖deriv μ w‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((μ.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
  -- the conditions for points near the page of the core
  let D : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℂ := fderiv ℝ γ
  let P : ℝ × ℝ → ℝ × ℝ → Prop := fun x y =>
    (5 / 8 ≤ |y.2| → ‖γ (y.1, x.1 + y.2 * I)‖ < 1 ∨ 2 < ‖γ (y.1, x.1 + y.2 * I)‖) ∧
      (conj (D (y.1, x.1 + y.2 * I) (0, x.2 + I)) * D (y.1, x.1 + y.2 * I) (1, 0)).im ≠ 0
  have hP : ∀ y ∈ Icc 0 (2 * Real.pi) ×ˢ Icc (-(7 / 8) : ℝ) (7 / 8),
      ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), y), P z.1 z.2 := by
    rintro ⟨b, w⟩ ⟨-, hw1, hw2⟩
    have hw : |w| < 1 := abs_lt.2 ⟨by dsimp only at hw1; linarith, by dsimp only at hw2; linarith⟩
    have hm : (b, (w * I : ℂ)) ∈ (univ ×ˢ cutBox δ : Set (ℝ × ℂ)) :=
      ⟨trivial, by simpa [cutBox] using ⟨hδ, hw⟩⟩
    have hγ' := hγ.contDiffAt (hO.mem_nhds hm)
    let e : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℂ := fun z => (z.2.1, z.1.1 + z.2.2 * I)
    have he : Continuous e := by fun_prop
    have he0 : e ((0, 0), (b, w)) = (b, w * I) := by simp [e]
    have hn : ‖γ (b, w * I)‖ = 3 / 2 - w := by
      rw [hI b w hw, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      have h : (3 / 2 - w : ℂ) = ((3 / 2 - w : ℝ) : ℂ) := by push_cast; ring
      rw [h, norm_real, Real.norm_of_nonneg (by linarith [(abs_lt.1 hw).2])]
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : 5 / 8 ≤ |w|
      · have hc : Filter.Tendsto (fun z => ‖γ (e z)‖) (𝓝 ((0, 0), (b, w))) (𝓝 (3 / 2 - w)) := by
          rw [← hn, ← he0]
          rw [← he0] at hγ'
          exact (hγ'.continuousAt.comp he.continuousAt).norm
        rcases le_abs.1 h with h | h
        · exact (hc.eventually_lt_const (by linarith)).mono fun z hz _ => Or.inl hz
        · exact (hc.eventually_const_lt (by linarith)).mono fun z hz _ => Or.inr hz
      · have hc : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.2.2| := by fun_prop
        filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (not_le.1 h)] with z hz h'
        exact absurd h' (not_le_of_gt hz)
    · have hd := (hγ'.differentiableAt (by simp)).hasFDerivAt
      have h1 : D (b, w * I) (1, 0) = (3 / 2 - w) * (exp (b * I) * I) := by
        have h := hd.comp_hasDerivAt b ((hasDerivAt_id b).prodMk (hasDerivAt_const b (w * I : ℂ)))
        have h' : HasDerivAt (fun b : ℝ => (3 / 2 - w : ℂ) * exp (b * I))
            ((3 / 2 - w) * (exp (b * I) * (1 * I))) b :=
          ((ofRealCLM.hasDerivAt.mul_const I).cexp).const_mul _
        rw [one_mul] at h'
        exact (h.congr_of_eventuallyEq (.of_forall fun b => (hI b w hw).symm)).unique h'
      have h2 : D (b, w * I) (0, I) = -exp (b * I) := by
        have h := hd.comp_hasDerivAt w
          ((hasDerivAt_const w b).prodMk (ofRealCLM.hasDerivAt.mul_const I))
        have h' : HasDerivAt (fun w : ℝ => (3 / 2 - w : ℂ) * exp (b * I)) (-1 * exp (b * I)) w :=
          (ofRealCLM.hasDerivAt.const_sub _).mul_const _
        have h'' := h.congr_of_eventuallyEq
          (((continuous_abs.continuousAt.eventually_lt continuousAt_const hw).mono
            fun t ht => (hI b t ht).symm))
        rw [← neg_one_mul, ← h''.unique h']
        simp only [ofRealCLM_apply, ofReal_one, one_mul]
        rfl
      have hD : ContinuousAt (D ∘ e) ((0, 0), (b, w)) := by
        refine ContinuousAt.comp ?_ he.continuousAt
        rw [he0]
        exact (hγ'.fderiv_right (m := 0) (by simp)).continuousAt
      have hv : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((0 : ℝ), (z.1.2 + I : ℂ)))
          ((0, 0), (b, w)) := by fun_prop
      refine ContinuousAt.eventually_ne (g := fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (conj (D (e z) (0, z.1.2 + I)) * D (e z) (1, 0)).im) ?_ ?_
      · exact continuous_im.continuousAt.comp ((continuous_conj.continuousAt.comp
          (hD.clm_apply hv)).mul (hD.clm_apply continuousAt_const))
      · have h : conj (exp (b * I)) * exp (b * I) = 1 := by
          rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
          simp
        simp only [he0, ofReal_zero, zero_add, h1, h2]
        rw [show conj (-exp (b * I)) * ((3 / 2 - w) * (exp (b * I) * I)) =
          ((w - 3 / 2 : ℝ) : ℂ) * (conj (exp (b * I)) * exp (b * I)) * I by
            push_cast; rw [map_neg]; ring, h]
        simpa using (by linarith [(abs_lt.1 hw).2] : w - 3 / 2 < 0).ne
  obtain ⟨η, hη, hηP⟩ : ∃ η > 0, ∀ s e : ℝ, |s| < η → |e| < η → ∀ b w : ℝ, |w| ≤ 7 / 8 →
      P (s, e) (b, w) := by
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually hP)
    refine ⟨η, hη, fun s e hs he b w hw => ?_⟩
    have hper : Function.Periodic (fun b => P (s, e) (b, w)) (2 * Real.pi) := by
      intro b
      have hD : ∀ ζ, D (b + 2 * Real.pi, ζ) = D (b, ζ) := by
        intro ζ
        have h := fderiv_comp_add_right (𝕜 := ℝ) (f := γ) (x := (b, ζ)) (2 * Real.pi, 0)
        have h' : (fun x : ℝ × ℂ => γ (x + (2 * Real.pi, 0))) = γ := by
          funext x
          change γ (x.1 + 2 * Real.pi, x.2 + 0) = γ (x.1, x.2)
          rw [add_zero, hp]
        rw [h', Prod.mk_add_mk, add_zero] at h
        exact h.symm
      simp only [P, hp, hD]
    obtain ⟨b', hb', h'⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos b
    rw [h']
    exact h (by simpa [Prod.dist_eq] using ⟨hs, he⟩) (b', w) ⟨⟨hb'.1, hb'.2.le⟩, abs_le.1 hw⟩
  obtain ⟨r, hr, hrδ, hrη, hrC⟩ : ∃ r > 0, r < δ ∧ r < η ∧ r * |C| < η := by
    refine ⟨min (δ / 2) (η / (|C| + 2)), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h := (le_div_iff₀ (by positivity)).1 (min_le_right (δ / 2) (η / (|C| + 2)))
    have h' : 0 < min (δ / 2) (η / (|C| + 2)) := by positivity
    have h'' := mul_nonneg h'.le (abs_nonneg C)
    constructor <;> nlinarith
  -- the change of the coordinates
  let σ : ℝ → ℝ → ℝ := fun x w => x - x * ν (x / r) * μ w
  let g : ℝ × ℂ → ℂ := fun q => γ (q.1, σ q.2.re q.2.im + q.2.im * I)
  have hσ : ∀ x w, |σ x w| ≤ |x| := by
    intro x w
    have h : σ x w = x * (1 - ν (x / r) * μ w) := by simp only [σ]; ring
    have h1 := mul_le_one₀ (ν.le_one (x := x / r)) μ.nonneg (μ.le_one (x := w))
    have h2 := mul_nonneg (ν.nonneg (x := x / r)) (μ.nonneg (x := w))
    rw [h, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hσb : ∀ ζ ∈ cutBox r, (σ ζ.re ζ.im + ζ.im * I : ℂ) ∈ cutBox r := by
    rintro ζ ⟨h1, h2⟩
    exact ⟨by simpa using (hσ _ _).trans_lt h1, by simpa using h2⟩
  have hrb : cutBox r ⊆ cutBox δ := fun ζ h => ⟨h.1.trans hrδ, h.2⟩
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ cutBox r) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := imCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℂ => σ q.2.re q.2.im :=
      h1.sub ((h1.mul (ν.contDiff.comp (h1.div_const r))).mul (μ.contDiff.comp h2))
    exact hγ.comp (contDiff_fst.prodMk ((ofRealCLM.contDiff.comp h3).add
      ((ofRealCLM.contDiff.comp h2).mul contDiff_const))).contDiffOn
        fun q hq => ⟨trivial, hrb (hσb _ hq.2)⟩
  refine ⟨r, ⟨hr, hrδ⟩, g, hg, fun b ζ => hp _ _,
    fun b ζ hζ => ⟨_, hσb ζ hζ, by simp, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro b ζ h
    have h' : σ ζ.re ζ.im = ζ.re := by
      rcases h with h | h
      · have h1 : ν (ζ.re / r) = 0 := ν.zero_of_le_dist (by
          rw [Real.dist_0_eq_abs, abs_div, abs_of_pos hr, le_div_iff₀ hr]
          change 1 / 2 * r ≤ |ζ.re|
          linarith)
        simp only [σ, h1, mul_zero, zero_mul, sub_zero]
      · have h1 : μ ζ.im = 0 := μ.zero_of_le_dist (by rwa [Real.dist_0_eq_abs])
        simp only [σ, h1, mul_zero, sub_zero]
    simp only [g, h', re_add_im]
  · intro b ζ h h'
    have h1 : ν (ζ.re / r) = 1 := ν.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      change |ζ.re| ≤ 1 / 4 * r
      linarith)
    have h2 : μ ζ.im = 1 := μ.one_of_mem_closedBall (by
      rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
    have h3 : σ ζ.re ζ.im = 0 := by simp only [σ, h1, h2, mul_one, sub_self]
    simp only [g, h3, ofReal_zero, zero_add]
    exact hI b _ (by linarith)
  · intro b ζ hζ h h'
    exact (hηP (σ ζ.re ζ.im) 0 (((hσ _ _).trans_lt hζ.1).trans hrη) (by simpa using hη) b ζ.im
      h'.le).1 h
  · rintro b ⟨x, w⟩ hζ h
    have hd := ((hg.contDiffAt ((isOpen_univ.prod (isOpen_cutBox r)).mem_nhds
      ⟨trivial, hζ⟩)).differentiableAt (by simp) (x := (b, (⟨x, w⟩ : ℂ)))).hasFDerivAt
    have hd' := ((hγ.contDiffAt (hO.mem_nhds ⟨trivial, hrb (hσb _ hζ)⟩)).differentiableAt (by simp)
      (x := (b, (σ x w + w * I : ℂ)))).hasFDerivAt
    have hσ' : HasDerivAt (σ x) (-(x * ν (x / r) * deriv μ w)) w :=
      (((μ.contDiff (n := 1)).differentiable (by simp) w).hasDerivAt.const_mul _).const_sub x
    have hl : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I w := by
      simpa [mk_eq_add_mul_I] using (ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
    have hl' : HasDerivAt (fun t : ℝ => (σ x t + t * I : ℂ))
        ((-(x * ν (x / r) * deriv μ w) : ℝ) + I) w := by
      have h := hσ'.ofReal_comp.add (ofRealCLM.hasDerivAt.mul_const I)
      rwa [ofRealCLM_apply, ofReal_one, one_mul] at h
    have h1 : fderiv ℝ g (b, ⟨x, w⟩) (1, 0) = D (b, σ x w + w * I) (1, 0) := by
      have h := hd'.comp_hasDerivAt b
        ((hasDerivAt_id b).prodMk (hasDerivAt_const b (σ x w + w * I : ℂ)))
      have h' := hd.comp_hasDerivAt b
        ((hasDerivAt_id b).prodMk (hasDerivAt_const b (⟨x, w⟩ : ℂ)))
      exact h'.unique h
    have h2 : fderiv ℝ g (b, ⟨x, w⟩) (0, I) = D (b, σ x w + w * I)
        (0, (-(x * ν (x / r) * deriv μ w) : ℝ) + I) := by
      have h := hd'.comp_hasDerivAt w ((hasDerivAt_const w b).prodMk hl')
      have h' := hd.comp_hasDerivAt w ((hasDerivAt_const w b).prodMk hl)
      exact h'.unique h
    rw [h1, h2]
    refine (hηP _ _ (((hσ _ _).trans_lt hζ.1).trans hrη) ?_ b w h.le).2
    have h3 : |x * ν (x / r)| ≤ r := by
      rw [abs_mul, abs_of_nonneg ν.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg x) ν.le_one).trans hζ.1.le
    have h4 : |deriv μ w| ≤ |C| :=
      (hC w ⟨by linarith [(abs_lt.1 hζ.2).1], (abs_lt.1 hζ.2).2.le⟩).trans (le_abs_self C)
    rw [abs_neg, abs_mul]
    exact (mul_le_mul h3 h4 (abs_nonneg _) hr.le).trans_lt hrC

end FurtherProofs.ContactClass
