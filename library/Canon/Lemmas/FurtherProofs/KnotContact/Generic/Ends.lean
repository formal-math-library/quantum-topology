/-
Limits of sequences of points of a holomorphic disc with boundary on the Legendrian link.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic

/-!
# The ends of a disc

A sequence of points of a punctured disc has a limit in the domain, or it tends to a puncture.  At a
puncture the unit covectors tend to points of its chord, and the size of the covectors tends to
infinity or to zero.

## Main definitions

* `KnotContact.unitCovector x`: the unit covector on the ray of `x`.
* `KnotContact.LinkChord.segment`: the points of a chord.

## Main results

* `KnotContact.IsAsymptoticToCylinder.exists_tendsto`: limits at one end.
* `KnotContact.LinkDisc.exists_limit`: limits of sequences of points of a disc.
-/

open Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The unit covector on the ray of a covector that is not zero. -/
def unitCovector (x : Phase) : Phase :=
  (x.1, ‖x.2‖⁻¹ • x.2)

theorem continuousAt_unitCovector {x : Phase} (hx : x.2 ≠ 0) : ContinuousAt unitCovector x :=
  continuousAt_fst.prodMk
    ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_snd)

theorem unitCovector_scaleFibre {c : ℝ} (hc : 0 < c) (x : Phase) :
    unitCovector (scaleFibre c x) = unitCovector x := by
  simp only [unitCovector, scaleFibre, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem exists_eq_scaleFibre {x y : Phase} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0)
    (h : unitCovector x = unitCovector y) : ∃ c > 0, x = scaleFibre c y := by
  refine ⟨‖x.2‖ * ‖y.2‖⁻¹, mul_pos (norm_pos_iff.2 hx) (inv_pos.2 (norm_pos_iff.2 hy)), ?_⟩
  obtain ⟨h1, h2⟩ : x.1 = y.1 ∧ ‖x.2‖⁻¹ • x.2 = ‖y.2‖⁻¹ • y.2 := Prod.ext_iff.1 h
  refine Prod.ext h1 ?_
  rw [scaleFibre, mul_smul, ← h2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

variable {K : SpaceKnot} {p : Space}

namespace LinkChord

variable (c : LinkChord K p)

/-- The points of a chord. -/
def segment : Set Phase :=
  (fun t => reebFlow t c.start) '' Icc 0 c.length

theorem isCompact_segment : IsCompact c.segment :=
  isCompact_Icc.image (by unfold reebFlow; fun_prop)

theorem norm_start : ‖c.start.2‖ = 1 := by
  rcases c.start_mem with ⟨s, -, h, -⟩ | h
  exacts [h, h.2]

end LinkChord

theorem norm_flowCylinder {x : Phase} (hx : ‖x.2‖ = 1) (T : ℝ) (w : ℂ) :
    ‖(flowCylinder x T w).2‖ = Real.exp (T / Real.pi * w.re) := by
  rw [flowCylinder, norm_smul, hx, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- At an end the unit covectors tend to points of the chord, and the size of the covectors is that
of the cylinder. -/
theorem IsAsymptoticToCylinder.exists_tendsto {u : ℂ → Phase} {x σ : ℝ} {c : LinkChord K p}
    {b : Bool} (h : IsAsymptoticToCylinder u x σ (c.cylinder b)) {l : Ultrafilter ℂ}
    (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ x)
    (hl' : Tendsto (fun z : ℂ => σ * Real.log ‖z - x‖) l atTop) :
    (∃ y ∈ c.segment, Tendsto (fun z => unitCovector (u z)) l (𝓝 y)) ∧
      ∃ a : ℝ, 0 < a ∧ Tendsto (fun z : ℂ =>
        ‖(c.cylinder b (Complex.log (z - x))).2‖⁻¹ * ‖(u z).2‖) l (𝓝 a) := by
  obtain ⟨a, ha, hg⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hg 0
  simp only [norm_iteratedFDerivWithin_zero] at hC
  have hstrip : ∀ᶠ z : ℂ in l, Complex.log (z - x) ∈ endStrip := hl.mono fun z hz => by
    refine ⟨?_, Complex.log_im_le_pi _⟩
    have : 0 ≤ z.im := hz.1
    rw [Complex.log_im, Complex.arg_nonneg_iff]
    simpa using this
  have hexp : ∀ᶠ z : ℂ in l, x + Complex.exp (Complex.log (z - x)) = z := hl.mono fun z hz => by
    rw [Complex.exp_log (sub_ne_zero.2 hz.2)]; ring
  have hre : Tendsto (fun z : ℂ => σ * (Complex.log (z - x)).re) l atTop := by
    simpa [Complex.log_re] using hl'
  have hg0 : Tendsto (fun z : ℂ => ((u z).1 - (c.cylinder b (Complex.log (z - x))).1,
      ‖(c.cylinder b (Complex.log (z - x))).2‖⁻¹ •
        ((u z).2 - a • (c.cylinder b (Complex.log (z - x))).2))) l (𝓝 0) := by
    have hb : Tendsto (fun z : ℂ => C * Real.exp (-δ * (σ * (Complex.log (z - x)).re))) l
        (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hre.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hstrip, hexp, hre.eventually_ge_atTop R] with z h1 h2 h3
    have := hC _ h1 h3
    rwa [h2] at this
  set W : ℂ → ℂ := fun z => bif b then Real.pi * Complex.I - Complex.log (z - x) else
    Complex.log (z - x) with hW
  have hU : ∀ z : ℂ, c.cylinder b (Complex.log (z - x)) = flowCylinder c.start c.length (W z) :=
    fun _ => rfl
  simp only [hU] at hg0 ⊢
  have hWs : ∀ᶠ z in l, (W z).im / Real.pi * c.length ∈ Icc 0 c.length := hstrip.mono fun z hz => by
    have h1 : 0 ≤ (W z).im ∧ (W z).im ≤ Real.pi := by
      cases b
      · exact hz
      · have h2 := hz.1
        have h3 := hz.2
        simp only [hW, cond_true, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        constructor <;> linarith
    have hp := Real.pi_pos
    constructor
    · exact mul_nonneg (div_nonneg h1.1 hp.le) c.length_pos.le
    · exact mul_le_of_le_one_left c.length_pos.le ((div_le_one hp).2 h1.2)
  obtain ⟨t₀, ht₀, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds
    (l.map fun z => (W z).im / Real.pi * c.length) (le_principal_iff.2 hWs)
  have ht : Tendsto (fun z => (W z).im / Real.pi * c.length) l (𝓝 t₀) := hlim
  have h1 : Tendsto (fun z => (u z).1) l (𝓝 (c.start.1 + t₀ • c.start.2)) := by
    have h2 := ((continuous_fst.tendsto _).comp hg0).add
      ((ht.smul_const c.start.2).const_add c.start.1)
    simpa [Function.comp_def, flowCylinder] using h2
  have h2 : Tendsto (fun z => ‖(flowCylinder c.start c.length (W z)).2‖⁻¹ • (u z).2) l
      (𝓝 (a • c.start.2)) := by
    have h3 := ((continuous_snd.tendsto _).comp hg0).add_const (a • c.start.2)
    refine (h3.congr fun z => ?_).trans (by simp)
    have h4 : ‖(flowCylinder c.start c.length (W z)).2‖⁻¹ •
        (flowCylinder c.start c.length (W z)).2 = c.start.2 := by
      rw [norm_flowCylinder c.norm_start, flowCylinder, smul_smul,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    simp only [Function.comp_apply, smul_sub]
    rw [smul_comm _ a, h4, sub_add_cancel]
  refine ⟨⟨_, ⟨t₀, ht₀, rfl⟩, ?_⟩, a, ha, ?_⟩
  · have h3 : a • c.start.2 ≠ 0 := smul_ne_zero ha.ne' (norm_ne_zero_iff.1 (by simp [c.norm_start]))
    have h4 := (continuousAt_unitCovector (x := (c.start.1 + t₀ • c.start.2, a • c.start.2))
      h3).tendsto.comp (h1.prodMk_nhds h2)
    have h5 : unitCovector (c.start.1 + t₀ • c.start.2, a • c.start.2) = reebFlow t₀ c.start := by
      simp only [unitCovector, reebFlow, norm_smul, c.norm_start, mul_one,
        Real.norm_of_nonneg ha.le, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [h5] at h4
    refine h4.congr fun z => ?_
    exact unitCovector_scaleFibre (inv_pos.2 (by
      rw [norm_flowCylinder c.norm_start]; exact Real.exp_pos _)) (u z)
  · have h3 := h2.norm
    simpa [norm_smul, c.norm_start, abs_of_pos ha] using h3

/-- A sequence of points of a disc has a limit in its domain, or it tends to a puncture. -/
theorem LinkDisc.exists_limit {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)
    (l : Ultrafilter ℂ) (hl : ∀ᶠ z in l, z ∈ puncturedHalf D.puncture) :
    (∃ z ∈ puncturedHalf D.puncture, ↑l ≤ 𝓝 z ∧ Tendsto D.toFun l (𝓝 (D.toFun z))) ∨
    (∃ i, (∃ y ∈ (D.chord i).segment, Tendsto (fun z => unitCovector (D.toFun z)) l (𝓝 y)) ∧
      Tendsto (fun z => ‖(D.toFun z).2‖) l (if D.isPositive i then atTop else 𝓝 0)) ∨
    (↑l ≤ cobounded ℂ ∧
      (∃ y ∈ D.top.segment, Tendsto (fun z => unitCovector (D.toFun z)) l (𝓝 y)) ∧
      Tendsto (fun z => ‖(D.toFun z).2‖) l atTop) := by
  have key : ∀ {f g : ℂ → ℝ} {a : ℝ} {F : Filter ℝ}, 0 < a → (∀ z, 0 < f z) →
      Tendsto (fun z => (f z)⁻¹ * g z) l (𝓝 a) → Tendsto f l F → (F = atTop ∨ F = 𝓝 0) →
      Tendsto g l F := by
    intro f g a F ha hf hfg hF hF'
    have h1 : ∀ z, f z * ((f z)⁻¹ * g z) = g z := fun z => by
      rw [← mul_assoc, mul_inv_cancel₀ (hf z).ne', one_mul]
    rcases hF' with rfl | rfl
    · exact (hF.atTop_mul_pos ha hfg).congr h1
    · simpa using (hF.mul hfg).congr h1
  have hpos : ∀ (c : LinkChord K p) (b : Bool) (w : ℂ), 0 < ‖(c.cylinder b w).2‖ := fun c b w => by
    rw [LinkChord.cylinder, norm_flowCylinder c.norm_start]
    exact Real.exp_pos _
  by_cases hc : (l : Filter ℂ) ≤ cobounded ℂ
  · right; right
    have h0 : ∀ᶠ z : ℂ in l, z ∈ upperHalf ∧ z ≠ (0 : ℝ) := by
      filter_upwards [hl, hc (isBounded_singleton (x := (0 : ℂ)) : ({0} : Set ℂ)ᶜ ∈ _)]
        with z h1 h2
      exact ⟨h1.1, by simpa using h2⟩
    have h1 : Tendsto (fun z : ℂ => Real.log ‖z - (0 : ℝ)‖) l atTop := by
      simpa [Function.comp_def] using
        Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.mono_left hc)
    obtain ⟨h2, a, ha, h3⟩ := D.asymptotic_top.exists_tendsto h0 (by simpa using h1)
    refine ⟨hc, h2, key ha (fun z => hpos _ _ _) h3 ?_ (Or.inl rfl)⟩
    simp only [LinkChord.cylinder, norm_flowCylinder D.top.norm_start, cond_false, Complex.log_re]
    exact Real.tendsto_exp_atTop.comp
      (h1.const_mul_atTop (div_pos D.top.length_pos Real.pi_pos))
  · obtain ⟨s, hs, hsl⟩ := Filter.not_le.1 hc
    have hsl' : closure sᶜ ∈ l :=
      mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hsl) subset_closure
    obtain ⟨z₀, -, hz₀⟩ := (IsBounded.isCompact_closure
      (isBounded_def.2 (by rwa [compl_compl]))).ultrafilter_le_nhds l (le_principal_iff.2 hsl')
    have him : 0 ≤ z₀.im := ge_of_tendsto ((Complex.continuous_im.tendsto z₀).mono_left hz₀)
      (hl.mono fun z hz => hz.1)
    by_cases hz : ∀ i, z₀ ≠ (D.puncture i : ℂ)
    · exact Or.inl ⟨z₀, ⟨him, hz⟩, hz₀, (D.contDiffOn.continuousOn z₀ ⟨him, hz⟩).mono_left
        (le_inf hz₀ (le_principal_iff.2 hl))⟩
    push Not at hz
    obtain ⟨i, rfl⟩ := hz
    right; left
    have h0 : ∀ᶠ z : ℂ in l, z ∈ upperHalf ∧ z ≠ D.puncture i := hl.mono fun z hz => ⟨hz.1, hz.2 i⟩
    have h1 : Tendsto (fun z : ℂ => Real.log ‖z - D.puncture i‖) l atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using ((Continuous.tendsto (f := fun z : ℂ => ‖z - D.puncture i‖) (by fun_prop)
          (D.puncture i : ℂ)).mono_left hz₀)
      · exact h0.mono fun z hz => norm_pos_iff.2 (sub_ne_zero.2 hz.2)
    obtain ⟨h2, a, ha, h3⟩ := (D.asymptotic i).exists_tendsto h0
      (by simpa using h1)
    refine ⟨i, h2, key ha (fun z => hpos _ _ _) h3 ?_ ?_⟩
    · simp only [LinkChord.cylinder, norm_flowCylinder (D.chord i).norm_start]
      have hT := div_pos (D.chord i).length_pos Real.pi_pos
      cases D.isPositive i <;> simpa [Complex.log_re] using h1.const_mul_atBot hT
    · cases D.isPositive i <;> simp

end KnotContact
