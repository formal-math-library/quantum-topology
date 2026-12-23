/-
The solution of a coefficient symmetric in the real line.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation
import Canon.Lemmas.Kleinian.Uniformisation.LineSolution
import Canon.Lemmas.Topology.LocalDegreeDichotomy

/-!
# Coefficients symmetric in the real line

If the coefficient `μ` commutes with complex conjugation, so does the solution fixing `0` and `1`,
by uniqueness.  It then maps the real line increasingly onto itself and, having local degree one,
the upper half plane onto itself.

## Main definitions

* `Kleinian.Uniformisation.symmetricExtension`: the extension symmetric in the real line.

## Main results

* `Kleinian.Uniformisation.im_pos_iff_of_commute_conj`
* `Kleinian.Uniformisation.exists_symmetric_lineSolution`
-/

open Complex Filter Function LinearMap Metric Set Topology
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Kleinian.Uniformisation

/-- The extension of a function on the upper half-plane symmetric in the real line. -/
def symmetricExtension (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then μ z else conj (μ (conj z))

/-- The extension is symmetric off the real line. -/
theorem symmetricExtension_conj (μ : ℂ → ℂ) {z : ℂ} (hz : z ∈ offLine) :
    symmetricExtension μ (conj z) = conj (symmetricExtension μ z) := by
  rcases (show z.im ≠ 0 from hz).lt_or_gt with h | h
  · simp [symmetricExtension, h, h.not_gt]
  · simp [symmetricExtension, h, h.not_gt]

/-- The extension is smooth off the real line. -/
theorem contDiffOn_symmetricExtension {μ : ℂ → ℂ} (hμ : ContDiffOn ℝ ∞ μ {w | 0 < w.im}) :
    ContDiffOn ℝ ∞ (symmetricExtension μ) offLine := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases (show z.im ≠ 0 from hz).lt_or_gt with h | h
  · have hcz : 0 < (conj z).im := by simpa using h
    refine ((conjCLE.contDiff.contDiffAt.comp z ((hμ.contDiffAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hcz)).comp z
        conjCLE.contDiff.contDiffAt))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
    simp [symmetricExtension, (show w.im < 0 from hw).not_gt]
  · refine (hμ.contDiffAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
    simp [symmetricExtension, (show 0 < w.im from hw)]

/-- The extension keeps the bound off the real line. -/
theorem norm_symmetricExtension_le {μ : ℂ → ℂ} {k : ℝ} (hμ : ∀ w : ℂ, 0 < w.im → ‖μ w‖ ≤ k)
    {z : ℂ} (hz : z ∈ offLine) : ‖symmetricExtension μ z‖ ≤ k := by
  rw [symmetricExtension]
  split_ifs with h
  · exact hμ z h
  · rw [Complex.norm_conj]
    exact hμ _ (by simpa using (not_lt.1 h).lt_of_ne hz)

variable {μ : ℂ → ℂ} {k : ℝ} {h : ℂ ≃ₜ ℂ}

/-- The solution fixing `0` and `1` of a coefficient commuting with conjugation commutes with
conjugation. -/
theorem commute_conj_of_symmetric (hk1 : k < 1) (hk : ∀ z ∈ offLine, ‖μ z‖ ≤ k)
    (hsymm : ∀ z ∈ offLine, μ (conj z) = conj (μ z)) (hh : IsDilatationOn μ h offLine)
    (h0 : h 0 = 0) (h1 : h 1 = 1) (z : ℂ) : h (conj z) = conj (h z) := by
  set c : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph with hc
  set g : ℂ ≃ₜ ℂ := (c.trans h).trans c with hg
  have hgh : ∀ w, g w = conj (h (conj w)) := fun w => by simp [hg, hc]
  have hd : IsDilatationOn μ g offLine := by
    have hpre : conj ⁻¹' offLine = offLine := by ext w; simp [offLine]
    have h2 := hh.conj_conj isOpen_offLine
    rw [hpre] at h2
    have h3 := h2.congr (ν := μ) fun w hw => by simp [hsymm w hw]
    exact h3.congr_fun isOpen_offLine fun w _ => hgh w
  have he : g = h := lineSolution_unique hk1 hk hd hh (by simp [hgh, h0]) (by simp [hgh, h1]) h0 h1
  have h2 := hgh z
  rw [he] at h2
  rw [h2, conj_conj]

/-- A homeomorphism of the plane commuting with conjugation, fixing `0` and `1` and of local
degree one somewhere maps the upper half plane onto itself. -/
theorem im_pos_iff_of_commute_conj (hc : ∀ z, h (conj z) = conj (h z)) (h0 : h 0 = 0)
    (h1 : h 1 = 1) {p : ℂ} (hp : IsOrientationPreservingAt h p) (z : ℂ) :
    0 < (h z).im ↔ 0 < z.im := by
  have hzero : ∀ w, (h w).im = 0 ↔ w.im = 0 := fun w => by
    rw [← conj_eq_iff_im, ← conj_eq_iff_im, ← hc, h.injective.eq_iff]
  set r : ℝ → ℝ := fun x => (h x).re with hr
  have hreal : ∀ x : ℝ, h x = r x := fun x =>
    Complex.ext rfl (by simpa using (hzero x).2 (ofReal_im x))
  have hrm : StrictMono r := by
    have hinj : Injective r := fun a b hab =>
      ofReal_injective (h.injective (by rw [hreal, hreal, hab]))
    have hcont : Continuous r := continuous_re.comp (h.continuous.comp continuous_ofReal)
    refine (hcont.strictMono_of_inj hinj).resolve_right fun ha => ?_
    have := ha (zero_lt_one' ℝ)
    simp [hr, h0, h1] at this
    linarith
  have hsign : ∀ {a b : ℂ}, 0 < a.im → 0 < b.im → 0 < (h a).im → 0 < (h b).im := by
    intro a b ha hb hha
    by_contra hhb
    obtain ⟨w, hw, hw0⟩ := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.intermediate_value
      (f := fun w => (h w).im) hb ha (continuous_im.comp h.continuous).continuousOn
      ⟨not_lt.1 hhb, hha.le⟩
    exact (ne_of_gt hw) ((hzero w).1 hw0)
  have key : 0 < (h I).im := by
    by_contra hI
    have hneg : ∀ w : ℂ, 0 < w.im → (h w).im < 0 := fun w hw =>
      lt_of_le_of_ne (not_lt.1 fun hw' => hI (hsign hw (by simp) hw'))
        fun e => (ne_of_gt hw) ((hzero w).1 e)
    have hseg : ∀ (t : unitInterval) (y : ℂ), y ≠ 0 →
        (1 - (t : ℝ)) • conj (h y) + (t : ℝ) • y ≠ 0 := by
      intro t y hy e
      obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 e
      simp only [Complex.real_smul, add_re, add_im, re_ofReal_mul, im_ofReal_mul, conj_re, conj_im,
        zero_re, zero_im] at e₁ e₂
      rcases lt_trichotomy y.im 0 with hy' | hy' | hy'
      · have h2 := hneg (conj y) (by simpa using hy')
        rw [hc, conj_im] at h2
        rcases eq_or_lt_of_le t.2.1 with ht | ht
        · rw [← ht] at e₂; linarith
        · nlinarith [t.2.2]
      · have hyr : y = (y.re : ℂ) := Complex.ext rfl (by simpa using hy')
        have hne : y.re ≠ 0 := fun e => hy (by rw [hyr, e, ofReal_zero])
        have hr0 : r 0 = 0 := by simp [hr, h0]
        have he : (h y).re = r y.re := by rw [hr]; exact congrArg (fun w => (h w).re) hyr
        rw [he] at e₁
        rcases hne.lt_or_gt with hy2 | hy2
        · have h2 := hrm hy2
          rw [hr0] at h2
          rcases eq_or_lt_of_le t.2.1 with ht | ht
          · rw [← ht] at e₁; linarith
          · nlinarith [t.2.2]
        · have h2 := hrm hy2
          rw [hr0] at h2
          rcases eq_or_lt_of_le t.2.1 with ht | ht
          · rw [← ht] at e₁; linarith
          · nlinarith [t.2.2]
      · have h2 := hneg y hy'
        rcases eq_or_lt_of_le t.2.1 with ht | ht
        · rw [← ht] at e₂; linarith
        · nlinarith [t.2.2]
    have hR : LinearMap.det (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjLIE
    have hflip : IsOrientationPreservingAt (conjLIE ∘ h) 0 := by
      refine ⟨(conjLIE.continuous.comp h.continuous).continuousAt, 1, one_pos,
        ⟨fun y => ⟨conj (h y.1), by simpa using hseg 0 y.1 y.2.2⟩, ?_⟩,
        ⟨fun y => ⟨y.1, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩, fun y => ?_, fun y => ?_,
        ⟨⟨⟨fun q => ⟨(1 - (q.1 : ℝ)) • conj (h q.2.1) + (q.1 : ℝ) • q.2.1, hseg q.1 q.2.1 q.2.2.2⟩,
          ?_⟩, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩⟩⟩
      · exact (continuous_conj.comp (h.continuous.comp continuous_subtype_val)).subtype_mk _
      · simp [h0]
      · simp
      · have hc' : Continuous fun w => conj (h w) := continuous_conj.comp h.continuous
        refine Continuous.subtype_mk ?_ _
        fun_prop
      · simp
      · simp
    exact LocalDegree.not_isOrientationPreservingAt_comp isOpen_univ h.continuous.continuousOn
      h.injective.injOn (mem_univ 0) conjLIE hR
      (LocalDegree.isOrientationPreservingAt_of_isPreconnected (Complex.finrank_real_complex).ge
        isOpen_univ h.continuous.continuousOn h.injective.injOn isPreconnected_univ subset_rfl
        (mem_univ p) (mem_univ 0) hp) hflip
  refine ⟨fun hz => ?_, fun hz => hsign (by simp) hz key⟩
  by_contra hz'
  rcases lt_or_eq_of_le (not_lt.1 hz') with hz2 | hz2
  · have h2 := hsign (a := I) (b := conj z) (by simp) (by simpa using hz2) key
    rw [hc, conj_im] at h2
    linarith
  · exact hz.ne' ((hzero z).2 hz2)

/-- A map of given dilatation off the line has local degree one at `I`. -/
theorem isOrientationPreservingAt_I_of_isDilatationOn (hh : IsDilatationOn μ h offLine) :
    IsOrientationPreservingAt h I := by
  have hI : I ∈ offLine := by simp [offLine]
  refine isOrientationPreservingAt_of_hasFDerivAt
    (hh.differentiableAt isOpen_offLine hI).hasFDerivAt
    (Eventually.of_forall fun y => h.continuous.continuousAt) ?_
  rw [det_fderiv]
  linarith [hh.normSq_lt I hI]

/-- **The symmetric solution.** A coefficient of modulus at most `k < 1`, smooth off the real line
and commuting with conjugation, is the dilatation there of a homeomorphism of the plane fixing
`0` and `1` which commutes with conjugation and maps the upper half plane onto itself. -/
theorem exists_symmetric_lineSolution (hk1 : k < 1) (hμ : ContDiffOn ℝ ∞ μ offLine)
    (hk : ∀ z ∈ offLine, ‖μ z‖ ≤ k) (hsymm : ∀ z ∈ offLine, μ (conj z) = conj (μ z)) :
    ∃ h : ℂ ≃ₜ ℂ, h 0 = 0 ∧ h 1 = 1 ∧ ContDiffOn ℝ ∞ h offLine ∧ IsDilatationOn μ h offLine ∧
      (∀ z, h (conj z) = conj (h z)) ∧ ∀ z, 0 < (h z).im ↔ 0 < z.im := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk I (by simp [offLine]))
  have he : EqOn (offLine.indicator μ) μ offLine := fun z hz => indicator_of_mem hz μ
  have hb : ∀ z, ‖offLine.indicator μ z‖ ≤ k := fun z => by
    by_cases hz : z ∈ offLine
    · rw [he hz]; exact hk z hz
    · simpa [indicator_of_notMem hz] using hk0
  obtain ⟨h, h0, h1, hs, hd⟩ := exists_lineSolution hk1 (hμ.congr he) hb
  have hd' := hd.congr he
  have hc := commute_conj_of_symmetric hk1 hk hsymm hd' h0 h1
  exact ⟨h, h0, h1, hs, hd', hc,
    im_pos_iff_of_commute_conj hc h0 h1 (isOrientationPreservingAt_I_of_isDilatationOn hd')⟩

end Kleinian.Uniformisation
