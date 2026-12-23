/-
Homeomorphisms of the plane which turn circles about real points and keep the real axis.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowMap

/-!
# Slides along circles about real points

The isometries of the hyperbolic plane along the real axis move the points of the lower half of the
unit circle into each other.  Damped off the circle they give homeomorphisms of the plane which keep
the circles about its centre and the lower half plane.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_axial_slide`: the lowest point of a circle is moved.
* `FurtherTheorems.MaximalMarkings.exists_axial_blowUp`: a small disc is blown up as well.
* `FurtherTheorems.MaximalMarkings.exists_axial_glue`: maps with disjoint supports are put together.
-/

open Metric Set Filter Topology BordismPresentation
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The motion of the circle of radius `‖w‖` about `0` which the real number `t` describes. -/
def slide (t : ℝ) (w : ℂ) : ℂ :=
  ‖w‖ * (w + t * ‖w‖) / (‖w‖ + t * w)

/-- The denominator does not vanish. -/
theorem slide_denom_ne_zero {t : ℝ} (ht : |t| < 1) {w : ℂ} (hw : w ≠ 0) :
    (‖w‖ : ℂ) + t * w ≠ 0 := by
  intro h
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs] at this
  nlinarith

/-- The number `0` describes the identity. -/
theorem slide_zero (w : ℂ) : slide 0 w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [slide]
  · have : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    simp [slide, mul_div_cancel_left₀ _ this]

/-- The circle is kept. -/
theorem norm_slide {t : ℝ} (ht : |t| < 1) (w : ℂ) : ‖slide t w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [slide]
  have hd := norm_ne_zero_iff.2 (slide_denom_ne_zero ht hw)
  have h : ‖w + t * ‖w‖‖ = ‖(‖w‖ : ℂ) + t * w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    have := Complex.normSq_apply w
    rw [Complex.normSq_eq_norm_sq] at this
    simp
    linear_combination (t ^ 2 - 1) * this
  rw [slide, norm_div, norm_mul, h, mul_div_cancel_right₀ _ hd, Complex.norm_real, norm_norm]

/-- The motions are inverse to each other. -/
theorem slide_neg_slide {t : ℝ} (ht : |t| < 1) (w : ℂ) : slide (-t) (slide t w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [slide]
  have hd := slide_denom_ne_zero ht hw
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have ht' : (1 - t ^ 2 : ℂ) ≠ 0 := by
    have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [abs_lt.1 ht, sq_abs t, abs_nonneg t]
    exact_mod_cast this
  have h₁ : slide t w + (-t : ℝ) * ‖w‖ = ‖w‖ * w * (1 - t ^ 2) / (‖w‖ + t * w) := by
    rw [slide, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    push_cast
    ring
  have h₂ : (‖w‖ : ℂ) + (-t : ℝ) * slide t w = ‖w‖ * ‖w‖ * (1 - t ^ 2) / (‖w‖ + t * w) := by
    rw [slide, eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    push_cast
    ring
  rw [slide, norm_slide ht, h₁, h₂, mul_div_assoc', div_div_div_cancel_right₀ hd]
  field_simp

/-- The motions commute with conjugation. -/
theorem slide_conj (t : ℝ) (w : ℂ) : slide t (conj w) = conj (slide t w) := by
  simp [slide]

/-- The motions keep the two sides of the real axis. -/
theorem sign_im_slide {t : ℝ} (ht : |t| < 1) (w : ℂ) :
    SignType.sign (slide t w).im = SignType.sign w.im := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [slide]
  have hd := Complex.normSq_pos.2 (slide_denom_ne_zero ht hw)
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ht' : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.1 ht, sq_abs t, abs_nonneg t]
  have h : (slide t w).im = ‖w‖ ^ 2 * (1 - t ^ 2) / Complex.normSq (‖w‖ + t * w) * w.im := by
    have := Complex.normSq_apply w
    rw [Complex.normSq_eq_norm_sq] at this
    rw [slide, Complex.div_im, ← sub_div, div_mul_eq_mul_div]
    congr 1
    simp
    ring
  rw [h, sign_mul, sign_pos (by positivity), one_mul]

/-- **A circle about a real point is turned.**  Its lowest point goes to a given point of its lower
half; the distances from its centre are kept, and nothing moves away from the circle. -/
theorem exists_axial_slide (c : ℝ) {r s : ℝ} (hs : 0 < s) (hsr : s < r) {p : ℂ} (hp : dist p c = r)
    (hpi : p.im < 0) :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z, dist (T z) c = dist z c) ∧
      (∀ z : ℂ, s ≤ |dist z c - r| → T z = z) ∧ T (c - r * Complex.I) = p := by
  have hr : 0 < r := hs.trans hsr
  have hpn : ‖p - c‖ = r := by rwa [← dist_eq_norm]
  obtain ⟨t₀, ht₀, hpt⟩ : ∃ t₀ : ℝ, |t₀| < 1 ∧ slide t₀ (-r * Complex.I) = p - c := by
    have hn := Complex.normSq_apply (p - c)
    rw [Complex.normSq_eq_norm_sq, hpn] at hn
    have hd : 0 < r - p.im := by linarith
    have ha : (p - c).re / (r - p.im) * (r - p.im) = (p - c).re := div_mul_cancel₀ _ hd.ne'
    have him : (p - c).im = p.im := by simp
    rw [him] at hn
    have ht : |(p - c).re / (r - p.im)| < 1 := by
      rw [abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
      constructor <;> nlinarith
    refine ⟨(p - c).re / (r - p.im), ht, ?_⟩
    have hw : -(r : ℂ) * Complex.I ≠ 0 := by simpa using hr.ne'
    have hnw : ‖-(r : ℂ) * Complex.I‖ = r := by simp [abs_of_pos hr]
    rw [slide, div_eq_iff (slide_denom_ne_zero ht hw), hnw]
    set t := (p - c).re / (r - p.im)
    have hq : p - c = (p - c).re + p.im * Complex.I := by
      rw [← him, Complex.re_add_im]
    rw [hq, ← ha]
    have h₂ : t * (t * (r - p.im)) = p.im + r := by
      rw [ha]
      refine mul_right_cancel₀ hd.ne' ?_
      rw [mul_right_comm, ha]
      linarith
    have h₃ : (t : ℂ) * (t * (r - p.im)) = p.im + r := by exact_mod_cast h₂
    push_cast
    linear_combination (r * Complex.I) * h₃ + (r * t * p.im : ℂ) * Complex.I_sq
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun x => t₀ * max 0 (1 - |x - r| / s) := ⟨_, rfl⟩
  have hmc : Continuous m := by rw [hm]; fun_prop
  have hm1 : ∀ x, |m x| < 1 := fun x => by
    have h : (0 : ℝ) ≤ max 0 (1 - |x - r| / s) := le_max_left _ _
    simp only [hm, abs_mul, abs_of_nonneg h]
    refine (mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one ?_)).trans_lt ht₀
    linarith [div_nonneg (abs_nonneg (x - r)) hs.le]
  have hm0 : ∀ x, s ≤ |x - r| → m x = 0 := fun x hx => by
    have h : 1 - |x - r| / s ≤ 0 := by linarith [(one_le_div hs).2 hx]
    simp only [hm, max_eq_left h, mul_zero]
  have hmr : m r = t₀ := by simp [hm]
  have hcont : ∀ n : ℝ → ℝ, Continuous n → (∀ x, |n x| < 1) → (∀ x, s ≤ |x - r| → n x = 0) →
      Continuous fun z : ℂ => (c : ℂ) + slide (n ‖z - c‖) (z - c) := by
    intro n hn hn1 hn0
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases lt_or_ge ‖z - c‖ (r - s) with h | h
    · refine continuousAt_id.congr ?_
      have ho : IsOpen {w : ℂ | ‖w - c‖ < r - s} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds h] with w (hw : ‖w - c‖ < r - s)
      rw [hn0 _ (le_abs.2 (.inr (by linarith))), slide_zero, add_sub_cancel, id]
    · have hz : z - c ≠ 0 := norm_pos_iff.1 (by linarith)
      have := slide_denom_ne_zero (hn1 ‖z - c‖) hz
      unfold slide
      fun_prop (disch := assumption)
  obtain ⟨T, hT⟩ : ∃ T : ℂ ≃ₜ ℂ, ∀ z, T z = c + slide (m ‖z - c‖) (z - c) :=
    ⟨{ toFun := fun z => c + slide (m ‖z - c‖) (z - c)
       invFun := fun z => c + slide (-m ‖z - c‖) (z - c)
       left_inv := fun z => by
        simp only [add_sub_cancel_left, norm_slide (hm1 _), slide_neg_slide (hm1 _)]
        ring
       right_inv := fun z => by
        have h := hm1 ‖z - c‖
        rw [← abs_neg] at h
        have := slide_neg_slide h (z - c)
        rw [neg_neg] at this
        simp only [add_sub_cancel_left, norm_slide h, this]
        ring
       continuous_toFun := hcont m hmc hm1 hm0
       continuous_invFun := hcont (fun x => -m x) hmc.neg (fun x => by rw [abs_neg]; exact hm1 x)
        fun x hx => by rw [hm0 x hx, neg_zero] }, fun z => rfl⟩
  have hout : ∀ z : ℂ, s ≤ |dist z c - r| → T z = z := fun z hz => by
    rw [hT, ← dist_eq_norm, hm0 _ hz, slide_zero, add_sub_cancel]
  refine ⟨T, ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩, fun z => ?_, hout, ?_⟩
  · have h₀ : IsOrientationPreservingAt T c := by
      refine (isOrientationPreservingAt_id (c : ℂ)).congr ?_
      filter_upwards [ball_mem_nhds (c : ℂ) (sub_pos.2 hsr)] with w hw
      exact (hout w (le_abs.2 (.inr (by linarith [mem_ball.1 hw])))).symm
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ T.continuous.continuousOn T.injective.injOn
      isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ z) h₀
  · have := sign_im_slide (hm1 ‖z - c‖) (z - c)
    simpa [hT] using this
  · have e : ‖conj z - (c : ℂ)‖ = ‖z - c‖ := by
      rw [← Complex.norm_conj (z - c), map_sub, Complex.conj_ofReal]
    rw [hT, hT, e, map_add, Complex.conj_ofReal, ← slide_conj, map_sub, Complex.conj_ofReal]
  · rw [hT, dist_eq_norm, add_sub_cancel_left, norm_slide (hm1 _), dist_eq_norm]
  · have e : (c : ℂ) - r * Complex.I - c = -r * Complex.I := by ring
    have hnw : ‖-(r : ℂ) * Complex.I‖ = r := by simp [abs_of_pos hr]
    rw [hT, e, hnw, hmr, hpt, add_sub_cancel]

/-- **A small disc about a real point is blown up.**  Its lowest point goes to a given point of the
lower half of the circle around the large disc, and nothing moves far away from this. -/
theorem exists_axial_blowUp (c : ℝ) {ε r s : ℝ} (hε : 0 < ε) (hεr : ε < r) (hs : 0 < s) {p : ℂ}
    (hp : dist p c = r) (hpi : p.im < 0) :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z : ℂ, r + s ≤ dist z c → T z = z) ∧
      (∀ z : ℂ, (dist (T z) c ≤ r ↔ dist z c ≤ ε) ∧ (dist (T z) c < r ↔ dist z c < ε)) ∧
      T (c - ε * Complex.I) = p := by
  have hr := hε.trans hεr
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_axial_stretch c hε hr (hεr.trans (lt_add_of_pos_right r hs))
    (lt_add_of_pos_right r hs)
  obtain ⟨S, hS, hSd, hS₀, hS₁⟩ := exists_axial_slide c (lt_min hs (half_pos hr))
    ((min_le_right _ _).trans_lt (half_lt_self hr)) hp hpi
  refine ⟨A.trans S, hA.trans hS, fun z hz => ?_, fun z => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hA₀ z (by rwa [← dist_eq_norm])]
    exact hS₀ z (le_abs.2 (.inl ((min_le_left _ _).trans (by linarith))))
  · rw [Homeomorph.trans_apply, hSd]
    exact dist_apply_iff hε hr (.inl fun z hz => hA₁ z (by rwa [← dist_eq_norm])) z
  · have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    rw [Homeomorph.trans_apply, hA₁ _ (by simp [abs_of_pos hε]), ← hS₁]
    congr 1
    push_cast
    field_simp
    ring

/-- **Homeomorphisms with disjoint supports** act at once. -/
theorem exists_axial_glue {ι : Type*} (F : Finset ι) {U : ι → Set ℂ} {S : ι → ℂ ≃ₜ ℂ}
    (hS : ∀ i ∈ F, IsAxial (S i)) (hU : ∀ i ∈ F, ∀ z ∉ U i, S i z = z)
    (hd : (F : Set ι).PairwiseDisjoint U) :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ i ∈ F, ∀ z ∈ U i, T z = S i z) ∧
      (∀ i ∈ F, ∀ z, T z ∈ U i ↔ z ∈ U i) ∧ ∀ z, (∀ i ∈ F, z ∉ U i) → T z = z := by
  classical
  have hSU : ∀ i ∈ F, ∀ z, S i z ∈ U i ↔ z ∈ U i := fun i hi z => by
    rw [← not_iff_not]
    exact ⟨fun h => by rwa [(S i).injective (hU i hi _ h)] at h, fun h => by rwa [hU i hi z h]⟩
  suffices key : ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ i ∈ F, ∀ z ∈ U i, T z = S i z) ∧
      ∀ z, (∀ i ∈ F, z ∉ U i) → T z = z by
    obtain ⟨T, hT, hT₁, hT₀⟩ := key
    refine ⟨T, hT, hT₁, fun i hi z => ⟨fun h => ?_, fun h => hT₁ i hi z h ▸ (hSU i hi z).2 h⟩, hT₀⟩
    obtain ⟨w, hw⟩ := (S i).surjective (T z)
    have hwi : w ∈ U i := (hSU i hi w).1 (hw ▸ h)
    rwa [← T.injective ((hT₁ i hi w hwi).trans hw)]
  induction F using Finset.induction_on with
  | empty => exact ⟨_, .refl, by simp, fun _ _ => rfl⟩
  | insert i F hi ih =>
    have hss := Finset.subset_insert i F
    have hiF := Finset.mem_insert_self i F
    obtain ⟨T, hT, hT₁, hT₀⟩ := ih (fun j hj => hS j (hss hj)) (fun j hj => hU j (hss hj))
      (hd.subset (Finset.coe_subset.2 hss)) fun j hj => hSU j (hss hj)
    have hne : ∀ j ∈ F, ∀ z ∈ U i, z ∉ U j := fun j hj z hz =>
      disjoint_left.1 (hd hiF (hss hj) fun e => hi (e ▸ hj)) hz
    refine ⟨(S i).trans T, (hS i hiF).trans hT, fun j hj z hz => ?_, fun z hz => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hT₀ _ fun k hk => hne k hk _ ((hSU j hiF z).2 hz)
      · rw [hU i hiF z fun h => hne j hj z h hz, hT₁ j hj z hz]
    · rw [Homeomorph.trans_apply, hU i hiF z (hz i hiF), hT₀ z fun j hj => hz j (hss hj)]

end FurtherTheorems.MaximalMarkings
