/-
Continuity of moved scalings of framed strips of moving heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MovedMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FieldOperators

/-!
# The square of moved scalings

Read at one height, the scaled term of a framed strip is a bounded field, made of the structures
at the parameter and at one, times the term at one.  So the operators along the scalings of a path
of framed strips, moved to one height, are norm continuous on the square as soon as those at one
are and the speeds of the moves and the moved structures depend continuously on the parameters,
uniformly in the point.

## Main definitions

* `FloerTheory.RectangleSigns.shiftField`: the field of the scaled term.

## Main results

* `FloerTheory.RectangleSigns.moveTerm_scaledTerm`: the scaled term moved.
* `FloerTheory.RectangleSigns.continuousOn_moved_square`: the continuity on the square.
-/

open Set Filter MeasureTheory FloerAnalysis FloerAnalysis.Punctured
open HeegaardFloer (strip)
open FloerAnalysis.Gauge (mulI)
open Complex (equivRealProdCLM)
open scoped Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H : ℝ} {g : ℝ → ℝ}

/-- A small modulus at a puncture, below the bound of the inner cutoff, puts a point near its
time. -/
theorem abs_sub_le_of_core {c : ℝ} {x : ℝ × ℝ}
    (hx : cornerSize c (equivRealProdCLM.symm x) < 1 / 256) : |x.2 - c| ≤ 1 / 40 := by
  by_contra hcon
  have hn : ‖cornerExp c (equivRealProdCLM.symm x)‖ = Real.exp (-(π * (x.2 - c))) := by
    rw [cornerExp, Complex.norm_exp]
    simp [Complex.equivRealProdCLM_symm_apply]
  have key : 1 / 15 ≤ |Real.exp (-(π * (x.2 - c))) - 1| := by
    rcases le_abs.1 (not_le.1 hcon).le with h | h
    · refine le_trans ?_ (neg_le_abs _)
      set a := π * (x.2 - c) with ha
      have h1 : 3 / 40 ≤ a := by rw [ha]; nlinarith [Real.pi_gt_three]
      have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.add_one_le_exp a, Real.exp_pos (-a)]
    · refine le_trans ?_ (le_abs_self _)
      nlinarith [Real.add_one_le_exp (-(π * (x.2 - c))), Real.pi_gt_three]
  have h3 : 1 / 15 ≤ ‖cornerExp c (equivRealProdCLM.symm x) - 1‖ := by
    rw [← hn] at key
    refine key.trans ?_
    have := abs_norm_sub_norm_le (cornerExp c (equivRealProdCLM.symm x)) 1
    rwa [norm_one] at this
  rw [cornerSize, Complex.normSq_eq_norm_sq] at hx
  nlinarith [pow_le_pow_left₀ (by norm_num) h3 2]

/-- The modulus at a puncture is moved with it. -/
theorem cornerSize_translate (c e : ℝ) (x : ℝ × ℝ) :
    cornerSize (c + e) (equivRealProdCLM.symm (x.1, x.2 + e)) =
      cornerSize c (equivRealProdCLM.symm x) := by
  have h : ((x.1 : ℂ) + ((x.2 : ℂ) + e) * Complex.I - ((c : ℂ) + e) * Complex.I) =
      x.1 + x.2 * Complex.I - c * Complex.I := by ring
  simp [cornerSize, cornerExp, Complex.equivRealProdCLM_symm_apply, h]

/-- A move respects the inner cutoff at a puncture, and where it is not zero the weight there. -/
theorem IsHeightMove.punctureCut_movePoint (hg : IsHeightMove h H g) {c : ℝ}
    (hc : ∀ s, |s - c| ≤ 1 / 40 → g s = s + (g c - c)) (x : ℝ × ℝ) :
    punctureCut core₀ (g c) (movePoint g x) = punctureCut core₀ c x ∧
      (punctureCut core₀ c x ≠ 0 →
        cornerDeriv (g c) (equivRealProdCLM.symm (movePoint g x)) =
          cornerDeriv c (equivRealProdCLM.symm x)) := by
  by_cases hx : |x.2 - c| ≤ 1 / 40
  · have e : movePoint g x = (x.1, x.2 + (g c - c)) := Prod.ext rfl (hc _ hx)
    have h₁ := cornerSize_translate c (g c - c) x
    have h₂ := cornerDeriv_translate c (g c - c) x
    rw [add_sub_cancel] at h₁ h₂
    rw [e]
    exact ⟨congrArg core₀ h₁, fun _ => h₂⟩
  · have h0 : punctureCut core₀ c x = 0 := profile_of_ge (by norm_num)
      (not_lt.1 fun hlt => hx (abs_sub_le_of_core hlt))
    refine ⟨?_, fun hne => absurd h0 hne⟩
    rw [h0]
    refine profile_of_ge (by norm_num) (not_lt.1 fun hlt => hx ?_)
    have h4 := abs_sub_le_of_core hlt
    have h5 := hg.window hc (not_le.1 hx).le
    have h6 : |g x.2 - g c| = 1 / 40 := le_antisymm h4 h5
    exact absurd h6 (ne_of_gt (by
      rcases lt_or_gt_of_ne (show x.2 ≠ c by rintro rfl; simp at hx) with h7 | h7
      · rw [abs_of_neg (sub_neg.2 (hg.strictMono h7))]
        have h8 : x.2 < c - 1 / 40 := by
          rw [abs_of_neg (sub_neg.2 h7)] at hx
          linarith [not_le.1 hx]
        have := hg.strictMono h8
        rw [hc (c - 1 / 40) (by rw [abs_le]; constructor <;> linarith)] at this
        linarith
      · rw [abs_of_pos (sub_pos.2 (hg.strictMono h7))]
        have h8 : c + 1 / 40 < x.2 := by
          rw [abs_of_pos (sub_pos.2 h7)] at hx
          linarith [not_le.1 hx]
        have := hg.strictMono h8
        rw [hc (c + 1 / 40) (by rw [abs_le]; constructor <;> linarith)] at this
        linarith))

/-- The field that multiplies the term at one to the scaled one, from the structures `A` at the
parameter and `A₁` at one. -/
def shiftField (h : ℝ) (A A₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mainCut core₀ ({0, h} : Finset ℝ) x • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) +
    ∑ c ∈ ({0, h} : Finset ℝ), punctureCut core₀ c x •
      (cornerFactor (A x) (cornerDeriv c (equivRealProdCLM.symm x)) *
        cornerFactor (A₁ x) (cornerDeriv c (equivRealProdCLM.symm x))⁻¹)

/-- **The scaled term moved** is the field of the moved structures times the moved term. -/
theorem moveTerm_scaledTerm (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)
    (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (σ : ℝ) (x : ℝ × ℝ) :
    moveTerm g (scaledTerm ({0, H} : Finset ℝ) K B σ) x =
      shiftField h (fun y => K (σ, movePoint g y)) (fun y => K (1, movePoint g y)) x *
        moveTerm g B x := by
  have g0 : g 0 = 0 := hg.low 0 (by norm_num)
  have gh : g h = H := by rw [hg.high h (by simp)]; ring
  have w0 := hg.punctureCut_movePoint (c := 0)
    (fun s hs => by rw [hg.low s (by linarith [(abs_le.1 hs).2]), g0]; ring) x
  have w1 := hg.punctureCut_movePoint (c := h)
    (fun s hs => by rw [gh]; exact hg.high s hs) x
  rw [g0] at w0
  rw [gh] at w1
  have hne : (0 : ℝ) ≠ h := by linarith
  have hne' : (0 : ℝ) ≠ H := by linarith
  have hterm : ∀ {c c' : ℝ}, (punctureCut core₀ c x ≠ 0 →
      cornerDeriv c' (equivRealProdCLM.symm (movePoint g x)) =
        cornerDeriv c (equivRealProdCLM.symm x)) →
      punctureCut core₀ c x • (cornerShift c' K σ (movePoint g x)).comp (B (movePoint g x)) =
        punctureCut core₀ c x •
          (cornerFactor (K (σ, movePoint g x)) (cornerDeriv c (equivRealProdCLM.symm x)) *
            cornerFactor (K (1, movePoint g x))
              (cornerDeriv c (equivRealProdCLM.symm x))⁻¹ * B (movePoint g x)) :=
    fun {c c'} hk => by
      by_cases h0 : punctureCut core₀ c x = 0
      · rw [h0]
        exact ContinuousLinearMap.ext fun v => by simp
      · rw [cornerShift, hk h0]
        rfl
  simp only [moveTerm, scaledTerm, shiftField, mainCut, Finset.sum_pair hne, Finset.sum_pair hne',
    w0.1, w1.1, hterm w0.2, hterm w1.2]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [smul_apply, add_apply, mul_apply_eq_comp, one_apply_eq_self, map_smul]

/-- The two coefficients of the product of the factors at `k` and at `k⁻¹` are at most one. -/
theorem abs_mul_inv_le (k : ℂ) :
    |k.re * k⁻¹.re| ≤ 1 ∧ |k.re * k⁻¹.im| ≤ 1 ∧ |k.im * k⁻¹.re| ≤ 1 ∧ |k.im * k⁻¹.im| ≤ 1 := by
  have hk : ‖k‖ * ‖k⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact mul_inv_le_one
  have key : ∀ a b : ℝ, |a| ≤ ‖k‖ → |b| ≤ ‖k⁻¹‖ → |a * b| ≤ 1 := fun a b ha hb =>
    (abs_mul a b).trans_le ((mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)).trans hk)
  exact ⟨key _ _ (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _),
    key _ _ (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _),
    key _ _ (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _),
    key _ _ (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)⟩

/-- The product of the two factors as a combination. -/
theorem cornerFactor_mul_cornerFactor (a b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℂ) :
    cornerFactor a k * cornerFactor b k⁻¹ =
      (k.re * k⁻¹.re) • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - (k.re * k⁻¹.im) • b -
        (k.im * k⁻¹.re) • a + (k.im * k⁻¹.im) • (a * b) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, cornerFactor_apply, sub_apply, add_apply, smul_apply,
    one_apply_eq_self, map_sub, map_smul]
  module

variable {Z : Type*} [TopologicalSpace Z] {S : Set Z}
  {A A₁ : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field of bounded continuous structures is continuous and bounded. -/
theorem isFieldContinuous_shiftField (hh : 1 / 5 ≤ h) (hA : IsFieldContinuous A S)
    (hA₁ : IsFieldContinuous A₁ S) (hAt : ∀ z ∈ S, IsPuncturedTerm (A z))
    (hA₁t : ∀ z ∈ S, IsPuncturedTerm (A₁ z)) :
    IsFieldContinuous (fun z => shiftField h (A z) (A₁ z)) S ∧
      ∀ z ∈ S, IsPuncturedTerm (shiftField h (A z) (A₁ z)) := by
  have hsp := isSpaced_pair hh
  have hcut : ∀ c x, |punctureCut core₀ c x| ≤ 1 := fun c x => by
    obtain ⟨h0, h1⟩ : punctureCut core₀ c x ∈ Icc (0 : ℝ) 1 := profile_mem_Icc _ _ _
    rwa [abs_of_nonneg h0]
  have hmain : ∀ x, |mainCut core₀ ({0, h} : Finset ℝ) x| ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := mainCut_mem hsp x
    rwa [abs_of_nonneg h0]
  have hb : ∀ {F : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ z ∈ S, IsPuncturedTerm (F z)) → ∀ z ∈ S, ∃ B, ∀ x ∈ interior strip, ‖F z x‖ ≤ B :=
    fun hF z hz => (hF z hz).bounded
  have hAA : IsFieldContinuous (fun z x => A z x * A₁ z x) S := hA.mul hA₁ (hb hAt) (hb hA₁t)
  refine ⟨?_, fun z hz => ?_⟩
  · have hfac : ∀ c, IsFieldContinuous (fun z x =>
        cornerFactor (A z x) (cornerDeriv c (equivRealProdCLM.symm x)) *
          cornerFactor (A₁ z x) (cornerDeriv c (equivRealProdCLM.symm x))⁻¹) S := fun c => by
      set k := fun x : ℝ × ℝ => cornerDeriv c (equivRealProdCLM.symm x)
      refine ((((IsFieldContinuous.const (fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).smul
          (θ := fun x => (k x).re * (k x)⁻¹.re) fun x _ => (abs_mul_inv_le _).1).sub
        (hA₁.smul (θ := fun x => (k x).re * (k x)⁻¹.im) fun x _ => (abs_mul_inv_le _).2.1)).sub
        (hA.smul (θ := fun x => (k x).im * (k x)⁻¹.re) fun x _ => (abs_mul_inv_le _).2.2.1)).add
        (hAA.smul (θ := fun x => (k x).im * (k x)⁻¹.im) fun x _ => (abs_mul_inv_le _).2.2.2)
          |>.congr fun z _ x _ => cornerFactor_mul_cornerFactor _ _ _
    refine (((IsFieldContinuous.const (fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).smul
      (θ := mainCut core₀ ({0, h} : Finset ℝ)) fun x _ => hmain x).add
      (((hfac 0).smul (θ := punctureCut core₀ 0) fun x _ => hcut 0 x).add
        ((hfac h).smul (θ := punctureCut core₀ h) fun x _ => hcut h x))).congr fun z _ x _ => ?_
    simp [shiftField, Finset.sum_pair (show (0 : ℝ) ≠ h by linarith)]
  · obtain ⟨hAc, B, hB⟩ := hAt z hz
    obtain ⟨hA₁c, B₁, hB₁⟩ := hA₁t z hz
    refine ⟨?_, 1 * ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ + ∑ _c ∈ ({0, h} : Finset ℝ),
      1 * (1 * ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ + 1 * |B₁| + 1 * |B| + 1 * (|B| * |B₁|)),
      fun x hx => ?_⟩
    · have hd : ∀ c ∈ ({0, h} : Finset ℝ), ContinuousOn
          (fun x => cornerDeriv c (equivRealProdCLM.symm x)) (interior strip) := fun c hc =>
        (continuousOn_cornerDeriv hc).mono fun x hx => interior_strip_subset hx
      refine ((contDiff_mainCut (contDiff_profile _ _) _).continuous.continuousOn.smul
        continuousOn_const).add (continuousOn_finsetSum _ fun c hc => ?_)
      refine (contDiff_punctureCut (contDiff_profile _ _) c).continuous.continuousOn.smul ?_
      simp only [cornerFactor]
      have hi : ContinuousOn (fun x => (cornerDeriv c (equivRealProdCLM.symm x))⁻¹)
          (interior strip) :=
        (hd c hc).inv₀ fun x hx => cornerDeriv_ne_zero hc (interior_strip_subset hx)
      exact (((Complex.continuous_re.comp_continuousOn (hd c hc)).smul continuousOn_const).sub
        ((Complex.continuous_im.comp_continuousOn (hd c hc)).smul hAc)).mul
          (((Complex.continuous_re.comp_continuousOn hi).smul continuousOn_const).sub
            ((Complex.continuous_im.comp_continuousOn hi).smul hA₁c))
    · refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun c _ => ?_)))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hmain x) (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, cornerFactor_mul_cornerFactor]
        refine mul_le_mul (hcut c x) ?_ (norm_nonneg _) zero_le_one
        obtain ⟨e₁, e₂, e₃, e₄⟩ := abs_mul_inv_le (cornerDeriv c (equivRealProdCLM.symm x))
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        all_goals rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_right e₁ (norm_nonneg _)
        · exact mul_le_mul e₂ ((hB₁ x hx).trans (le_abs_self _)) (norm_nonneg _) zero_le_one
        · exact mul_le_mul e₃ ((hB x hx).trans (le_abs_self _)) (norm_nonneg _) zero_le_one
        · exact mul_le_mul e₄ ((norm_mul_le _ _).trans (mul_le_mul
            ((hB x hx).trans (le_abs_self _)) ((hB₁ x hx).trans (le_abs_self _))
            (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _) zero_le_one

/-- **The square of moved scalings is norm continuous.** -/
theorem continuousOn_moved_square {φ : Fin 4 → Fin d → ℝ} (hh : 1 / 5 ≤ h) {H : ℝ → ℝ}
    (hH : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 5 ≤ H τ) {g : ℝ → ℝ → ℝ}
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, IsHeightMove h (H τ) (g τ))
    {K : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, IsFramedStrip ({0, H τ} : Finset ℝ) (K τ) (B τ) (φ 3) (φ 0)
      (cornerEnds (H τ) φ))
    (hw : IsFieldContinuous (fun τ x => deriv (g τ) x.2) (Icc 0 1))
    (hA : IsFieldContinuous (fun (z : ℝ × ℝ) x => K z.1 (z.2, movePoint (g z.1) x))
      (Icc 0 1 ×ˢ Icc 0 1))
    {D : ℝ × ℝ → RectangleW d hh →L[ℝ] RectangleE d h}
    (hD : ∀ z : ℝ × ℝ, ∀ hz : z.1 ∈ Icc (0 : ℝ) 1, z.2 ∈ Icc (0 : ℝ) 1 →
      D z = moveOperator (hg z.1 hz) hh (hH z.1 hz)
        (rectangleFramedMap (hH z.1 hz) (K z.1) (B z.1) z.2))
    (hone : ContinuousOn (fun τ => D (τ, 1)) (Icc 0 1)) :
    ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1) := by
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set w := fun (z : ℝ × ℝ) (x : ℝ × ℝ) =>
    deriv (g z.1) x.2 • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  set A := fun (z : ℝ × ℝ) x => K z.1 (z.2, movePoint (g z.1) x)
  have hproj : MapsTo (fun z : ℝ × ℝ => (z.1, (1 : ℝ))) Q Q := fun z hz => ⟨hz.1, h1⟩
  have hA₁ : IsFieldContinuous (fun z => A (z.1, 1)) Q := hA.comp (by fun_prop) hproj
  have hwc : IsFieldContinuous w Q := fun z₀ hz₀ ε hε => by
    have hn : 0 < ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ + 1 := by positivity
    filter_upwards [(continuousOn_fst z₀ hz₀).tendsto_nhdsWithin (fun z hz => hz.1)
      |>.eventually (hw z₀.1 hz₀.1 (ε / (‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ + 1))
        (by positivity))] with z hz x hx
    have e : ∀ a b : ℝ, a • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - b • 1 = (a - b) • 1 :=
      fun a b => ContinuousLinearMap.ext fun v => by
        simp only [sub_apply, smul_apply, one_apply_eq_self]
        module
    simp only [w, e]
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (hz x hx) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith
  have hwt : ∀ z ∈ Q, IsPuncturedTerm (w z) := fun z hz => by
    obtain ⟨M, hM⟩ := (hg z.1 hz.1).exists_deriv_le
    refine ⟨(((hg z.1 hz.1).contDiff.continuous_deriv (by simp)).comp
      continuous_snd).continuousOn.smul continuousOn_const,
      M * ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖, fun x _ => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ((hg z.1 hz.1).deriv_pos _)]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hmem : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → MapsTo (movePoint (g τ)) (interior strip)
      (puncturedStrip ({0, H τ} : Finset ℝ)) := fun hτ x hx =>
    (hg _ hτ).mapsTo_puncturedStrip (interior_strip_subset hx)
  have hAt : ∀ z ∈ Q, IsPuncturedTerm (A z) := fun z hz => by
    obtain ⟨M, hM⟩ := exists_bound_family (hK _ hz.1) (isSpaced_pair (hH _ hz.1))
    exact ⟨(continuousOn_slice (hK _ hz.1) hz.2).comp
      (hg _ hz.1).continuous_movePoint.continuousOn (hmem hz.1),
      M, fun x hx => hM _ hz.2 _ (hmem hz.1 hx)⟩
  obtain ⟨hN, hNt⟩ := isFieldContinuous_shiftField hh hA hA₁ hAt fun z hz => hAt _ (hproj hz)
  have hD₁ : ContinuousOn (fun z : ℝ × ℝ => D (z.1, 1)) Q :=
    hone.comp continuousOn_fst fun z hz => hz.1
  refine (((hwc.continuousOn_derivativePart hh hA hwt hAt).add
    ((hN.continuousOn_multiplier hNt).clm_comp (hD₁.sub
      (hwc.continuousOn_derivativePart hh hA₁ hwt fun z hz => hAt _ (hproj hz))))).congr
    fun z hz => ?_)
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  set C := ({0, h} : Finset ℝ)
  obtain ⟨hKA, hKB⟩ := isPuncturedTerm_scaled (hK _ hz.1) (hH _ hz.1) hz.2
  obtain ⟨hKA₁, hKB₁⟩ := isPuncturedTerm_scaled (hK _ hz.1) (hH _ hz.1) h1
  set P := derivativePart hh (w z) (A z)
  set P₁ := derivativePart hh (w z) (A (z.1, 1))
  set N := multiplier h (shiftField h (A z) (A (z.1, 1)))
  show D z ξ =ᵐ[_] (P ξ + N (D (z.1, 1) ξ - P₁ ξ) : RectangleE d h)
  rw [hD z hz.1 hz.2, hD (z.1, 1) hz.1 h1, rectangleFramedMap, rectangleFramedMap]
  filter_upwards [coeFn_moveOperator_fieldMap (hg z.1 hz.1) hh (hH _ hz.1) hKA hKB ξ,
    coeFn_moveOperator_fieldMap (hg z.1 hz.1) hh (hH _ hz.1) hKA₁ hKB₁ ξ,
    Lp.coeFn_add (P ξ) (N (moveOperator (hg z.1 hz.1) hh (hH _ hz.1) (rectangleFieldMap
      (hH _ hz.1) (fun x => K z.1 (1, x)) (scaledTerm ({0, H z.1} : Finset ℝ) (K z.1) (B z.1) 1))
        ξ - P₁ ξ)),
    coeFn_multiplier (hNt z hz) (moveOperator (hg z.1 hz.1) hh (hH _ hz.1) (rectangleFieldMap
      (hH _ hz.1) (fun x => K z.1 (1, x)) (scaledTerm ({0, H z.1} : Finset ℝ) (K z.1) (B z.1) 1))
        ξ - P₁ ξ),
    Lp.coeFn_sub (moveOperator (hg z.1 hz.1) hh (hH _ hz.1) (rectangleFieldMap (hH _ hz.1)
      (fun x => K z.1 (1, x)) (scaledTerm ({0, H z.1} : Finset ℝ) (K z.1) (B z.1) 1)) ξ) (P₁ ξ),
    coeFn_derivativePart (hh := hh) (hwt z hz) (hAt z hz) ξ,
    coeFn_derivativePart (hh := hh) (hwt z hz) (hAt _ (hproj hz)) ξ, ae_mem_interior C]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hx
  have hB₁ : moveTerm (g z.1) (scaledTerm ({0, H z.1} : Finset ℝ) (K z.1) (B z.1) 1) x =
      moveTerm (g z.1) (B z.1) x := by
    simp only [moveTerm, scaledTerm_one (hK _ hz.1) (hmem hz.1 hx)]
  rw [h₁, h₃, Pi.add_apply, h₆, h₄, h₅, Pi.sub_apply, h₂, h₇, hB₁,
    moveTerm_scaledTerm (hg _ hz.1) hh (hH _ hz.1)]
  simp only [w, A, smul_apply, one_apply_eq_self, mul_apply_eq_comp, map_smul,
    add_sub_cancel_left]

end FloerTheory.RectangleSigns

end
