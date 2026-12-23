/-
Functions that are bounded with all derivatives at the ends of the punctured half plane.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay

/-!
# Bounds at the ends of a punctured half plane

Near infinity and near each puncture the half plane has the coordinate of a strip.  A function that
is smooth there and bounded with all derivatives can be added, multiplied and inverted, and decays
exponentially with all derivatives as soon as its values do.

## Main definitions

* `KnotContact.IsEndBounded σ g`: `g` is bounded with all derivatives at an end of the strip.
* `KnotContact.endPoint x e`: the coordinate at an end of the half plane with the punctures `x`.

## Main results

* `KnotContact.IsEndBounded.clm_apply`: bounded linear maps applied to functions that decay.
* `KnotContact.IsEndBounded.inverse`: the inverses of linear maps.
* `KnotContact.exists_norm_le_of_ends`: functions that are bounded at all ends are bounded.
-/

open Set
open scoped ContDiff
open FloerAnalysis (HasUniformDerivBounds)

noncomputable section

namespace KnotContact

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {σ R : ℝ} {g : ℂ → F}

/-- The part of the strip beyond `R` at the end `σ`. -/
def stripTail (σ R : ℝ) : Set ℂ :=
  endStrip ∩ {w | R < σ * w.re}

theorem uniqueDiffOn_stripTail (σ R : ℝ) : UniqueDiffOn ℝ (stripTail σ R) :=
  uniqueDiffOn_endStrip.inter (isOpen_endSide σ R)

theorem iteratedFDerivWithin_stripTail (g : ℂ → F) (n : ℕ) {w : ℂ} (hw : w ∈ stripTail σ R) :
    iteratedFDerivWithin ℝ n g (stripTail σ R) w = iteratedFDerivWithin ℝ n g endStrip w :=
  iteratedFDerivWithin_inter_open (isOpen_endSide σ R) hw.2

theorem stripTail_subset {R' : ℝ} (h : R ≤ R') : stripTail σ R' ⊆ stripTail σ R :=
  fun _ hw => ⟨hw.1, h.trans_lt hw.2⟩

/-- Far out at the end `σ` of the strip the function `g` is smooth and bounded with all
derivatives. -/
def IsEndBounded (σ : ℝ) (g : ℂ → F) : Prop :=
  ∃ R, HasUniformDerivBounds ⊤ (fun _ : Unit => g) (stripTail σ R)

theorem isEndBounded_of_bounds (hσ : σ = 1 ∨ σ = -1) (hg : ContDiffOn ℝ ∞ g (stripTail σ R))
    (hb : ∀ n : ℕ, ∃ C N : ℝ, ∀ w ∈ endStrip, N ≤ σ * w.re →
      ‖iteratedFDerivWithin ℝ n g endStrip w‖ ≤ C) : IsEndBounded σ g := by
  have hu := uniqueDiffOn_stripTail σ (R + 1)
  have hg' := hg.mono (stripTail_subset (show R ≤ R + 1 by linarith))
  refine ⟨R + 1, fun _ => hg', fun n _ => ?_⟩
  obtain ⟨C, N, hC⟩ := hb n
  have hK : IsCompact (endStrip ∩ {w | R + 1 ≤ σ * w.re ∧ σ * w.re ≤ N}) := by
    refine ((isCompact_Icc (a := -(|R + 1| + |N|)) (b := |R + 1| + |N|)).reProdIm
      (isCompact_Icc (a := 0) (b := Real.pi))).of_isClosed_subset ?_ ?_
    · exact ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)).inter
        ((isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)).inter
          (isClosed_le (continuous_const.mul Complex.continuous_re) continuous_const))
    · rintro w ⟨h1, h2, h3⟩
      refine Complex.mem_reProdIm.2 ⟨?_, h1⟩
      have h4 := neg_abs_le (R + 1)
      have h5 := le_abs_self N
      have h6 := abs_nonneg (R + 1)
      have h7 := abs_nonneg N
      rcases hσ with rfl | rfl <;> constructor <;> linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
      (uniqueDiffOn_stripTail σ R)).mono fun w hw => ⟨hw.1, by
        show R < σ * w.re
        linarith [hw.2.1]⟩)
  refine ⟨max C C₀, fun _ w hw => ?_⟩
  rw [iteratedFDerivWithin_stripTail g n hw]
  have hw2 : R + 1 < σ * w.re := hw.2
  rcases le_total N (σ * w.re) with h | h
  · exact (hC w hw.1 h).trans (le_max_left _ _)
  · have := hC₀ w ⟨hw.1, hw2.le, h⟩
    rw [iteratedFDerivWithin_stripTail g n ⟨hw.1, by show R < σ * w.re; linarith⟩] at this
    exact this.trans (le_max_right _ _)

/-- Exponentially decaying functions are bounded with all derivatives. -/
theorem IsExpDecaying.isEndBounded (hσ : σ = 1 ∨ σ = -1) (h : IsExpDecaying σ g)
    (hg : ContDiffOn ℝ ∞ g (stripTail σ R)) : IsEndBounded σ g :=
  isEndBounded_of_bounds hσ hg fun n => by
    obtain ⟨δ, hδ, C, N, hC⟩ := h n
    refine ⟨|C|, max N 0, fun w hw hN => (hC w hw (le_of_max_le_left hN)).trans ?_⟩
    have h1 : Real.exp (-δ * (σ * w.re)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [le_of_max_le_right hN])
    calc C * Real.exp (-δ * (σ * w.re)) ≤ |C| * Real.exp (-δ * (σ * w.re)) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _

/-- A function that is bounded with all derivatives decays if its values do. -/
theorem IsEndBounded.isExpDecaying (hσ : σ = 1 ∨ σ = -1) (h : IsEndBounded σ g) {δ M N : ℝ}
    (hδ : 0 < δ) (hs : ∀ w ∈ endStrip, N ≤ σ * w.re → ‖g w‖ ≤ M * Real.exp (-δ * (σ * w.re))) :
    IsExpDecaying σ g := by
  obtain ⟨R, hR⟩ := h
  have hsub : {x ∈ endStrip | max N (R + 1) ≤ σ * x.re} ⊆ stripTail σ R := fun w hw => ⟨hw.1, by
    show R < σ * w.re
    linarith [le_of_max_le_right hw.2]⟩
  refine ScaledHalfPlane.isExpDecaying_of_bounded (R := max N (R + 1)) hσ ((hR.1 ()).mono hsub)
    (fun n => ?_) hδ fun x hx hx' => hs x hx (le_of_max_le_left hx')
  obtain ⟨C, hC⟩ := hR.2 n le_top
  refine ⟨C, max N (R + 1), fun x hx hx' => ?_⟩
  have h1 := hC () x (hsub ⟨hx, hx'⟩)
  rwa [iteratedFDerivWithin_stripTail g n (hsub ⟨hx, hx'⟩)] at h1

private theorem mono_tail (h : HasUniformDerivBounds ⊤ (fun _ : Unit => g) (stripTail σ R))
    {R' : ℝ} (hR : R ≤ R') : HasUniformDerivBounds ⊤ (fun _ : Unit => g) (stripTail σ R') :=
  h.mono (stripTail_subset hR) (uniqueDiffOn_stripTail _ _) (uniqueDiffOn_stripTail _ _)

theorem IsEndBounded.bilinear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {g' : ℂ → G}
    (h : IsEndBounded σ g) (h' : IsEndBounded σ g') (B : F →L[ℝ] G →L[ℝ] H) :
    IsEndBounded σ fun w => B (g w) (g' w) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  exact ⟨max R R', (mono_tail hR (le_max_left _ _)).bilinear (mono_tail hR' (le_max_right _ _)) B
    (uniqueDiffOn_stripTail _ _)⟩

theorem IsEndBounded.add {g' : ℂ → F} (h : IsEndBounded σ g) (h' : IsEndBounded σ g') :
    IsEndBounded σ fun w => g w + g' w := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  exact ⟨max R R', (mono_tail hR (le_max_left _ _)).add (mono_tail hR' (le_max_right _ _))
    (uniqueDiffOn_stripTail _ _)⟩

theorem IsEndBounded.clm_comp (h : IsEndBounded σ g) (L : F →L[ℝ] G) :
    IsEndBounded σ fun w => L (g w) :=
  h.imp fun _ hR => hR.clm_comp L (uniqueDiffOn_stripTail _ _)

/-- Functions of the imaginary part. -/
theorem isEndBounded_im (hσ : σ = 1 ∨ σ = -1) {T : ℝ → F} (hT : ContDiffOn ℝ ∞ T (Icc 0 Real.pi)) :
    IsEndBounded σ fun w => T w.im := by
  have hu : UniqueDiffOn ℝ (Icc 0 Real.pi) := uniqueDiffOn_Icc Real.pi_pos
  have hpre : Complex.imCLM ⁻¹' Icc 0 Real.pi = endStrip := rfl
  refine isEndBounded_of_bounds (R := 0) hσ
    ((hT.comp Complex.imCLM.contDiff.contDiffOn fun w hw => hw).mono inter_subset_left) fun n => ?_
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hT.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top) hu)
  refine ⟨C * ‖Complex.imCLM‖ ^ n, 0, fun w hw _ => ?_⟩
  have h := Complex.imCLM.iteratedFDerivWithin_comp_right (i := n) hT hu
    (hpre ▸ uniqueDiffOn_endStrip) (x := w) hw (by exact_mod_cast le_top)
  rw [hpre] at h
  change ‖iteratedFDerivWithin ℝ n (T ∘ Complex.imCLM) endStrip w‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  exact hC _ hw

/-- A function that tends to one of the imaginary part. -/
theorem IsExpDecaying.isEndBounded_of_sub (hσ : σ = 1 ∨ σ = -1) {T : ℝ → F}
    (h : IsExpDecaying σ fun w => g w - T w.im) (hT : ContDiffOn ℝ ∞ T (Icc 0 Real.pi))
    (hg : ContDiffOn ℝ ∞ g (stripTail σ R)) : IsEndBounded σ g := by
  have h1 : ContDiffOn ℝ ∞ (fun w : ℂ => T w.im) (stripTail σ R) :=
    (hT.comp Complex.imCLM.contDiff.contDiffOn fun w hw => hw).mono
      (t := stripTail σ R) fun w hw => hw.1
  simpa using (h.isEndBounded hσ (hg.sub h1)).add (isEndBounded_im hσ hT)

/-- A bounded field of linear maps applied to a decaying function. -/
theorem IsEndBounded.clm_apply (hσ : σ = 1 ∨ σ = -1) {A : ℂ → F →L[ℝ] G} (hA : IsEndBounded σ A)
    (h : IsExpDecaying σ g) (hg : ContDiffOn ℝ ∞ g (stripTail σ R)) :
    IsExpDecaying σ fun w => A w (g w) := by
  have h1 := hA.bilinear (h.isEndBounded hσ hg) (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
  obtain ⟨R₁, hR₁⟩ := hA
  obtain ⟨C₁, hC₀, hC₁⟩ := hR₁.exists_norm_le
  obtain ⟨δ, hδ, C, N, hC⟩ := h 0
  refine h1.isExpDecaying hσ (M := C₁ * C) (N := max N (R₁ + 1)) hδ fun w hw hN => ?_
  have h2 := hC w hw (le_of_max_le_left hN)
  rw [norm_iteratedFDerivWithin_zero] at h2
  have h3 := hC₁ () w ⟨hw, by show R₁ < σ * w.re; linarith [le_of_max_le_right hN]⟩
  rw [mul_assoc]
  exact ((A w).le_opNorm _).trans (mul_le_mul h3 h2 (norm_nonneg _) hC₀)

/-- The inverses of linear maps that tend to invertible ones. -/
theorem IsEndBounded.inverse [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {A : ℂ → F →L[ℝ] G} (hA : IsEndBounded σ A) {T : ℝ → F →L[ℝ] G}
    (hT : ContinuousOn T (Icc 0 Real.pi)) (hTi : ∀ θ ∈ Icc 0 Real.pi, (T θ).IsInvertible)
    (h : ∀ ε > 0, ∃ N, ∀ w ∈ endStrip, N ≤ σ * w.re → ‖A w - T w.im‖ ≤ ε)
    (hi : ∀ w ∈ stripTail σ R, (A w).IsInvertible) :
    IsEndBounded σ fun w => (A w).inverse := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun θ => (T θ).inverse) (s := Icc 0 Real.pi) fun θ hθ => by
      obtain ⟨e, he⟩ := hTi θ hθ
      exact (he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt).comp_continuousWithinAt
        (hT θ hθ)
  have hM1 : 0 < |M| + 1 := by positivity
  obtain ⟨N, hN⟩ := h (2 * (|M| + 1))⁻¹ (by positivity)
  obtain ⟨R', hR'⟩ := hA
  refine ⟨max (max R R') N, (mono_tail hR' ((le_max_right R R').trans (le_max_left _ _))).inverse
    (uniqueDiffOn_stripTail _ _) (c := (2 * (|M| + 1))⁻¹) (by positivity) fun _ w hw => ⟨hi w
      (stripTail_subset ((le_max_left _ _).trans (le_max_left _ _)) hw), fun v => ?_⟩⟩
  · obtain ⟨e, he⟩ := hTi w.im hw.1
    have h1 : ‖v‖ ≤ (|M| + 1) * ‖T w.im v‖ := by
      have h2 : (T w.im).inverse (T w.im v) = v := by rw [← he]; simp
      have h3 : ‖(T w.im).inverse‖ ≤ |M| + 1 := (hM w.im hw.1).trans (by linarith [le_abs_self M])
      calc ‖v‖ = ‖(T w.im).inverse (T w.im v)‖ := by rw [h2]
        _ ≤ (|M| + 1) * ‖T w.im v‖ := ContinuousLinearMap.le_of_opNorm_le _ h3 _
    have h4 := ContinuousLinearMap.le_of_opNorm_le _
      (hN w hw.1 ((le_max_right _ _).trans (le_of_lt hw.2))) v
    have h5 : ‖T w.im v‖ ≤ ‖A w v‖ + ‖(A w - T w.im) v‖ := by
      have : T w.im v = A w v - (A w - T w.im) v := by simp
      rw [this]
      exact norm_sub_le _ _
    have h6 : (|M| + 1)⁻¹ * ‖v‖ ≤ ‖T w.im v‖ := by
      rw [inv_mul_le_iff₀ hM1]
      exact h1
    have h7 : (2 * (|M| + 1))⁻¹ = (|M| + 1)⁻¹ / 2 := by rw [mul_inv]; ring
    rw [h7] at h4 ⊢
    linarith

variable {k : ℕ} {x : Fin k → ℝ}

theorem add_exp_mem {w : ℂ} (hw : w ∈ endStrip) (a : ℝ) : a + Complex.exp w ∈ upperHalf := by
  simpa [upperHalf] using mapsTo_exp_upperHalf hw

/-- The sign of an end of the punctured half plane; `none` is infinity. -/
def endSign (e : Option (Fin k)) : ℝ :=
  e.elim 1 fun _ => -1

/-- The point with the strip coordinate `w` at the end `e`. -/
def endPoint (x : Fin k → ℝ) (e : Option (Fin k)) (w : ℂ) : ℂ :=
  (e.elim 0 x : ℝ) + Complex.exp w

theorem endSign_eq (e : Option (Fin k)) : endSign e = 1 ∨ endSign e = -1 := by
  cases e
  exacts [.inl rfl, .inr rfl]

theorem endPoint_none : endPoint x none = Complex.exp := by
  ext w
  simp [endPoint]

/-- Far out an end lies in the punctured half plane. -/
theorem exists_mapsTo_endPoint (x : Fin k → ℝ) (e : Option (Fin k)) :
    ∃ R, MapsTo (endPoint x e) (stripTail (endSign e) R) (puncturedHalf x) := by
  cases e with
  | none =>
    refine ⟨∑ i, |x i|, fun w hw => ⟨add_exp_mem hw.1 _, fun i hi => ?_⟩⟩
    rw [endPoint_none] at hi
    have h1 : ∑ i, |x i| < 1 * w.re := hw.2
    have h2 := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h3 := congrArg norm hi
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h3
    linarith [Real.add_one_le_exp w.re]
  | some i =>
    have ho : IsOpen {z : ℂ | ∀ j, x j ≠ x i → z ≠ x j} := by
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases hj : x j = x i
      · simp [hj]
      · simp only [ne_eq, hj, not_false_eq_true, forall_const]
        exact isOpen_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho (x i) fun j hj h =>
      hj (Complex.ofReal_injective h).symm
    refine ⟨-Real.log r, fun w hw => ⟨add_exp_mem hw.1 _, fun j hj => ?_⟩⟩
    have h1 : -Real.log r < -1 * w.re := hw.2
    by_cases hji : x j = x i
    · rw [endPoint, Option.elim_some, hji, add_eq_left] at hj
      exact Complex.exp_ne_zero w hj
    · refine hball (a := endPoint x (some i) w) ?_ j hji hj
      rw [mem_ball_iff_norm, endPoint, Option.elim_some, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hr).1 (by linarith)

/-- A map that is continuous on the punctured half plane and bounded at its ends is bounded. -/
theorem exists_norm_le_of_ends {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (puncturedHalf x))
    (h : ∀ e, ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ endSign e * w.re → ‖f (endPoint x e w)‖ ≤ C) :
    ∃ C, ∀ z ∈ puncturedHalf x, ‖f z‖ ≤ C := by
  choose C R hC using h
  let K : Set ℂ := (Metric.closedBall 0 (Real.exp (R none)) ∩ upperHalf) ∩
    ⋂ i, {z | Real.exp (-R (some i)) ≤ ‖z - x i‖}
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).inter_right
      (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hf.mono fun z hz => ⟨hz.1.2, fun i hi => by
    have : Real.exp (-R (some i)) ≤ ‖z - x i‖ := mem_iInter.1 hz.2 i
    rw [hi, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this⟩)
  have hlog : ∀ z : ℂ, 0 ≤ z.im → Complex.log z ∈ endStrip := fun z hz => by
    simp [endStrip, Complex.log_im, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi]
  refine ⟨|C₀| + ∑ e, |C e|, fun z hz => ?_⟩
  have hle (e : Option (Fin k)) : C e ≤ |C₀| + ∑ e, |C e| := by
    have := Finset.single_le_sum (f := fun e => |C e|) (fun i _ => abs_nonneg _) (Finset.mem_univ e)
    linarith [le_abs_self (C e), abs_nonneg C₀]
  by_cases hzK : z ∈ K
  · have := hC₀ z hzK
    linarith [le_abs_self C₀, Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => abs_nonneg (C e)]
  · have h2 : ¬(‖z‖ ≤ Real.exp (R none) ∧ ∀ i, Real.exp (-R (some i)) ≤ ‖z - x i‖) := fun h =>
      hzK ⟨⟨mem_closedBall_zero_iff.2 h.1, hz.1⟩, mem_iInter.2 h.2⟩
    rw [not_and_or, not_le, not_forall] at h2
    rcases h2 with h2 | ⟨i, h2⟩
    · have h0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h2)
      have := hC none (Complex.log z) (hlog z hz.1) (by
        rw [Complex.log_re, endSign, Option.elim_none, one_mul]
        exact (Real.le_log_iff_exp_le (norm_pos_iff.2 h0)).2 h2.le)
      rw [endPoint_none, Complex.exp_log h0] at this
      exact this.trans (hle _)
    · have h0 : z - x i ≠ 0 := sub_ne_zero.2 (hz.2 i)
      have := hC (some i) (Complex.log (z - x i)) (hlog _ (by simpa using hz.1)) (by
        rw [Complex.log_re, endSign, Option.elim_some, neg_one_mul, le_neg]
        exact (Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).2 (not_le.1 h2).le)
      rw [endPoint, Option.elim_some, Complex.exp_log h0, add_sub_cancel] at this
      exact this.trans (hle _)

end KnotContact

end
