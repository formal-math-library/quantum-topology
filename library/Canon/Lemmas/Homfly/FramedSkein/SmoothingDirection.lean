/-
The direction of the smoothing in a framed skein triple.
-/
import Canon.Lemmas.Homfly.FramedSkein.Linking
import Canon.Lemmas.Skein.FramedSkein.CrossingReverse

/-!
# The direction of the smoothing

The third link of a framed skein triple runs in the directions of the first one.  So the smoothing
of the Hopf link does not form a triple with the two Hopf links when it is run backwards, whatever
the ball in which the crossing is seen.

## Main statements

* `Homfly.false_of_runsAlong_reverse`: a link does not run along another one and along the same one
  run backwards.
* `Homfly.not_isFramedSkeinTriple_hopf_reverse`
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set
open Skein Skein.HopfTriple Skein.TorusChart Skein.CrossingJump

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function with integral values does not increase strictly on an interval. -/
theorem not_strictMonoOn_of_int {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ u ∈ Ioo a b, ∃ k : ℤ, f u = k) : ¬ StrictMonoOn f (Ioo a b) := by
  intro h
  have hg : StrictMonoOn (fun u => ⌊f u⌋) (Ioo a b) := fun u hu v hv huv => by
    obtain ⟨k, hk⟩ := hf u hu
    obtain ⟨l, hl⟩ := hf v hv
    have := h hu hv huv
    simp only [hk, hl, Int.floor_intCast] at this ⊢
    exact_mod_cast this
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have hs : Icc c d ⊆ Ioo a b := fun u hu => ⟨hac.trans_le hu.1, hu.2.trans_lt hdb⟩
  refine Icc_infinite hcd (Finite.of_injOn (t := Icc ⌊f c⌋ ⌊f d⌋) (fun u hu => ⟨?_, ?_⟩)
    (hg.injOn.mono hs) (finite_Icc _ _))
  · exact hg.monotoneOn (hs (left_mem_Icc.2 hcd.le)) (hs hu) hu.1
  · exact hg.monotoneOn (hs hu) (hs (right_mem_Icc.2 hcd.le)) hu.2

/-- A link does not run along another one and along the same one run backwards. -/
theorem false_of_runsAlong_reverse {n m : ℕ} {U V : Set M} {b : Fin n → ℝ × ℝ → M}
    {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c) (h : RunsAlong U b c)
    (h' : RunsAlong V b fun j p => c j (-p.1, p.2)) {i : Fin n} {s : ℝ} (hU : b i (s, 0) ∉ U)
    (hV : b i (s, 0) ∉ V) : False := by
  obtain ⟨j, ε, ρ, hε, hρ, he⟩ := h i s hU
  obtain ⟨j', ε', ρ', hε', hρ', he'⟩ := h' i s hV
  have hl : Ioo (s - min ε ε') (s + min ε ε') ⊆ Ioo (s - ε) (s + ε) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε ε']) (by linarith [min_le_left ε ε'])
  have hr : Ioo (s - min ε ε') (s + min ε ε') ⊆ Ioo (s - ε') (s + ε') :=
    Ioo_subset_Ioo (by linarith [min_le_right ε ε']) (by linarith [min_le_right ε ε'])
  refine not_strictMonoOn_of_int (f := fun u => ρ u + ρ' u)
    (by linarith [lt_min hε hε'] : s - min ε ε' < s + min ε ε') (fun u hu => ?_)
    ((hρ.mono hl).add (hρ'.mono hr))
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨-, -, k, hk⟩ := hc.2.2.2.1 j j' (ρ u) 0 (-ρ' u) 0 h0 h0
    ((he u (hl hu)).trans (he' u (hr hu)).symm)
  exact ⟨-k, by push_cast; linarith⟩

end General

/-- Where the periodic hill vanishes the two Hopf links agree. -/
theorem minusBands_swap_eq_of_hillP_eq_zero (i : Fin 2) {s : ℝ} (hs : hillP s = 0) (t : ℝ) :
    ![minusBands 1, minusBands 0] i (s, t) = plusBands i (s, t) := by
  fin_cases i
  · show torusChart (swap (underCore (s, t))) = torusChart (overCore (s, t))
    congr 1
    ext k
    fin_cases k <;> simp [hs]
  · show torusChart (swap (overCore (s, t))) = torusChart (underCore (s, t))
    congr 1
    ext k
    fin_cases k <;> simp [hs]

/-- If the two Hopf links differ throughout the middle third of a window, it ends before the middle
of the band. -/
theorem window_ne_half {i : Fin 2} {t₀ c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ![minusBands 1, minusBands 0] i (t₀ + c * x, 0) ≠ plusBands i (t₀ + c * x, 0))
    {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (k : ℤ) : t₀ + c * x ≠ 1 / 2 + k := by
  have hh : ∀ x ∈ Ioo (-1 : ℝ) 1, hillP (t₀ + c * x) ≠ 0 := fun x hx h0 =>
    h x hx (minusBands_swap_eq_of_hillP_eq_zero i h0 0)
  set r := round t₀
  have h0 := abs_lt.1 ((hillP_eq_zero_or t₀).resolve_left (by simpa using hh 0 (by norm_num)))
  have h1 : c ≤ r + 1 / 10 - t₀ := by
    by_contra hlt
    have hy : 0 < r + 1 / 10 - t₀ := by linarith [h0.2]
    refine hh ((r + 1 / 10 - t₀) / c)
      ⟨by linarith [div_pos hy hc], (div_lt_one hc).2 (not_le.1 hlt)⟩ ?_
    rw [mul_div_cancel₀ _ hc.ne']
    exact hillP_eq_zero_of_mem (k := r) (by linarith) (by linarith)
  have h2 : c ≤ t₀ - r + 1 / 10 := by
    by_contra hlt
    have hy : 0 < t₀ - r + 1 / 10 := by linarith [h0.1]
    refine hh (-((t₀ - r + 1 / 10) / c))
      ⟨by linarith [(div_lt_one hc).2 (not_le.1 hlt)], by linarith [div_pos hy hc]⟩ ?_
    rw [mul_neg, mul_div_cancel₀ _ hc.ne']
    exact hillP_eq_zero_of_mem (k := r - 1) (by push_cast; linarith) (by push_cast; linarith)
  intro he
  have h3 : c * x ≤ 3 * c := by nlinarith [hx.2]
  have h4 : -(3 * c) ≤ c * x := by nlinarith [hx.1]
  have h5 : (k : ℝ) < r := by linarith
  have h6 : (r : ℝ) < k + 1 := by linarith
  have h5' : k < r := by exact_mod_cast h5
  have h6' : r < k + 1 := by exact_mod_cast h6
  omega

/-- In whatever ball the two Hopf links differ by a crossing, their bands leave it before the
middle. -/
theorem plusBands_half_notMem {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {i₁ i₂ : Fin 2} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (h : IsCrossingPair φ plusBands ![minusBands 1, minusBands 0] i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (i : Fin 2) : plusBands i (1 / 2, 0) ∉ φ '' standardBall := by
  intro hx
  obtain ⟨p, ⟨hp, hB⟩, hpx⟩ := h.crossing.inter.subset ⟨⟨i, 1 / 2, 0, by norm_num, rfl⟩, hx⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hI : ∀ {x : ℝ}, x ∈ Ioo (-1 : ℝ) 1 → x ∈ Icc (-3 : ℝ) 3 := fun hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : ∀ x, |hill x| ≤ 3 := fun x =>
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
      ((Real.smoothTransition.le_one _).trans (by norm_num))
  have hne : ∀ {x : ℝ} {q q' : EuclideanSpace ℝ (Fin 3)}, x ∈ Ioo (-1 : ℝ) 1 →
      q ∈ standardBall → q' ∈ standardBall → q 2 = hill x → q' 2 = -hill x → φ q ≠ φ q' :=
    fun {x q q'} hx hq hq' h2 h2' he => by
      have : 0 < hill x := Real.smoothTransition_one_sub_mul_self_pos (abs_lt.2 hx)
      have h3 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) (h.crossing.ball.2.2 hq hq' he)
      dsimp only at h3
      linarith
  rcases hp with ⟨hp, hh⟩ | ⟨hp, hh⟩
  · have hs : 4 * p 1 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hp
      constructor <;> linarith
    have hw := h.crossing.upper (p 0) (abs_le.1 (hB 0)) _ hs
    rw [show overStrip (p 0, 4 * p 1) = p by ext k; fin_cases k <;> simp [overStrip, hh],
      hpx] at hw
    obtain ⟨-, -, k, hk⟩ := isBandFamily_plusBands.2.2.2.1 _ _ _ _ _ _ (by norm_num)
      (by rw [abs_mul, h.crossing.abs_e₁, one_mul]; exact abs_le.2 hs) hw.symm
    refine window_ne_half (i := i₁) h₁ (fun x hx heq => ?_) (abs_le.1 (hB 0)) k hk
    have hu := h.crossing.upper x (hI hx) 0 h0
    have hu' := h.upper' x (hI hx) 0 h0
    rw [mul_zero] at hu hu'
    refine hne hx ?_ ?_ rfl rfl (hu.symm.trans (heq.symm.trans hu'))
    all_goals exact forall_abs_le_iff.2 ⟨abs_le.2 (hI hx), by simp [overStrip, oppositeUnderStrip],
      by simpa [overStrip, oppositeUnderStrip] using hle x⟩
  · have hs : 4 * p 0 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hp
      constructor <;> linarith
    have hw := h.crossing.lower (p 1) (abs_le.1 (hB 1)) _ hs
    rw [show underStrip (p 1, 4 * p 0) = p by ext k; fin_cases k <;> simp [underStrip, hh],
      hpx] at hw
    obtain ⟨-, -, k, hk⟩ := isBandFamily_plusBands.2.2.2.1 _ _ _ _ _ _ (by norm_num)
      (by rw [abs_mul, h.crossing.abs_e₂, one_mul]; exact abs_le.2 hs) hw.symm
    refine window_ne_half (i := i₂) h₂ (fun x hx heq => ?_) (abs_le.1 (hB 1)) k hk
    have hu := h.crossing.lower x (hI hx) 0 h0
    have hu' := h.lower' x (hI hx) 0 h0
    rw [mul_zero] at hu hu'
    refine hne hx ?_ ?_ rfl rfl (hu'.symm.trans (heq.trans hu))
    all_goals exact forall_abs_le_iff.2 ⟨by simp [underStrip, oppositeOverStrip],
      abs_le.2 (hI hx), by simpa [underStrip, oppositeOverStrip] using hle x⟩

/-- **The smoothing run backwards is not the third link of the Hopf triple.** -/
theorem not_isFramedSkeinTriple_hopf_reverse :
    ¬ IsFramedSkeinTriple (Manifold.Orientation.euclidean 3) plusBands
      ![minusBands 1, minusBands 0] fun i p => zeroBands i (-p.1, p.2) := by
  rintro ⟨φ, hφ, hp, hm, -, ⟨i, t, c, e, hc, he, hw⟩, ⟨j, t', c', e', hc', he', hw'⟩, hin, hout, -,
    -, h, -⟩
  have hpair : IsCrossingPair φ plusBands ![minusBands 1, minusBands 0] i j t c e t' c' e' :=
    ⟨⟨hφ, hp, hc.ne', hc'.ne', he, he', fun x hx y hy => (hw x hx y hy).1,
      fun x hx y hy => (hw' x hx y hy).1, hin⟩, hm, fun x hx y hy => (hw x hx y hy).2,
      fun x hx y hy => (hw' x hx y hy).2, hout⟩
  exact false_of_runsAlong_reverse isBandFamily_zeroBands runsAlong_plusBands_zeroBands h (i := 0)
    (plusBands_half_notMem isCrossingPair_hopf (by norm_num) (by norm_num) 0)
    (plusBands_half_notMem hpair hc hc' 0)

end Homfly
