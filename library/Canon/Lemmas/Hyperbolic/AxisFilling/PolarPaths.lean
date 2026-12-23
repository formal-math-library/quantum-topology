/-
Short paths in polar coordinates about the axis of the cone of infinite angle.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.ShortLifts
import Canon.Lemmas.Hyperbolic.InfiniteCone.Punctured

/-!
# Sections over a punctured ball

Near the axis a turn costs little, so any two points of a small punctured ball about an axis point
are joined by a short path off the axis: inwards, around the axis, outwards.  A local isometry to
the cone of infinite angle through which short paths lift has therefore a section on the punctured
ball.

## Main results

* `Hyperbolic.InfiniteCone.dist_ofTriple_le`: lengths in polar coordinates.
* `Hyperbolic.InfiniteCone.exists_section`.
-/

open Set Metric Topology unitInterval Real

noncomputable section

namespace Hyperbolic.InfiniteCone

open ConeModel

/-- Small numbers have small hyperbolic sines. -/
theorem sinh_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : sinh x ≤ 2 * x := by
  have h2 := (abs_le.1 (abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg h0]))).2
  have h3 := (abs_le.1 (abs_exp_sub_one_le (x := -x) (by rwa [abs_neg, abs_of_nonneg h0]))).1
  rw [abs_of_nonneg h0] at h2
  rw [abs_neg, abs_of_nonneg h0] at h3
  rw [sinh_eq]
  linarith

/-- The distance of two points near the axis is small if their coordinates are near. -/
theorem dist_ofTriple_le {r r' θ θ' ζ ζ' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hr1 : r' ≤ 1)
    (hζ : |ζ - ζ'| ≤ 2) : dist (ofTriple (r, θ, ζ)) (ofTriple (r', θ', ζ')) ≤
      |r - r'| + 2 * r' * |θ - θ'| + 4 * |ζ - ζ'| := by
  have e : ∀ {s : ℝ} (hs : 0 ≤ s) (a b), ofTriple (s, a, b) = ofPolar s a b hs := fun hs a b => by
    simp only [ofTriple, max_eq_left hs]
  have h1 : dist (ofTriple (r, θ, ζ)) (ofTriple (r', θ, ζ)) ≤ |r - r'| := by
    rw [e hr, e hr', ← abs_of_nonneg (dist_nonneg (x := ofPolar r θ ζ hr)), ← cosh_le_cosh,
      cosh_dist_ofPolar, cylCosh, gap_self, cos_zero, sub_self, cosh_zero, cosh_sub]
    linarith
  have h2 : dist (ofTriple (r', θ, ζ)) (ofTriple (r', θ', ζ)) ≤ 2 * r' * |θ - θ'| := by
    obtain ⟨a, -, ha⟩ := exists_path_arc r' θ θ' ζ hr'
    have h3 := (eVariationOn.edist_le (fun t => a t) (mem_univ (0 : I)) (mem_univ (1 : I))).trans ha
    rw [a.source, a.target, edist_dist] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    rw [e hr', e hr']
    refine h4.trans ?_
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (sinh_le_two_mul hr' hr1) (abs_nonneg _)
  have h3 : dist (ofTriple (r', θ', ζ)) (ofTriple (r', θ', ζ')) ≤ 4 * |ζ - ζ'| := by
    rw [e hr', e hr']
    set d := dist (ofPolar r' θ' ζ hr') (ofPolar r' θ' ζ' hr') with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have h5 : cosh d = cosh (ζ - ζ') * cosh r' * cosh r' - sinh r' * sinh r' := by
      rw [hd, cosh_dist_ofPolar, cylCosh, gap_self, cos_zero, mul_one]
    have hh : ∀ x : ℝ, cosh x = 1 + 2 * sinh (x / 2) ^ 2 := fun x => by
      conv_lhs => rw [← mul_div_cancel₀ x two_ne_zero, cosh_two_mul, cosh_sq]
      ring
    have h6 : sinh (d / 2) ^ 2 = (cosh r' * sinh (|ζ - ζ'| / 2)) ^ 2 := by
      have h7 : cosh (ζ - ζ') = cosh |ζ - ζ'| := (cosh_abs _).symm
      rw [h7, hh d, hh |ζ - ζ'|] at h5
      rw [mul_pow]
      linear_combination h5 / 2 + (1 / 2) * cosh_sq r'
    have h7 : sinh (d / 2) = cosh r' * sinh (|ζ - ζ'| / 2) :=
      (sq_eq_sq₀ (sinh_nonneg_iff.2 (by positivity))
        (mul_nonneg (cosh_pos _).le (sinh_nonneg_iff.2 (by positivity)))).1 h6
    have h8 : d / 2 ≤ sinh (d / 2) := self_le_sinh_iff.2 (by positivity)
    have h9 : sinh (|ζ - ζ'| / 2) ≤ 2 * (|ζ - ζ'| / 2) :=
      sinh_le_two_mul (by positivity) (by linarith)
    have h10 : cosh r' ≤ 2 := by
      have h11 := (abs_le.1 (abs_exp_sub_one_le (x := r') (by rwa [abs_of_nonneg hr']))).2
      have h12 := exp_le_one_iff.2 (neg_nonpos.2 hr')
      rw [abs_of_nonneg hr'] at h11
      rw [cosh_eq]
      linarith
    have h11 : cosh r' * sinh (|ζ - ζ'| / 2) ≤ 2 * |ζ - ζ'| := by
      refine mul_le_mul h10 (h9.trans_eq (by ring)) (sinh_nonneg_iff.2 (by positivity)) two_pos.le
    linarith
  linarith [dist_triangle4 (ofTriple (r, θ, ζ)) (ofTriple (r', θ, ζ)) (ofTriple (r', θ', ζ))
    (ofTriple (r', θ', ζ'))]

variable {E Y : Type*} [TopologicalSpace E] [T2Space E] [PseudoMetricSpace Y] {F : E → InfiniteCone}
  {e : E → Y} {K : Set Y}

/-- Points move along straight lines of polar coordinates, as long as these are short. -/
theorem exists_lift_line (hloc : IsLocalHomeomorph F)
    (hinv : ∀ r > 0, ∃ η > 0, ∀ p, e p ∈ K → r ≤ (F p).rad → HasInverse e F η p)
    {A : Type*} [TopologicalSpace A] {u w : A → ℝ × ℝ × ℝ} (hu : Continuous u) (hw : Continuous w)
    (hu0 : ∀ a, 0 < (u a).1) (hw0 : ∀ a, 0 < (w a).1) {L : ℝ}
    (hL : ∀ a (s t : I), dist (ofTriple ((1 - (s : ℝ)) • u a + (s : ℝ) • w a))
      (ofTriple ((1 - (t : ℝ)) • u a + (t : ℝ) • w a)) ≤ L * |(s : ℝ) - t|) (g₀ : C(A, E))
    (hg₀ : ∀ a, F (g₀ a) = ofTriple (u a)) (hK : ∀ a, closedBall (e (g₀ a)) L ⊆ K) :
    ∃ g₁ : C(A, E), (∀ a, F (g₁ a) = ofTriple (w a)) ∧ (∀ a, dist (e (g₁ a)) (e (g₀ a)) ≤ L) ∧
      ∀ a, u a = w a → g₁ a = g₀ a := by
  have hc : Continuous fun x : I × A =>
      ofTriple ((1 - (x.1 : ℝ)) • u x.2 + (x.1 : ℝ) • w x.2) :=
    continuous_ofTriple.comp (by fun_prop)
  have hinv' : ∀ a, ∃ η > 0, ∀ p, e p ∈ K →
      F p ∈ range (fun t : I => ofTriple ((1 - (t : ℝ)) • u a + (t : ℝ) • w a)) →
        HasInverse e F η p := fun a => by
    obtain ⟨η, hη, h⟩ := hinv (min (u a).1 (w a).1) (lt_min (hu0 a) (hw0 a))
    refine ⟨η, hη, fun p hp ⟨t, ht⟩ => h p hp ?_⟩
    rw [← ht]
    refine le_max_of_le_left ?_
    have h1 := min_le_left (u a).1 (w a).1
    have h2 := min_le_right (u a).1 (w a).1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [t.2.1, t.2.2]
  obtain ⟨g, h1, h2, h3⟩ := exists_short_lift_family (K := K) hloc ⟨_, hc⟩ hinv'
    (fun a s t => hL a s t) g₀ (fun a => by simp [hg₀]) hK
  refine ⟨⟨fun a => g (1, a), by fun_prop⟩, fun a => ?_, fun a => ?_, fun a ha => ?_⟩
  · simpa using h1 (1, a)
  · simpa using h3 1 a
  · refine Eq.trans ?_ (h2 a)
    refine (T2Space.isSeparatedMap F).const_of_comp hloc.isLocallyInjective
      (show Continuous fun t : I => g (t, a) by fun_prop) (fun s t => ?_) 1 0
    rw [h1, h1]
    simp [ha, ← add_smul]

/-- The coordinates of a point of the punctured ball are small. -/
theorem abs_lt_of_mem_punctured {ρ : ℝ} {v : InfiniteCone} (hv : v ∈ punctured ρ) :
    v.rad < ρ ∧ |v.height| < ρ := by
  have h1 := (abs_rad_sub_le_dist v (axisPt 0)).trans_lt hv.1
  have h2 := (abs_height_sub_le_dist v (axisPt 0)).trans_lt hv.1
  exact ⟨(le_abs_self _).trans_lt (by simpa [axisPt] using h1), by simpa [axisPt] using h2⟩

/-- **A section on the punctured ball.** -/
theorem exists_section (hloc : IsLocalHomeomorph F)
    (hinv : ∀ r > 0, ∃ η > 0, ∀ p, e p ∈ K → r ≤ (F p).rad → HasInverse e F η p) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) {p₀ : E} (hp₀ : F p₀ ∈ punctured ρ) (hK : closedBall (e p₀) (12 * ρ) ⊆ K) :
    ∃ s : InfiniteCone → E, ContinuousOn s (punctured ρ) ∧ s (F p₀) = p₀ ∧
      ∀ v ∈ punctured ρ, F (s v) = v ∧ dist (e (s v)) (e p₀) ≤ 12 * ρ := by
  set r₀ := (F p₀).rad with hr₀
  set θ₀ := (F p₀).ang with hθ₀
  set ζ₀ := (F p₀).height with hζ₀
  have hr₀0 : 0 < r₀ := hp₀.2
  obtain ⟨hr₀ρ, hζ₀ρ⟩ := abs_lt_of_mem_punctured hp₀
  have hρ : 0 < ρ := hr₀0.trans hr₀ρ
  let A := ↥(punctured ρ)
  have hA : ∀ a : A, 0 < a.1.rad ∧ a.1.rad < ρ ∧ |a.1.height| < ρ := fun a =>
    ⟨a.2.2, abs_lt_of_mem_punctured a.2⟩
  have hcr : Continuous fun a : A => a.1.rad := continuous_rad.comp continuous_subtype_val
  have hcζ : Continuous fun a : A => a.1.height := continuous_height.comp continuous_subtype_val
  have hcθ : Continuous fun a : A => a.1.ang := continuous_iff_continuousAt.2 fun a =>
    (continuousAt_ang (hA a).1.ne').comp continuous_subtype_val.continuousAt
  let m : A → ℝ := fun a => min r₀ a.1.rad / (1 + |a.1.ang - θ₀|)
  have hcm : Continuous m := (continuous_const.min hcr).div (by fun_prop) fun a => by positivity
  have hm : ∀ a, 0 < m a ∧ m a ≤ r₀ ∧ m a ≤ a.1.rad ∧ m a * |a.1.ang - θ₀| ≤ ρ := fun a => by
    have h1 : 0 < min r₀ a.1.rad := lt_min hr₀0 (hA a).1
    have h2 : 0 < 1 + |a.1.ang - θ₀| := by positivity
    have h3 : m a ≤ min r₀ a.1.rad := div_le_self h1.le (by linarith [abs_nonneg (a.1.ang - θ₀)])
    refine ⟨div_pos h1 h2, h3.trans (min_le_left _ _), h3.trans (min_le_right _ _), ?_⟩
    have h4 : m a * (1 + |a.1.ang - θ₀|) = min r₀ a.1.rad := div_mul_cancel₀ _ h2.ne'
    have h5 := min_le_left r₀ a.1.rad
    have h6 : 0 < m a := div_pos h1 h2
    linarith
  have hball : ∀ {q : E} {a b : ℝ}, dist (e q) (e p₀) ≤ a → a + b ≤ 12 * ρ →
      closedBall (e q) b ⊆ K := fun hq hab =>
    (closedBall_subset_closedBall' (by linarith)).trans hK
  have hline : ∀ (a b : ℝ × ℝ × ℝ) (s t : I), 0 < a.1 → 0 < b.1 → a.1 ≤ 1 → b.1 ≤ 1 →
      |b.2.2 - a.2.2| ≤ 2 → dist (ofTriple ((1 - (s : ℝ)) • a + (s : ℝ) • b))
        (ofTriple ((1 - (t : ℝ)) • a + (t : ℝ) • b)) ≤
          (|b.1 - a.1| + 2 * max a.1 b.1 * |b.2.1 - a.2.1| + 4 * |b.2.2 - a.2.2|) *
            |(s : ℝ) - t| := fun a b s t ha hb ha1 hb1 h => by
    have key : ∀ x y : ℝ, (1 - (s : ℝ)) * x + s * y - ((1 - t) * x + t * y) = (s - t) * (y - x) :=
      fun x y => by ring
    have hst : |(s : ℝ) - t| ≤ 1 :=
      abs_le.2 ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    have hpos : ∀ s : I, 0 ≤ (1 - (s : ℝ)) * a.1 + s * b.1 := fun s =>
      add_nonneg (mul_nonneg (by linarith [s.2.2]) ha.le) (mul_nonneg s.2.1 hb.le)
    have hmax : (1 - (t : ℝ)) * a.1 + t * b.1 ≤ max a.1 b.1 := by
      nlinarith [le_max_left a.1 b.1, le_max_right a.1 b.1, t.2.1, t.2.2]
    refine (dist_ofTriple_le (hpos s) (hpos t) (hmax.trans (max_le ha1 hb1)) ?_).trans ?_
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [key, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hst).trans h
    · simp only [Prod.smul_snd, smul_eq_mul, Prod.smul_fst]
      rw [key, key, key, abs_mul, abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_right hmax
        (mul_nonneg (abs_nonneg ((s : ℝ) - t)) (abs_nonneg (b.2.1 - a.2.1)))
      linarith
  have hζ : ∀ a : A, |a.1.height - ζ₀| ≤ 2 * ρ := fun a => by
    have h1 := abs_lt.1 (hA a).2.2
    have h2 := abs_lt.1 hζ₀ρ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hL1 : ∀ (a : A) (s t : I), dist (ofTriple ((1 - (s : ℝ)) • (r₀, θ₀, ζ₀) +
      (s : ℝ) • (m a, θ₀, ζ₀))) (ofTriple ((1 - (t : ℝ)) • (r₀, θ₀, ζ₀) +
        (t : ℝ) • (m a, θ₀, ζ₀))) ≤ ρ * |(s : ℝ) - t| := fun a s t => by
    obtain ⟨h1, h2, h3, h4⟩ := hm a
    refine (hline _ _ s t hr₀0 h1 (by linarith) (by linarith) (by simp)).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    simp only [sub_self, abs_zero, mul_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hL3 : ∀ (a : A) (s t : I), dist (ofTriple ((1 - (s : ℝ)) • (m a, a.1.ang, a.1.height) +
      (s : ℝ) • triple a.1)) (ofTriple ((1 - (t : ℝ)) • (m a, a.1.ang, a.1.height) +
        (t : ℝ) • triple a.1)) ≤ ρ * |(s : ℝ) - t| := fun a s t => by
    obtain ⟨h1, h2, h3, h4⟩ := hm a
    have h5 := hA a
    refine (hline _ _ s t h1 h5.1 (by linarith) (by simp only [triple]; linarith)
      (by simp [triple])).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    simp only [triple, sub_self, abs_zero, mul_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hL2 : ∀ (a : A) (s t : I), dist (ofTriple ((1 - (s : ℝ)) • (m a, θ₀, ζ₀) +
      (s : ℝ) • (m a, a.1.ang, a.1.height))) (ofTriple ((1 - (t : ℝ)) • (m a, θ₀, ζ₀) +
        (t : ℝ) • (m a, a.1.ang, a.1.height))) ≤ 10 * ρ * |(s : ℝ) - t| := fun a s t => by
    obtain ⟨h1, h2, h3, h4⟩ := hm a
    have h5 := hζ a
    refine (hline _ _ s t h1 h1 (by linarith) (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    simp only [sub_self, abs_zero, zero_add, max_self]
    linarith
  obtain ⟨g₁, h11, h12, h13⟩ := exists_lift_line (A := A) hloc hinv continuous_const
    (by fun_prop) (fun _ => hr₀0) (fun a => (hm a).1) hL1 (ContinuousMap.const A p₀)
    (fun a => (ofTriple_triple _).symm) (fun a => hball (dist_self _).le (by linarith))
  have h12' : ∀ a, dist (e (g₁ a)) (e p₀) ≤ ρ := h12
  obtain ⟨g₂, h21, h22, h23⟩ := exists_lift_line (A := A) hloc hinv (by fun_prop)
    (by fun_prop) (fun a => (hm a).1) (fun a => (hm a).1) hL2 g₁ h11
    (fun a => hball (h12' a) (by linarith))
  have h22' : ∀ a, dist (e (g₂ a)) (e p₀) ≤ 11 * ρ := fun a => by
    linarith [dist_triangle (e (g₂ a)) (e (g₁ a)) (e p₀), h22 a, h12' a]
  obtain ⟨g₃, h31, h32, h33⟩ := exists_lift_line (A := A) hloc hinv (by fun_prop)
    (hcr.prodMk (hcθ.prodMk hcζ)) (fun a => (hm a).1) (fun a => (hA a).1) hL3 g₂ h21
    (fun a => hball (h22' a) (by linarith))
  have h32' : ∀ a, dist (e (g₃ a)) (e p₀) ≤ 12 * ρ := fun a => by
    linarith [dist_triangle (e (g₃ a)) (e (g₂ a)) (e p₀), h32 a, h22' a]
  classical
  let s : InfiniteCone → E := fun v => if h : v ∈ punctured ρ then g₃ ⟨v, h⟩ else p₀
  have hs : ∀ a : A, s a.1 = g₃ a := fun a => dif_pos a.2
  refine ⟨s, ?_, ?_, fun v hv => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact g₃.continuous.congr fun a => (hs a).symm
  · have hm0 : m ⟨F p₀, hp₀⟩ = r₀ := by simp [m, hr₀, hθ₀]
    rw [hs ⟨F p₀, hp₀⟩, h33 _ (by simp [hm0, hr₀]), h23 _ (by simp [hθ₀, hζ₀]),
      h13 _ (by rw [hm0])]
    rfl
  · rw [hs ⟨v, hv⟩]
    exact ⟨(h31 ⟨v, hv⟩).trans (ofTriple_triple v), h32' _⟩

end Hyperbolic.InfiniteCone
