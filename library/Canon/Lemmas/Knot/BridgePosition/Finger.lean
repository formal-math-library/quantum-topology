/-
Pulling an extremum of the first coordinate of a knot along a free ray to a standard profile.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StandardCap.Reparam
import Canon.Lemmas.Knot.StandardCap.Window
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.BridgePosition.Round
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fingers at an extremum along a free ray

Let the first coordinate `x` of a knot have a nondegenerate extremum at the parameter `t₀`, a
maximum for the sign `σ = 1` and a minimum for `σ = -1`, and let the ray from that point in the
direction `σ` of the first axis meet the knot nowhere else.  Then the rays from the nearby points
are free as well, and the knot is isotopic, changing only the first coordinate near `t₀`, to one
for which `x` is `σ cos (t - t₀)` at `t₀` and monotone on both sides.

## Main results

* `Knot.BridgePosition.exists_finger`: the statement above.
-/

open Set
open scoped ContDiff Manifold Topology

namespace Knot

namespace BridgePosition

/-- The rays in the direction `σ` from the points near an extremum with a free ray are free. -/
theorem exists_free_interval
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t₀ σ ε α : ℝ}
    (hε : 0 < ε)
    (hmono : StrictMonoOn (fun t => σ * tilt α (L 0 t)) (Icc (t₀ - ε) (t₀ + ε)))
    (hfree : ∀ t, (L 0 t) 1 = (L 0 t₀) 1 → (L 0 t) 2 = (L 0 t₀) 2 →
      0 ≤ σ * ((L 0 t) 0 - (L 0 t₀) 0) → ∃ k : ℤ, t - t₀ = k * (2 * Real.pi)) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ s t, |s - t₀| ≤ δ → (L 0 t) 1 = (L 0 s) 1 → (L 0 t) 2 = (L 0 s) 2 →
      0 ≤ σ * ((L 0 t) 0 - (L 0 s) 0) → ∃ k : ℤ, t - s = k * (2 * Real.pi) := by
  have hπ := Real.pi_gt_three
  obtain ⟨C, hC⟩ : ∃ C : Set (ℝ × ℝ), C = (Icc (t₀ - ε) (t₀ + ε) ×ˢ
      (Icc (t₀ - Real.pi) (t₀ + Real.pi) \ Ioo (t₀ - ε) (t₀ + ε))) ∩
      {p | (L 0 p.2) 1 = (L 0 p.1) 1 ∧ (L 0 p.2) 2 = (L 0 p.1) 2 ∧
        0 ≤ σ * ((L 0 p.2) 0 - (L 0 p.1) 0)} := ⟨_, rfl⟩
  have hcont : ∀ i : Fin 3, Continuous fun t => (L 0 t) i := fun i =>
    (contDiff_euclidean.1 (L.contDiff 0) i).continuous
  have hCc : IsCompact C := by
    rw [hC]
    refine (isCompact_Icc.prod (isCompact_Icc.diff isOpen_Ioo)).inter_right ?_
    refine IsClosed.inter (isClosed_eq ((hcont 1).comp continuous_snd)
      ((hcont 1).comp continuous_fst)) (IsClosed.inter (isClosed_eq ((hcont 2).comp continuous_snd)
      ((hcont 2).comp continuous_fst)) ?_)
    exact isClosed_le continuous_const (continuous_const.mul
      (((hcont 0).comp continuous_snd).sub ((hcont 0).comp continuous_fst)))
  have hnot : t₀ ∉ Prod.fst '' C := by
    rintro ⟨⟨s, t⟩, hp, rfl⟩
    rw [hC] at hp
    obtain ⟨⟨-, ht, hto⟩, h1, h2, h3⟩ := hp
    obtain ⟨k, hk⟩ := hfree t h1 h2 h3
    dsimp only at ht hto hk
    have hk0 : k = 0 := by
      have h4 : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos (show 0 < 2 * Real.pi by linarith), ← abs_mul, ← hk]
        exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h5 : |(k : ℝ)| < 1 := by nlinarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    exact hto ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hCc.image continuous_fst).isClosed.isOpen_compl t₀ hnot
  refine ⟨min (r / 2) ε, lt_min (by linarith) hε, min_le_right _ _, fun s t hs h1 h2 h3 => ?_⟩
  have hsr : |s - t₀| ≤ r / 2 := hs.trans (min_le_left _ _)
  have hsε := abs_le.1 (hs.trans (min_le_right (r / 2) ε))
  obtain ⟨k, hk⟩ := Link.exists_int_sub_mem_Ioc (t - t₀)
  have hper : L 0 (t - k * (2 * Real.pi)) = L 0 t := (L.periodic 0).sub_int_mul_eq k
  refine ⟨k, ?_⟩
  by_cases hin : t - k * (2 * Real.pi) ∈ Ioo (t₀ - ε) (t₀ + ε)
  · have := hmono.injOn (Ioo_subset_Icc_self hin)
      (⟨by linarith [hsε.1], by linarith [hsε.2]⟩ : s ∈ Icc (t₀ - ε) (t₀ + ε))
      (by simp only [tilt, hper, h1, h2])
    linarith
  · exfalso
    refine hball (show s ∈ Metric.ball t₀ r by rw [Metric.mem_ball, Real.dist_eq]; linarith)
      ⟨(s, t - k * (2 * Real.pi)), ?_, rfl⟩
    rw [hC]
    exact ⟨⟨⟨by linarith [hsε.1], by linarith [hsε.2]⟩,
      ⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, hin⟩⟩, by
        simp only [mem_ofPred_eq, hper]
        exact ⟨h1, h2, h3⟩⟩

/-- The derivative of the bump of a finger is opposite in sign to the sine. -/
theorem deriv_cutoff_mul_sin_nonpos {t₀ δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (t : ℝ) :
    deriv (StandardCap.cutoff t₀ δ (δ / 2)) t * Real.sin (t - t₀) ≤ 0 := by
  have hcosδ : Real.cos δ < Real.cos (δ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hδπ (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t =>
    (Real.cos (t - t₀) - Real.cos δ) / (Real.cos (δ / 2) - Real.cos δ) := ⟨_, rfl⟩
  have hgd : HasDerivAt g (-Real.sin (t - t₀) / (Real.cos (δ / 2) - Real.cos δ)) t := by
    rw [hg]
    simpa using ((((hasDerivAt_id t).sub_const t₀).cos).sub_const (Real.cos δ)).div_const
      (Real.cos (δ / 2) - Real.cos δ)
  have hST : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (g t)) (g t) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h : HasDerivAt (StandardCap.cutoff t₀ δ (δ / 2)) (deriv Real.smoothTransition (g t) *
      (-Real.sin (t - t₀) / (Real.cos (δ / 2) - Real.cos δ))) t := by
    have h1 := hST.comp t hgd
    have h2 : Real.smoothTransition ∘ g = StandardCap.cutoff t₀ δ (δ / 2) := by
      rw [hg]
      rfl
    rwa [h2] at h1
  rw [h.deriv, show deriv Real.smoothTransition (g t) * (-Real.sin (t - t₀) /
    (Real.cos (δ / 2) - Real.cos δ)) * Real.sin (t - t₀) =
    -(deriv Real.smoothTransition (g t) * (Real.sin (t - t₀) ^ 2 /
      (Real.cos (δ / 2) - Real.cos δ))) by ring]
  exact neg_nonpos.2 (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
    (div_nonneg (sq_nonneg _) (by linarith)))

/-- The sign of the slope of a finger: the old slope `d`, the slope `r'` of the bump of height `r`,
the push `g` and the sine `s` give a slope of the sign of the old one. -/
theorem finger_slope_pos {σ d r r' g s : ℝ} (hσ : σ * σ = 1) (hd : 0 < σ * d) (hs : s < 0)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrs : r' * s ≤ 0) (hg : 0 ≤ σ * g) :
    0 < σ * (d + 1 * (r' * g + r * (-(σ * s) - d))) := by
  have hr' : 0 ≤ r' := by nlinarith
  have key : σ * (d + 1 * (r' * g + r * (-(σ * s) - d))) =
      (1 - r) * (σ * d) + r' * (σ * g) + r * (-s) := by
    linear_combination (-(r * s)) * hσ
  rw [key]
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h]
    nlinarith [mul_nonneg hr' hg]
  · nlinarith [mul_pos h (neg_pos.2 hs), mul_nonneg (sub_nonneg.2 hr1) hd.le, mul_nonneg hr' hg]

/-- **A finger.**  A nondegenerate extremum of the first coordinate, in `[-3/5, -3/10]`, with a
free ray is pulled along the ray to a standard profile. -/
theorem exists_finger
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t₀ σ ε : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε)
    (hd : deriv (fun t => (L 0 t) 0) t₀ = 0)
    (hd2 : σ * deriv (deriv fun t => (L 0 t) 0) t₀ < 0)
    (hlo : -(3 / 5) ≤ (L 0 t₀) 0) (hhi : (L 0 t₀) 0 ≤ -(3 / 10))
    (hfree : ∀ t, (L 0 t) 1 = (L 0 t₀) 1 → (L 0 t) 2 = (L 0 t₀) 2 →
      0 ≤ σ * ((L 0 t) 0 - (L 0 t₀) 0) → ∃ k : ℤ, t - t₀ = k * (2 * Real.pi)) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (δ α : ℝ),
      L.IsotopicB L' ∧ 0 < δ ∧ δ ≤ ε ∧
      (∀ t, (L' 0 t) 1 = (L 0 t) 1 ∧ (L' 0 t) 2 = (L 0 t) 2 ∧
        0 ≤ σ * ((L' 0 t) 0 - (L 0 t) 0)) ∧
      (∀ t, Real.cos (t - t₀) ≤ Real.cos δ → (L' 0 t) 0 = (L 0 t) 0) ∧
      (∀ᶠ t in 𝓝 t₀, (L' 0 t) 0 = σ * Real.cos (t - t₀)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t < t₀ → 0 < σ * deriv (fun t => (L' 0 t) 0) t) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t₀ < t → σ * deriv (fun t => (L' 0 t) 0) t < 0) ∧
      StrictMonoOn (fun t => σ * tilt α (L' 0 t)) (Icc (t₀ - δ) (t₀ + δ)) ∧
      0 < σ * deriv (fun t => tilt α (L' 0 t)) t₀ := by
  have hπ := Real.pi_gt_three
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun t => (L 0 t) i := fun i =>
    contDiff_euclidean.1 (L.contDiff 0) i
  have hder : ∀ (i : Fin 3) t, HasDerivAt (fun t => (L 0 t) i)
      (deriv (fun t => (L 0 t) i) t) t := fun i t =>
    ((hcoord i).differentiable (by simp) t).hasDerivAt
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun t => (L 0 t) 0 := ⟨_, rfl⟩
  have hxs : ContDiff ℝ ∞ x := hx ▸ hcoord 0
  have hxd : ∀ t, HasDerivAt x (deriv x t) t := fun t =>
    (hxs.differentiable (by simp) t).hasDerivAt
  -- the direction of the velocity
  obtain ⟨a, ha⟩ : ∃ a, a = deriv (fun t => (L 0 t) 1) t₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = deriv (fun t => (L 0 t) 2) t₀ := ⟨_, rfl⟩
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hcon
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine L.deriv_ne_zero 0 t₀ (HasDerivAt.deriv ?_)
    rw [hasDerivAt_euclidean_iff]
    intro i
    have h := hder i t₀
    fin_cases i
    · simpa [hd] using h
    · simpa [← ha, ha0] using h
    · simpa [← hb, hb0] using h
  obtain ⟨r, hr, hr2⟩ : ∃ r, 0 < r ∧ r ^ 2 = a ^ 2 + b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hab, Real.sq_sqrt hab.le⟩
  obtain ⟨α, hα1, hα2⟩ := exists_cos_eq_sin_eq (x := σ * a / r) (y := σ * b / r) (by
    field_simp
    rw [hr2]
    linear_combination (a ^ 2 + b ^ 2) * hσ2)
  have hts : ContDiff ℝ ∞ fun t => tilt α (L 0 t) := contDiff_tilt α (L.contDiff 0)
  have htd : 0 < σ * deriv (fun t => tilt α (L 0 t)) t₀ := by
    have h : HasDerivAt (fun t => tilt α (L 0 t)) (Real.cos α * a + Real.sin α * b) t₀ := by
      rw [ha, hb]
      exact ((hder 1 t₀).const_mul _).add ((hder 2 t₀).const_mul _)
    rw [h.deriv, hα1, hα2]
    have : σ * (σ * a / r * a + σ * b / r * b) = r := by
      field_simp
      linear_combination (a ^ 2 + b ^ 2) * hσ2 - hr2
    rw [this]
    exact hr
  -- a first interval
  have hxt : x t₀ = (L 0 t₀) 0 := by rw [hx]
  have hdx : deriv x t₀ = 0 := hx ▸ hd
  have hd2x : σ * deriv (deriv x) t₀ < 0 := hx ▸ hd2
  have hx' : ContDiff ℝ ∞ (deriv x) := (contDiff_infty_iff_deriv.1 hxs).2
  obtain ⟨η, hη, hηprop⟩ : ∃ η > 0, ∀ t, dist t t₀ < η →
      0 < σ * deriv (fun t => tilt α (L 0 t)) t ∧ σ * deriv (deriv x) t < 0 ∧
      -(13 / 20) < x t ∧ x t < -(1 / 4) := by
    refine Metric.eventually_nhds_iff.1 ?_
    refine ((continuous_const.mul (hts.continuous_deriv (by simp))).continuousAt.eventually
      (lt_mem_nhds htd)).and (((continuous_const.mul (hx'.continuous_deriv
        (by simp))).continuousAt.eventually (gt_mem_nhds hd2x)).and ?_)
    exact (hxs.continuous.continuousAt.eventually (lt_mem_nhds
      (show -(13 / 20) < x t₀ by linarith))).and
      (hxs.continuous.continuousAt.eventually (gt_mem_nhds (show x t₀ < -(1 / 4) by linarith)))
  obtain ⟨ζ, hζ, hζη, hζε, hζ1⟩ : ∃ ζ, 0 < ζ ∧ ζ < η ∧ ζ ≤ ε ∧ ζ ≤ 1 / 4 :=
    ⟨min (η / 2) (min ε (1 / 4)), lt_min (by linarith) (lt_min hε (by norm_num)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hnear : ∀ t ∈ Icc (t₀ - ζ) (t₀ + ζ), dist t t₀ < η := fun t ht => by
    rw [Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hζη
  have hmono : StrictMonoOn (fun t => σ * tilt α (L 0 t)) (Icc (t₀ - ζ) (t₀ + ζ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hts.continuous).continuousOn fun t ht => ?_
    have h := hηprop t (hnear t (interior_subset ht))
    rw [deriv_const_mul _ (hts.differentiable (by simp) t)]
    exact h.1
  have hanti : StrictAntiOn (fun t => σ * deriv x t) (Icc (t₀ - ζ) (t₀ + ζ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuous_const.mul hx'.continuous).continuousOn fun t ht => ?_
    rw [deriv_const_mul _ (hx'.differentiable (by simp) t)]
    exact (hηprop t (hnear t (interior_subset ht))).2.1
  obtain ⟨δ, hδ, hδζ, hray⟩ := exists_free_interval L hζ hmono hfree
  -- the bump
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ρ = StandardCap.cutoff t₀ δ (δ / 2) := ⟨_, rfl⟩
  have hρs : ContDiff ℝ ∞ ρ := hρdef ▸ StandardCap.contDiff_cutoff _ _ _
  have hρper : Function.Periodic ρ (2 * Real.pi) := hρdef ▸ StandardCap.periodic_cutoff _ _ _
  have hρ0 : ∀ t, 0 ≤ ρ t := hρdef ▸ StandardCap.cutoff_nonneg _ _ _
  have hρ1 : ∀ t, ρ t ≤ 1 := hρdef ▸ StandardCap.cutoff_le_one _ _ _
  have hcosδ : Real.cos δ < Real.cos (δ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hρout : ∀ t, Real.cos (t - t₀) ≤ Real.cos δ → ρ t = 0 := fun t ht => by
    rw [hρdef, StandardCap.cutoff]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hρd : ∀ t, HasDerivAt ρ (deriv ρ t) t := fun t =>
    (hρs.differentiable (by simp) t).hasDerivAt
  have hρsign : ∀ t, deriv ρ t * Real.sin (t - t₀) ≤ 0 :=
    hρdef ▸ deriv_cutoff_mul_sin_nonpos hδ (by linarith)
  have hcosbig : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 9 / 10 ≤ Real.cos (t - t₀) := fun t ht => by
    have h1 : |t - t₀| ≤ 1 / 4 :=
      abs_le.2 ⟨by linarith [ht.1, hδζ], by linarith [ht.2, hδζ]⟩
    have h2 := Real.one_sub_sq_div_two_le_cos (x := t - t₀)
    nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀)]
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (t₀ - ζ) (t₀ + ζ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hpush : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 ≤ σ * (σ * Real.cos (t - t₀) - x t) := by
    intro t ht
    have h := hηprop t (hnear t (hsub ht))
    have hc := hcosbig t ht
    rcases hσ with rfl | rfl <;> linarith [h.2.2.1, h.2.2.2]
  -- outside the translates of the interval the bump vanishes
  have hρsupp : ∀ t, ρ t ≠ 0 → ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Icc (t₀ - δ) (t₀ + δ) := by
    intro t ht
    obtain ⟨k, hk⟩ := Link.exists_int_abs_sub_lt_of_cos_lt hδ.le
      (lt_of_not_ge fun h => ht (hρout t h))
    exact ⟨k, by linarith [(abs_lt.1 hk).1], by linarith [(abs_lt.1 hk).2]⟩
  have hxper : Function.Periodic x (2 * Real.pi) := fun t => by simp only [hx, L.periodic 0 t]
  have hpushall : ∀ t, 0 ≤ σ * (ρ t * (σ * Real.cos (t - t₀) - x t)) := by
    intro t
    rcases eq_or_ne (ρ t) 0 with h | h
    · simp [h]
    obtain ⟨k, hk⟩ := hρsupp t h
    have h1 := hpush _ hk
    rw [hxper.sub_int_mul_eq k, show t - k * (2 * Real.pi) - t₀ = t - t₀ - k * (2 * Real.pi) by
      ring, Real.cos_sub_int_mul_two_pi] at h1
    rw [mul_left_comm]
    exact mul_nonneg (hρ0 t) h1
  -- the family
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ → ℝ, X = fun u t =>
      x t + u * (ρ t * (σ * Real.cos (t - t₀) - x t)) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), Γ = fun u t =>
      !₂[X u t, (L 0 t) 1, (L 0 t) 2] := ⟨_, rfl⟩
  have hXs : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 p.2 := by
    rw [hX]
    exact (hxs.comp contDiff_snd).add (contDiff_fst.mul ((hρs.comp contDiff_snd).mul
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_snd.sub contDiff_const))).sub
        (hxs.comp contDiff_snd))))
  have hΓs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2 := by
    rw [hΓ]
    exact Link.contDiff_vec3 hXs ((hcoord 1).comp contDiff_snd) ((hcoord 2).comp contDiff_snd)
  have hΓu : ∀ u, ContDiff ℝ ∞ (Γ u) := fun u => hΓs.comp (contDiff_const.prodMk contDiff_id)
  have hΓper : ∀ u, Function.Periodic (Γ u) (2 * Real.pi) := fun u t => by
    simp only [hΓ, hX, hxper t, hρper t, L.periodic 0 t,
      show t + 2 * Real.pi - t₀ = t - t₀ + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hXd : ∀ u t, HasDerivAt (X u) (deriv x t + u * (deriv ρ t *
      (σ * Real.cos (t - t₀) - x t) + ρ t * (-(σ * Real.sin (t - t₀)) - deriv x t))) t := by
    intro u t
    rw [hX]
    have h1 : HasDerivAt (fun t => σ * Real.cos (t - t₀) - x t)
        (-(σ * Real.sin (t - t₀)) - deriv x t) t :=
      ((((hasDerivAt_id t).sub_const t₀).cos.const_mul σ).sub (hxd t)).congr_deriv (by simp)
    exact (hxd t).add (((hρd t).mul h1).const_mul u)
  have hderiv : ∀ u t, deriv (Γ u) t ≠ 0 := by
    intro u t h
    have hd' : HasDerivAt (Γ u) 0 t := h ▸ ((hΓu u).differentiable (by simp) t).hasDerivAt
    have hy := hasDerivAt_euclidean_iff.1 hd' 1
    have hz := hasDerivAt_euclidean_iff.1 hd' 2
    simp only [hΓ] at hy hz
    rcases eq_or_ne (ρ t) 0 with h0 | h0
    · refine L.deriv_ne_zero 0 t (HasDerivAt.deriv ?_)
      rw [hasDerivAt_euclidean_iff]
      intro i
      fin_cases i
      · have h1 : deriv ρ t = 0 := IsLocalMin.deriv_eq_zero
          (Filter.Eventually.of_forall fun s => h0 ▸ hρ0 s)
        have h2 : HasDerivAt (X u) 0 t := by
          simpa [hΓ] using hasDerivAt_euclidean_iff.1 hd' 0
        have h3 := h2.unique (hXd u t)
        rw [h0, h1] at h3
        have h4 : deriv x t = 0 := by simpa using h3.symm
        have h5 := hxd t
        rw [h4, hx] at h5
        exact h5
      · simpa using hy
      · simpa using hz
    · obtain ⟨k, hk⟩ := hρsupp t h0
      have h1 : HasDerivAt (fun s => tilt α (L 0 s)) 0 t :=
        ((hy.const_mul (Real.cos α)).add (hz.const_mul (Real.sin α))).congr_deriv (by simp)
      have hper' : Function.Periodic (deriv fun s => tilt α (L 0 s)) (2 * Real.pi) :=
        StandardCap.periodic_deriv fun s => by simp only [L.periodic 0 s]
      have h2 := (hηprop _ (hnear _ (hsub hk))).1
      rw [hper'.sub_int_mul_eq k, h1.deriv, mul_zero] at h2
      exact lt_irrefl _ h2
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Γ u s = Γ u t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu s t h
    have e0 : X u s = X u t := by
      simpa [hΓ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e1 : (L 0 s) 1 = (L 0 t) 1 := by
      simpa [hΓ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have e2 : (L 0 s) 2 = (L 0 t) 2 := by
      simpa [hΓ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    -- one side may be taken in the interval
    have hone : ∀ a b : ℝ, ρ a ≠ 0 → 0 ≤ σ * (x b - x a) → (L 0 b) 1 = (L 0 a) 1 →
        (L 0 b) 2 = (L 0 a) 2 → ∃ k : ℤ, b - a = k * (2 * Real.pi) := by
      intro a b ha hab hb1 hb2
      obtain ⟨k, hk⟩ := hρsupp a ha
      have hper := (L.periodic 0).sub_int_mul_eq k (x := a)
      obtain ⟨m, hm⟩ := hray (a - k * (2 * Real.pi)) b
        (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩) (by rw [hper]; exact hb1)
        (by rw [hper]; exact hb2) (by rw [hper]; simpa [hx] using hab)
      exact ⟨m - k, by push_cast; linarith⟩
    have hshift : ∀ a, 0 ≤ σ * (X u a - x a) := fun a => by
      rw [hX]
      simp only [add_sub_cancel_left]
      rw [mul_left_comm]
      exact mul_nonneg hu.1 (hpushall a)
    have hzero : ∀ a, ρ a = 0 → X u a = x a := fun a ha => by rw [hX]; simp [ha]
    by_cases hs : ρ s = 0 <;> by_cases ht : ρ t = 0
    · refine (L.injective (i := 0) (j := 0) ?_).2
      rw [hzero s hs, hzero t ht] at e0
      ext i
      fin_cases i
      · simpa [hx] using e0
      · simpa using e1
      · simpa using e2
    · obtain ⟨k, hk⟩ := hone t s ht (by
        rw [← hzero s hs, e0]
        exact hshift t) e1 e2
      exact ⟨k, hk⟩
    · obtain ⟨k, hk⟩ := hone s t hs (by
        rw [← hzero t ht, ← e0]
        exact hshift s) e1.symm e2.symm
      exact ⟨-k, by push_cast; linarith⟩
    · -- both in the interval, where the height along the direction is monotone
      obtain ⟨k, hk⟩ := hρsupp s hs
      obtain ⟨m, hm⟩ := hρsupp t ht
      refine ⟨k - m, ?_⟩
      have := hmono.injOn (hsub hk) (hsub hm)
        (by simp only [tilt, (L.periodic 0).sub_int_mul_eq, e1, e2])
      push_cast
      linarith
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L' = Link.ofContDiff (fun _ => Γ 1) (fun _ => hΓu 1) (fun _ => hΓper 1)
        (fun _ => hderiv 1) (fun i j s t h => ⟨Subsingleton.elim i j, hinj 1 h1mem s t h⟩) :=
    ⟨_, rfl⟩
  have hL0 : (fun t => (L' 0 t) 0) = X 1 := by
    funext t
    rw [hL']
    show Γ 1 t 0 = _
    simp [hΓ]
  have hL0' : ∀ t, (L' 0 t) 0 = X 1 t := congrFun hL0
  have hLyz : ∀ t, (L' 0 t) 1 = (L 0 t) 1 ∧ (L' 0 t) 2 = (L 0 t) 2 := fun t => by
    rw [hL']
    show Γ 1 t 1 = _ ∧ Γ 1 t 2 = _
    simp [hΓ]
  have htilt : (fun t => tilt α (L' 0 t)) = fun t => tilt α (L 0 t) :=
    funext fun t => by simp only [tilt, (hLyz t).1, (hLyz t).2]
  refine ⟨L', δ, α, ?_, hδ, hδζ.trans hζε, fun t => ⟨(hLyz t).1, (hLyz t).2, ?_⟩,
    fun t ht => ?_, ?_, fun t ht hlt => ?_, fun t ht hlt => ?_, ?_, ?_⟩
  · refine Link.isotopic_of_curveFamily L L' (fun u _ => Γ u) (fun _ => hΓs)
      (fun u _ _ => hΓper u) (fun u _ _ => hderiv u)
      (fun u hu i j s t h => ⟨Subsingleton.elim i j, hinj u hu s t h⟩)
      (fun i t => ?_) (fun i t => by rw [Subsingleton.elim i 0, hL']; rfl)
    rw [Subsingleton.elim i 0, hΓ, hX, hx]
    ext j
    fin_cases j <;> simp
  · rw [hL0', hX, hx]
    simpa [hx] using hpushall t
  · rw [hL0', hX, hx]
    simp [hρout t ht]
  · filter_upwards [Icc_mem_nhds (show t₀ - δ / 2 < t₀ by linarith)
      (show t₀ < t₀ + δ / 2 by linarith)] with t ht
    have h1 : ρ t = 1 := by
      rw [hρdef]
      exact StandardCap.cutoff_eq_one (by linarith) (by linarith) (by linarith)
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hL0', hX]
    simp [h1]
  · rw [hL0, (hXd 1 t).deriv]
    refine finger_slope_pos hσ2 ?_ (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [ht.1])) (hρ0 t) (hρ1 t) (hρsign t) (hpush t ht)
    have := hanti (hsub ht) ⟨by linarith, by linarith⟩ hlt
    simpa [hdx] using this
  · rw [hL0, (hXd 1 t).deriv]
    have h := finger_slope_pos (d := -deriv x t) (r' := -deriv ρ t) (s := -Real.sin (t - t₀)) hσ2
      (by
        have := hanti ⟨by linarith, by linarith⟩ (hsub ht) hlt
        simpa [hdx] using this)
      (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])))
      (hρ0 t) (hρ1 t) (by rw [neg_mul_neg]; exact hρsign t) (hpush t ht)
    linear_combination h
  · simp only [funext_iff] at htilt
    intro p hp q hq hpq
    simp only [htilt]
    exact hmono (hsub hp) (hsub hq) hpq
  · rw [htilt]
    exact htd

end BridgePosition

end Knot
