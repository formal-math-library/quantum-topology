/-
Bridge position with a dividing plane: raising the maxima of a Morse knot above its minima.
-/
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bridge position and dividing planes

A Morse knot of `ℝ³` is in bridge position when a horizontal plane has all the maxima of the height
above it and all the minima below it.  Every Morse knot is isotopic to a Morse knot in bridge
position with the same number of maxima: an arc around each maximum is raised along a fixed
direction, chosen generic so that the raised arcs do not meet the rest of the knot.

## Main results

* `Knot.GenericHeight.exists_shear_forall_eq`: for generic slopes, the sheared projection of a
  space curve passes through the images of countably many given points only at their heights.
* `Knot.DividingPlane.exists_pos_forall_injective_near`: a closed plane curve that passes once
  through a point where its velocity is not zero has no double points near this point.
* `Knot.DividingPlane.exists_plateau_at_maxima`: a plateau function at the maxima of a Morse
  function on the circle.
* `Knot.Link.exists_isotopic_coord_bridgePosition`: the isotopy, for the third coordinate.
* `Knot.Link.IsMorse.exists_isotopic_bridgePosition`: every Morse knot is isotopic to a Morse
  knot in bridge position with the same number of maxima.
* `Knot.exists_isotopic_bridgePosition`: every knot `K` is isotopic to a Morse knot in bridge
  position with `bridgeNumber K` maxima and `bridgeNumber K` minima.
* `Knot.bridgeNumber_eq_sInf_bridgePosition`: the bridge number is the least number of maxima on
  the Morse knots of the isotopy class that are in bridge position.
-/

open Real Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace Knot

namespace GenericHeight

/-- Let `x`, `y`, `z` be differentiable functions and `F` a countable set of parameters.  For
suitable slopes `(α, β)` the plane curve `(x + α z, y + β z)` passes through its point of
parameter `a ∈ F` only at parameters `s` with `z s = z a`. -/
theorem exists_shear_forall_eq {x y z : ℝ → ℝ} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hz : Differentiable ℝ z) {F : Set ℝ} (hF : F.Countable) :
    ∃ α β : ℝ, ∀ a ∈ F, ∀ s, x s + α * z s = x a + α * z a → y s + β * z s = y a + β * z a →
      z s = z a := by
  set B : ℝ → Set (ℝ × ℝ) := fun a => (fun s => (-(x s - x a) / (z s - z a),
    -(y s - y a) / (z s - z a))) '' {s | z s ≠ z a} with hB
  have hBnull : volume (⋃ a ∈ F, B a) = 0 := by
    refine (measure_biUnion_null_iff hF).2 fun a _ =>
      Perturbation.volume_image_curve_eq_zero fun s hs => ?_
    have hs' : z s - z a ≠ 0 := sub_ne_zero.2 hs
    have hd : DifferentiableAt ℝ (fun s => z s - z a) s := (hz s).sub_const _
    exact (((hx s).sub_const _).neg.div hd hs').prodMk (((hy s).sub_const _).neg.div hd hs')
  have hne' : ((⋃ a ∈ F, B a)ᶜ).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcon
    rw [hcon] at hBnull
    exact ((isOpen_univ (X := ℝ × ℝ)).measure_pos (volume : Measure (ℝ × ℝ))
      Set.univ_nonempty).ne' hBnull
  obtain ⟨⟨α, β⟩, hab⟩ := hne'
  refine ⟨α, β, fun a ha s h1 h2 => ?_⟩
  by_contra hsa
  apply hab
  refine Set.mem_biUnion ha ⟨s, hsa, ?_⟩
  have hs' : z s - z a ≠ 0 := sub_ne_zero.2 hsa
  refine Prod.ext ?_ ?_
  · show -(x s - x a) / (z s - z a) = α
    rw [div_eq_iff hs']
    linarith
  · show -(y s - y a) / (z s - z a) = β
    rw [div_eq_iff hs']
    linarith

end GenericHeight

namespace DividingPlane

/-- A `C¹` function with non-zero derivative at `a` is injective near `a`. -/
theorem exists_pos_forall_eq_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a : ℝ}
    (h : deriv f a ≠ 0) :
    ∃ ρ > 0, ∀ s t, |s - a| < ρ → |t - a| < ρ → f s = f t → s = t := by
  have hc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hev : ∀ᶠ s in 𝓝 a, deriv f s ≠ 0 := hc.continuousAt.eventually_ne h
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  have key : ∀ s t, |s - a| < ρ → |t - a| < ρ → s < t → f s ≠ f t := by
    intro s t hs ht hst hfst
    obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_zero hst hf.continuous.continuousOn hfst
    refine hρ' (y := c) ?_ hc2
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hs ht
    exact ⟨by linarith [hc1.1], by linarith [hc1.2]⟩
  refine ⟨ρ, hρ, fun s t hs ht hfst => ?_⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd hfst (key s t hs ht hlt)
  · exact heq
  · exact absurd hfst.symm (key t s ht hs hgt)

/-- Let `(X, Y)` be a closed plane curve of class `C¹` that has non-zero velocity at the parameter
`a` and passes through its point of parameter `a` only once in a period.  Then the same holds for
all parameters near `a`: the points of parameter close to `a` are not double points of the
curve. -/
theorem exists_pos_forall_injective_near {X Y : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
    (hY : ContDiff ℝ 1 Y) (hXp : Function.Periodic X (2 * π)) (hYp : Function.Periodic Y (2 * π))
    {a : ℝ} (hd : deriv X a ≠ 0 ∨ deriv Y a ≠ 0)
    (hgen : ∀ s, X s = X a → Y s = Y a → ∃ k : ℤ, s - a = k * (2 * π)) :
    ∃ δ > 0, ∀ s, |s - a| < δ → ∀ t, X t = X s → Y t = Y s → ∃ k : ℤ, t - s = k * (2 * π) := by
  have hT : (0 : ℝ) < 2 * π := Real.two_pi_pos
  obtain ⟨ρ, hρ, hρπ, hinj⟩ : ∃ ρ > 0, ρ ≤ π ∧
      ∀ s t, |s - a| < ρ → |t - a| < ρ → X s = X t → Y s = Y t → s = t := by
    rcases hd with h | h
    · obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_forall_eq_of_deriv_ne_zero hX h
      exact ⟨min ρ π, lt_min hρ pi_pos, min_le_right _ _, fun s t hs ht h1 _ =>
        hρ' s t (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)) h1⟩
    · obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_forall_eq_of_deriv_ne_zero hY h
      exact ⟨min ρ π, lt_min hρ pi_pos, min_le_right _ _, fun s t hs ht _ h2 =>
        hρ' s t (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)) h2⟩
  -- the squared distance to the point of parameter `a`
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ t, D t = (X t - X a) ^ 2 + (Y t - Y a) ^ 2 := ⟨_, fun _ => rfl⟩
  have hDc : Continuous D := by
    have : D = fun t => (X t - X a) ^ 2 + (Y t - Y a) ^ 2 := funext hD
    rw [this]
    exact ((hX.continuous.sub continuous_const).pow 2).add
      ((hY.continuous.sub continuous_const).pow 2)
  have hD0 : D a = 0 := by rw [hD]; simp
  -- it is bounded below away from `a`
  have hAc : IsCompact (Icc (a - π) (a + π) ∩ {t | ρ ≤ |t - a|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hAne : (Icc (a - π) (a + π) ∩ {t | ρ ≤ |t - a|}).Nonempty :=
    ⟨a + π, ⟨by linarith [pi_pos], le_rfl⟩, by
      show ρ ≤ |a + π - a|
      rw [add_sub_cancel_left, abs_of_pos pi_pos]
      exact hρπ⟩
  obtain ⟨t₀, ht₀, hmin⟩ := hAc.exists_isMinOn hAne hDc.continuousOn
  have hm : 0 < D t₀ := by
    have h0 : 0 ≤ D t₀ := by rw [hD]; positivity
    refine lt_of_le_of_ne h0 fun h => ?_
    rw [hD] at h
    have h1 : X t₀ - X a = 0 := by nlinarith [sq_nonneg (X t₀ - X a), sq_nonneg (Y t₀ - Y a)]
    have h2 : Y t₀ - Y a = 0 := by nlinarith [sq_nonneg (X t₀ - X a), sq_nonneg (Y t₀ - Y a)]
    obtain ⟨k, hk⟩ := hgen t₀ (by linarith) (by linarith)
    have hk0 : k = 0 := by
      by_contra hne
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h4 : |t₀ - a| ≤ π := abs_le.2 ⟨by linarith [ht₀.1.1], by linarith [ht₀.1.2]⟩
      rw [hk, abs_mul, abs_of_pos hT] at h4
      nlinarith [pi_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    have h5 : ρ ≤ |t₀ - a| := ht₀.2
    rw [hk, abs_zero] at h5
    linarith
  -- near `a` it is small
  have hev : ∀ᶠ s in 𝓝 a, D s < D t₀ := by
    have := hDc.continuousAt.eventually_lt (f := D) (g := fun _ => D t₀) continuousAt_const
      (by rw [hD0]; exact hm)
    exact this
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₁ ρ, lt_min hδ₁ hρ, fun s hs t h1 h2 => ?_⟩
  have hs1 : D s < D t₀ := hδ₁' (by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
  have hs2 : |s - a| < ρ := hs.trans_le (min_le_right _ _)
  obtain ⟨k, hk⟩ := Perturbation.exists_int_sub_mul_mem_Ico hT (t - (a - π))
  have hX' : X (t - k * (2 * π)) = X t := hXp.sub_int_mul_eq k
  have hY' : Y (t - k * (2 * π)) = Y t := hYp.sub_int_mul_eq k
  have hDt : D (t - k * (2 * π)) = D s := by rw [hD, hD, hX', hY', h1, h2]
  have hmem : t - k * (2 * π) ∈ Icc (a - π) (a + π) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hclose : |t - k * (2 * π) - a| < ρ := by
    by_contra hcon
    rw [not_lt] at hcon
    have := isMinOn_iff.1 hmin _ ⟨hmem, hcon⟩
    linarith
  have := hinj _ _ hclose hs2 (by rw [hX', h1]) (by rw [hY', h2])
  exact ⟨k, by linarith⟩

/-- For `δ > 0`, a real number whose cosine exceeds `cos δ` is within `δ` of a multiple of
`2π`. -/
theorem exists_int_abs_sub_lt_of_cos_lt {δ : ℝ} (hδ : 0 < δ) {τ : ℝ} (h : cos δ < cos τ) :
    ∃ k : ℤ, |τ - k * (2 * π)| < δ := by
  obtain ⟨k, hk⟩ := Perturbation.exists_int_sub_mul_mem_Ico Real.two_pi_pos (τ + π)
  refine ⟨k, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : cos (τ - k * (2 * π)) = cos τ := Real.cos_sub_int_mul_two_pi τ k
  have h2 : |τ - k * (2 * π)| ≤ π := abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have h3 : cos |τ - k * (2 * π)| ≤ cos δ := cos_le_cos_of_nonneg_of_le_pi hδ.le h2 hcon
  rw [cos_abs, h1] at h3
  linarith

/-- **A plateau function at the maxima of a Morse function on the circle.**  Let `z` be a smooth
`2π`-periodic function with only non-degenerate critical points, and let `δ > 0`.  There is a
smooth `2π`-periodic function `g`, equal to `1` near the local maxima of `z`, equal to `0` near
its other critical points and outside the `δ`-neighbourhood of its local maxima, such that
`z + u g` has no other critical points than `z`, for all `u ≥ 0`. -/
theorem exists_plateau_at_maxima {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (hp : Function.Periodic z (2 * π)) (hM : ∀ t, deriv z t = 0 → deriv (deriv z) t ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g (2 * π) ∧
      (∀ t, IsLocalMax z t → ∀ᶠ s in 𝓝 t, g s = 1) ∧
      (∀ t, deriv z t = 0 → ¬ IsLocalMax z t → ∀ᶠ s in 𝓝 t, g s = 0) ∧
      (∀ t u, 0 ≤ u → deriv z t + u * deriv g t = 0 → deriv z t = 0) ∧
      ∀ t, g t ≠ 0 → ∃ a, IsLocalMax z a ∧ |t - a| < δ := by
  have hT : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hz2 : ContDiff ℝ 2 z := hz.of_le (by norm_cast)
  have hdz : Differentiable ℝ (deriv z) := NondegenerateCritical.differentiable_deriv hz2
  have hdp : Function.Periodic (deriv z) (2 * π) := Perturbation.periodic_deriv hp
  -- the maxima in a period
  have hfin : {t | t ∈ Ico 0 (2 * π) ∧ IsLocalMax z t}.Finite :=
    (NondegenerateCritical.finite_isLocalMax hz2 hM 0 (2 * π)).subset
      fun t ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, ∀ s, s ∈ F ↔ s ∈ Ico 0 (2 * π) ∧ IsLocalMax z s :=
    ⟨hfin.toFinset, fun s => by simp⟩
  have hshift : ∀ t (k : ℤ), IsLocalMax z t → IsLocalMax z (t + k * (2 * π)) := by
    intro t k ht
    have h1 := Link.isLocalMax_sub_of_periodic (hp.int_mul (-k)) ht
    have e : t - ((-k : ℤ) : ℝ) * (2 * π) = t + k * (2 * π) := by push_cast; ring
    rwa [e] at h1
  have hmaxF : ∀ t, IsLocalMax z t → ∃ a ∈ F, ∃ k : ℤ, t = a + k * (2 * π) := by
    intro t ht
    obtain ⟨k, hk⟩ := Perturbation.exists_int_sub_mul_mem_Ico hT t
    exact ⟨t - k * (2 * π), (hF _).2 ⟨hk, Link.isLocalMax_sub_of_periodic (hp.int_mul k) ht⟩, k,
      by ring⟩
  -- near each maximum the derivative changes sign
  have hsign : ∀ a ∈ F, ∃ ρ > 0, ∀ τ, τ ≠ 0 → |τ| < ρ → deriv z (a + τ) * τ < 0 := by
    intro a ha
    have hmax := ((hF a).1 ha).2
    have h0 : deriv z a = 0 := hmax.deriv_eq_zero
    have h2 : deriv (deriv z) a < 0 := ((NondegenerateCritical.isLocalMax_iff hz2 hM a).1 hmax).2
    have hs := hasDerivAt_iff_tendsto_slope.1 (hdz a).hasDerivAt
    have hev : ∀ᶠ s in 𝓝[≠] a, slope (deriv z) a s < 0 := hs.eventually (gt_mem_nhds h2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ, hρ'⟩ := hev
    refine ⟨ρ, hρ, fun τ hτ hτρ => ?_⟩
    have h3 := hρ' (y := a + τ) (by rw [Real.dist_eq]; simpa using hτρ) (by simpa using hτ)
    rw [slope_def_field, h0, sub_zero, add_sub_cancel_left] at h3
    have e : deriv z (a + τ) * τ = deriv z (a + τ) / τ * τ ^ 2 := by field_simp
    rw [e]
    exact mul_neg_of_neg_of_pos h3 (by positivity)
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ : ∃ ρ₁ > 0, ∀ a ∈ F, ∀ τ, τ ≠ 0 → |τ| < ρ₁ →
      deriv z (a + τ) * τ < 0 := by
    choose! ρ hρ hρ' using hsign
    obtain ⟨m, hm, hm'⟩ := Perturbation.exists_pos_le_of_finite (ι := F) (fun a => ρ a)
      (fun a => hρ a a.2)
    exact ⟨m, hm, fun a ha τ hτ hτm => hρ' a ha τ hτ (hτm.trans_le (hm' ⟨a, ha⟩))⟩
  obtain ⟨δ', hδ', hδ'δ, hδ'ρ, hδ'π⟩ : ∃ δ' > 0, δ' ≤ δ ∧ 2 * δ' ≤ ρ₁ ∧ δ' ≤ π := by
    refine ⟨min δ (min (ρ₁ / 2) π), lt_min hδ (lt_min (by positivity) pi_pos), min_le_left _ _,
      ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    have := (min_le_right δ (min (ρ₁ / 2) π)).trans (min_le_left _ _)
    linarith
  -- the zones around the maxima
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = cos δ' := ⟨_, rfl⟩
  have hc₀1 : c₀ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hδ'π hδ'
    rwa [cos_zero, ← hc₀] at this
  have hzone : ∀ a ∈ F, ∀ t, c₀ < cos (t - a) →
      ∃ k : ℤ, ∃ τ, |τ| < δ' ∧ t = a + k * (2 * π) + τ := by
    intro a _ t h
    rw [hc₀] at h
    obtain ⟨k, hk⟩ := exists_int_abs_sub_lt_of_cos_lt hδ' h
    exact ⟨k, t - a - k * (2 * π), hk, by ring⟩
  have hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ t, c₀ < cos (t - a) → cos (t - b) ≤ c₀ := by
    intro a ha b hb hab t h1
    by_contra h2
    rw [not_le] at h2
    obtain ⟨k, τ, hτ, e1⟩ := hzone a ha t h1
    obtain ⟨l, σ, hσ, e2⟩ := hzone b hb t h2
    have hne : τ - σ ≠ 0 := by
      intro h0
      have h3 : a - b = ((l - k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
      have hlk : l - k = 0 := by
        by_contra hne
        have h4 : (1 : ℝ) ≤ |((l - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h5 : |a - b| < 2 * π := by
          rw [abs_lt]
          constructor <;>
            linarith [((hF a).1 ha).1.1, ((hF a).1 ha).1.2, ((hF b).1 hb).1.1, ((hF b).1 hb).1.2]
        rw [h3, abs_mul, abs_of_pos hT] at h5
        nlinarith
      rw [hlk, Int.cast_zero, zero_mul] at h3
      exact hab (by linarith)
    have hlt : |τ - σ| < ρ₁ := by
      rw [abs_lt] at hτ hσ ⊢
      constructor <;> linarith
    have h3 := hρ₁' a ha (τ - σ) hne hlt
    have h4 : deriv z (a + (τ - σ)) = 0 := by
      have e : a + (τ - σ) = b + ((l - k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
      rw [e, hdp.int_mul (l - k) b]
      exact ((hF b).1 hb).2.deriv_eq_zero
    rw [h4, zero_mul] at h3
    exact lt_irrefl _ h3
  -- a smooth monotone step
  obtain ⟨B, hBs, hBmono, hB0, hB1⟩ : ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧ Monotone B ∧
      (∀ x, x ≤ (2 * c₀ + 1) / 3 → B x = 0) ∧ ∀ x, (c₀ + 2) / 3 ≤ x → B x = 1 := by
    refine ⟨fun x => Real.smoothTransition ((x - (2 * c₀ + 1) / 3) / ((1 - c₀) / 3)),
      ?_, ?_, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    · intro x y hxy
      exact Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
    · intro x hx
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · intro x hx
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ (by linarith)]
      linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = ∑ a ∈ F, B (cos (t - a)) := ⟨_, fun _ => rfl⟩
  have hgs : ContDiff ℝ ∞ g := by
    have : g = fun t => ∑ a ∈ F, B (cos (t - a)) := funext hg
    rw [this]
    exact ContDiff.sum fun a _ => hBs.comp (contDiff_cos.comp (contDiff_id.sub contDiff_const))
  have hgp : Function.Periodic g (2 * π) := by
    intro t
    rw [hg, hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show t + 2 * π - a = t - a + 2 * π by ring, cos_add_two_pi]
  have hgzone : ∀ a ∈ F, ∀ t, c₀ < cos (t - a) → g t = B (cos (t - a)) := by
    intro a ha t ht
    rw [hg, Finset.sum_eq_single a]
    · intro b hb hba
      exact hB0 _ ((hdisj a ha b hb (Ne.symm hba) t ht).trans (by linarith))
    · intro h
      exact absurd ha h
  have hopen : ∀ (a c : ℝ), IsOpen {s : ℝ | c < cos (s - a)} := fun a c =>
    isOpen_lt continuous_const (continuous_cos.comp (continuous_id.sub continuous_const))
  have hoff : ∀ t, (∀ a ∈ F, cos (t - a) ≤ c₀) → ∀ᶠ s in 𝓝 t, g s = 0 := by
    intro t ht
    have hev : ∀ᶠ s in 𝓝 t, ∀ a ∈ F, cos (s - a) < (2 * c₀ + 1) / 3 := by
      rw [Filter.eventually_all_finset]
      intro a ha
      have ho : IsOpen {s : ℝ | cos (s - a) < (2 * c₀ + 1) / 3} :=
        isOpen_lt (continuous_cos.comp (continuous_id.sub continuous_const)) continuous_const
      exact ho.mem_nhds (by show cos (t - a) < (2 * c₀ + 1) / 3; linarith [ht a ha])
    filter_upwards [hev] with s hs
    rw [hg]
    exact Finset.sum_eq_zero fun a ha => hB0 _ (hs a ha).le
  -- in a zone the only critical point of `z + u g` is the maximum
  have hcrit : ∀ a ∈ F, ∀ t, c₀ < cos (t - a) → ∀ u, 0 ≤ u → deriv z t + u * deriv g t = 0 →
      ∃ k : ℤ, t = a + k * (2 * π) := by
    intro a ha t ht u hu h0
    obtain ⟨k, τ, hτ, e⟩ := hzone a ha t ht
    refine ⟨k, ?_⟩
    by_contra hne
    have hτ0 : τ ≠ 0 := fun h => hne (by rw [e, h, add_zero])
    have hz' : deriv z t = deriv z (a + τ) := by
      rw [e, show a + k * (2 * π) + τ = a + τ + k * (2 * π) by ring]
      exact hdp.int_mul k (a + τ)
    have h3 := hρ₁' a ha τ hτ0 (by linarith)
    have hgd : deriv g t = deriv B (cos (t - a)) * (-sin (t - a)) := by
      have hev : g =ᶠ[𝓝 t] fun s => B (cos (s - a)) := by
        filter_upwards [(hopen a c₀).mem_nhds ht] with s hs using hgzone a ha s hs
      rw [hev.deriv_eq]
      have hB' : HasDerivAt B (deriv B (cos (t - a))) (cos (t - a)) :=
        (hBs.differentiable (by simp) _).hasDerivAt
      have hc : HasDerivAt (fun s => cos (s - a)) (-sin (t - a)) t := by
        have h := ((hasDerivAt_id' t).sub_const a).cos
        simpa using h
      exact (hB'.comp t hc).deriv
    have hsin : sin (t - a) = sin τ := by
      rw [e, show a + k * (2 * π) + τ - a = τ + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
    have hsinτ : 0 < sin τ * τ := by
      rcases lt_or_gt_of_ne hτ0 with hneg | hpos
      · have : sin τ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [abs_lt.1 hτ])
        exact mul_pos_of_neg_of_neg this hneg
      · have : 0 < sin τ := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.1 hτ])
        exact mul_pos this hpos
    have hB'nn : 0 ≤ deriv B (cos (t - a)) := hBmono.deriv_nonneg
    have h4 : (deriv z t + u * deriv g t) * τ < 0 := by
      rw [hgd, hsin, hz']
      have h5 : 0 ≤ u * deriv B (cos (t - a)) * (sin τ * τ) :=
        mul_nonneg (mul_nonneg hu hB'nn) hsinτ.le
      nlinarith
    rw [h0, zero_mul] at h4
    exact lt_irrefl _ h4
  refine ⟨g, hgs, hgp, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, k, rfl⟩ := hmaxF t ht
    have hcos : cos (a + k * (2 * π) - a) = 1 := by
      rw [add_sub_cancel_left, Real.cos_int_mul_two_pi]
    filter_upwards [(hopen a ((c₀ + 2) / 3)).mem_nhds
      (by show (c₀ + 2) / 3 < cos (a + k * (2 * π) - a); rw [hcos]; linarith)] with s hs
    have hs' : (c₀ + 2) / 3 < cos (s - a) := hs
    rw [hgzone a ha s (by linarith), hB1 _ hs'.le]
  · intro t ht hnm
    apply hoff
    intro a ha
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨k, hk⟩ := hcrit a ha t hcon 0 le_rfl (by rw [zero_mul, add_zero]; exact ht)
    apply hnm
    rw [hk]
    exact hshift a k ((hF a).1 ha).2
  · intro t u hu h0
    by_cases hzone' : ∃ a ∈ F, c₀ < cos (t - a)
    · obtain ⟨a, ha, hta⟩ := hzone'
      obtain ⟨k, hk⟩ := hcrit a ha t hta u hu h0
      rw [hk, hdp.int_mul k a]
      exact ((hF a).1 ha).2.deriv_eq_zero
    · push Not at hzone'
      have hev : g =ᶠ[𝓝 t] fun _ => 0 := hoff t hzone'
      rw [hev.deriv_eq, deriv_const, mul_zero, add_zero] at h0
      exact h0
  · intro t ht
    have hex : ∃ a ∈ F, B (cos (t - a)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ht (by rw [hg]; exact Finset.sum_eq_zero hcon)
    obtain ⟨a, ha, hBa⟩ := hex
    have hcos : c₀ < cos (t - a) := by
      by_contra hcon
      rw [not_lt] at hcon
      exact hBa (hB0 _ (by linarith))
    obtain ⟨k, τ, hτ, e⟩ := hzone a ha t hcos
    refine ⟨a + k * (2 * π), hshift a k ((hF a).1 ha).2, ?_⟩
    rw [e, add_sub_cancel_left]
    exact hτ.trans_le hδ'δ

end DividingPlane

namespace Link

open DividingPlane

/-- **Bridge position.**  Let `K` be a knot of `ℝ³` on which the third coordinate has only
non-degenerate critical points.  Then `K` is isotopic to a knot with the same property on which
the third coordinate has its local maxima at the same parameters, and all of them above a level
`c`, and all its local minima below `c`.  The isotopy raises a neighbourhood of each maximum
along a direction that is generic, so that the raised arcs do not meet the rest of the knot. -/
theorem exists_isotopic_coord_bridgePosition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hM : ∀ t, deriv (fun s => K 0 s 2) t = 0 → deriv (deriv fun s => K 0 s 2) t ≠ 0) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K' ∧
      (∀ t, deriv (fun s => K' 0 s 2) t = 0 → deriv (deriv fun s => K' 0 s 2) t ≠ 0) ∧
      (∀ t, IsLocalMax (fun s => K' 0 s 2) t ↔ IsLocalMax (fun s => K 0 s 2) t) ∧
      ∃ c, (∀ t, IsLocalMax (fun s => K' 0 s 2) t → c < K' 0 t 2) ∧
        ∀ t, IsLocalMin (fun s => K' 0 s 2) t → K' 0 t 2 < c := by
  have hT : (0 : ℝ) < 2 * π := Real.two_pi_pos
  -- the coordinates of the knot
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun s => K 0 s 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun s => K 0 s 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℝ, z = fun s => K 0 s 2 := ⟨_, rfl⟩
  rw [← hz] at hM ⊢
  have hxs : ContDiff ℝ ∞ x := hx ▸ K.contDiff_coord 0 0
  have hys : ContDiff ℝ ∞ y := hy ▸ K.contDiff_coord 0 1
  have hzs : ContDiff ℝ ∞ z := hz ▸ K.contDiff_coord 0 2
  have hxp : Function.Periodic x (2 * π) := hx ▸ K.periodic_coord 0 0
  have hyp : Function.Periodic y (2 * π) := hy ▸ K.periodic_coord 0 1
  have hzp : Function.Periodic z (2 * π) := hz ▸ K.periodic_coord 0 2
  have hxd : Differentiable ℝ x := hxs.differentiable (by simp)
  have hyd : Differentiable ℝ y := hys.differentiable (by simp)
  have hzd : Differentiable ℝ z := hzs.differentiable (by simp)
  have hz2 : ContDiff ℝ 2 z := hzs.of_le (by norm_cast)
  have hKx : ∀ s, K 0 s 0 = x s := fun s => by rw [hx]
  have hKy : ∀ s, K 0 s 1 = y s := fun s => by rw [hy]
  have hKz : ∀ s, K 0 s 2 = z s := fun s => by rw [hz]
  -- a generic direction
  have hfin : {t | t ∈ Icc 0 (2 * π) ∧ IsLocalMax z t}.Finite :=
    NondegenerateCritical.finite_isLocalMax hz2 hM 0 (2 * π)
  obtain ⟨α, β, hαβ⟩ := GenericHeight.exists_shear_forall_eq hxd hyd hzd hfin.countable
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, ∀ s, X s = x s + α * z s := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, ∀ s, Y s = y s + β * z s := ⟨_, fun _ => rfl⟩
  have hXs : ContDiff ℝ 1 X := by
    rw [funext hX]
    exact (hxs.add (contDiff_const.mul hzs)).of_le (by norm_cast)
  have hYs : ContDiff ℝ 1 Y := by
    rw [funext hY]
    exact (hys.add (contDiff_const.mul hzs)).of_le (by norm_cast)
  have hXp : Function.Periodic X (2 * π) := fun s => by rw [hX, hX, hxp s, hzp s]
  have hYp : Function.Periodic Y (2 * π) := fun s => by rw [hY, hY, hyp s, hzp s]
  have hXd : ∀ a, deriv X a = deriv x a + α * deriv z a := fun a => by
    rw [funext hX]
    exact ((hxd a).hasDerivAt.add ((hzd a).hasDerivAt.const_mul α)).deriv
  have hYd : ∀ a, deriv Y a = deriv y a + β * deriv z a := fun a => by
    rw [funext hY]
    exact ((hyd a).hasDerivAt.add ((hzd a).hasDerivAt.const_mul β)).deriv
  have hderivK : ∀ t, deriv (K 0) t 2 = deriv z t := fun t => by
    rw [hz]
    exact deriv_euclidean_apply ((K.contDiff 0).differentiable (by simp) t) 2
  -- the projection along this direction is an embedding near the maxima
  have hreduce : ∀ a, IsLocalMax z a → ∃ k₀ : ℤ,
      a - k₀ * (2 * π) ∈ {t | t ∈ Icc 0 (2 * π) ∧ IsLocalMax z t} := by
    intro a ha
    obtain ⟨k₀, hk₀⟩ := Perturbation.exists_int_sub_mul_mem_Ico hT a
    exact ⟨k₀, Ico_subset_Icc_self hk₀, isLocalMax_sub_of_periodic (hzp.int_mul k₀) ha⟩
  have hmaxgen : ∀ a, IsLocalMax z a → (deriv X a ≠ 0 ∨ deriv Y a ≠ 0) ∧
      ∀ s, X s = X a → Y s = Y a → ∃ k : ℤ, s - a = k * (2 * π) := by
    intro a ha
    have hz0 : deriv z a = 0 := ha.deriv_eq_zero
    constructor
    · by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [hXd, hz0, mul_zero, add_zero] at h1
      rw [hYd, hz0, mul_zero, add_zero] at h2
      apply K.deriv_ne_zero 0 a
      have hdiff : DifferentiableAt ℝ (K 0) a := (K.contDiff 0).differentiable (by simp) a
      ext j
      rw [deriv_euclidean_apply hdiff j]
      fin_cases j
      · rw [hx] at h1
        exact h1
      · rw [hy] at h2
        exact h2
      · rw [hz] at hz0
        exact hz0
    · intro s h1 h2
      obtain ⟨k₀, hk₀⟩ := hreduce a ha
      have hxa : x (a - k₀ * (2 * π)) = x a := hxp.sub_int_mul_eq k₀
      have hya : y (a - k₀ * (2 * π)) = y a := hyp.sub_int_mul_eq k₀
      have hza : z (a - k₀ * (2 * π)) = z a := hzp.sub_int_mul_eq k₀
      rw [hX, hX] at h1
      rw [hY, hY] at h2
      have hzs' : z s = z (a - k₀ * (2 * π)) :=
        hαβ _ hk₀ s (by rw [hxa, hza]; exact h1) (by rw [hya, hza]; exact h2)
      have hK : K 0 s = K 0 (a - k₀ * (2 * π)) := by
        ext j
        fin_cases j
        · show K 0 s 0 = K 0 (a - k₀ * (2 * π)) 0
          rw [hKx, hKx, hxa]
          rw [hzs', hza] at h1
          linarith
        · show K 0 s 1 = K 0 (a - k₀ * (2 * π)) 1
          rw [hKy, hKy, hya]
          rw [hzs', hza] at h2
          linarith
        · show K 0 s 2 = K 0 (a - k₀ * (2 * π)) 2
          rw [hKz, hKz]
          exact hzs'
      obtain ⟨-, k, hk⟩ := K.injective hK
      exact ⟨k - k₀, by push_cast; linarith⟩
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ a, IsLocalMax z a → ∀ s, |s - a| < δ →
      ∀ t, X t = X s → Y t = Y s → ∃ k : ℤ, t - s = k * (2 * π) := by
    have hloc : ∀ a : {t | t ∈ Icc 0 (2 * π) ∧ IsLocalMax z t}, ∃ δ : ℝ, 0 < δ ∧
        ∀ s, |s - (a : ℝ)| < δ → ∀ t, X t = X s → Y t = Y s → ∃ k : ℤ, t - s = k * (2 * π) :=
      fun a =>
      exists_pos_forall_injective_near hXs hYs hXp hYp (hmaxgen a a.2.2).1 (hmaxgen a a.2.2).2
    choose δ hδ hδ' using hloc
    have : Finite {t | t ∈ Icc 0 (2 * π) ∧ IsLocalMax z t} := hfin.to_subtype
    obtain ⟨m, hm, hm'⟩ := Perturbation.exists_pos_le_of_finite δ hδ
    refine ⟨m, hm, fun a ha s hs t h1 h2 => ?_⟩
    obtain ⟨k₀, hk₀⟩ := hreduce a ha
    have hs' : |s - k₀ * (2 * π) - (a - k₀ * (2 * π))| < δ ⟨_, hk₀⟩ := by
      rw [show s - k₀ * (2 * π) - (a - k₀ * (2 * π)) = s - a by ring]
      exact hs.trans_le (hm' ⟨_, hk₀⟩)
    obtain ⟨k, hk⟩ := hδ' ⟨_, hk₀⟩ (s - k₀ * (2 * π)) hs' t
      (by rw [hXp.sub_int_mul_eq k₀]; exact h1) (by rw [hYp.sub_int_mul_eq k₀]; exact h2)
    exact ⟨k - k₀, by push_cast; linarith⟩
  -- the plateau function and the size of the lift
  obtain ⟨g, hgs, hgp, hg1, hg0, hgcrit, hgsupp⟩ := exists_plateau_at_maxima hzs hzp hM hδ
  have hgd : Differentiable ℝ g := hgs.differentiable (by simp)
  obtain ⟨t₁, -, ht₁⟩ := K.exists_forall_coord_le 0 2
  obtain ⟨t₀, -, ht₀⟩ := K.exists_forall_coord_ge 0 2
  simp only [hKz] at ht₁ ht₀
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = z t₁ - z t₀ + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by linarith [ht₀ t₁]
  have hgconst : ∀ t, deriv z t = 0 → deriv g t = 0 := by
    intro t ht
    by_cases hmax : IsLocalMax z t
    · have hev : g =ᶠ[𝓝 t] fun _ => 1 := hg1 t hmax
      rw [hev.deriv_eq, deriv_const]
    · have hev : g =ᶠ[𝓝 t] fun _ => 0 := hg0 t ht hmax
      rw [hev.deriv_eq, deriv_const]
  -- the family of knots
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v = !₂[-α, -β, 1] := ⟨_, rfl⟩
  have hv0 : v 0 = -α := by rw [hv]; rfl
  have hv1 : v 1 = -β := by rw [hv]; rfl
  have hv2 : v 2 = 1 := by rw [hv]; rfl
  have hreg : ∀ u, 0 ≤ u → ∀ (i : Fin 1) t, deriv (fun t => K i t + (u * C * g t) • v) t ≠ 0 := by
    intro u hu i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hd : HasDerivAt (fun t => K 0 t + (u * C * g t) • v)
        (deriv (K 0) t + (u * C * deriv g t) • v) t :=
      ((K.contDiff 0).differentiable (by simp) t).hasDerivAt.add
        (((hgd t).hasDerivAt.const_mul (u * C)).smul_const v)
    rw [hd.deriv]
    intro h0
    have h2 : deriv z t + u * C * deriv g t = 0 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hv2, mul_one,
        hderivK] at this
      exact this
    have hz0 : deriv z t = 0 := hgcrit t (u * C) (by positivity) h2
    rw [hgconst t hz0, mul_zero, zero_smul, add_zero] at h0
    exact K.deriv_ne_zero 0 t h0
  have hinj : ∀ u : ℝ, ∀ (i j : Fin 1) s t,
      K i s + (u * C * g s) • v = K j t + (u * C * g t) • v →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u i j s t h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨rfl, ?_⟩
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, mul_one, hKx, hKy,
      hKz] at e0 e1 e2
    have hXst : X s = X t := by rw [hX, hX]; linear_combination e0 + α * e2
    have hYst : Y s = Y t := by rw [hY, hY]; linear_combination e1 + β * e2
    by_cases hgs0 : g s = 0
    · by_cases hgt0 : g t = 0
      · rw [hgs0, hgt0, mul_zero, zero_smul, add_zero, add_zero] at h
        exact (K.injective h).2
      · obtain ⟨a, ha, hta⟩ := hgsupp t hgt0
        exact hδ' a ha t hta s hXst hYst
    · obtain ⟨a, ha, hsa⟩ := hgsupp s hgs0
      obtain ⟨k, hk⟩ := hδ' a ha s hsa t hXst.symm hYst.symm
      exact ⟨-k, by push_cast; linarith⟩
  have hper : ∀ u : ℝ, ∀ i : Fin 1,
      Function.Periodic (fun t => K i t + (u * C * g t) • v) (2 * π) := by
    intro u i t
    show K i (t + 2 * π) + (u * C * g (t + 2 * π)) • v = K i t + (u * C * g t) • v
    rw [K.periodic i t, hgp t]
  let K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    ofContDiff (fun i t => K i t + (1 * C * g t) • v)
      (fun i => (K.contDiff i).add ((contDiff_const.mul hgs).smul contDiff_const))
      (hper 1) (hreg 1 zero_le_one) (hinj 1)
  have hiso : K.IsotopicB K' := by
    refine isotopic_of_curveFamily K K' (fun u i t => K i t + (u * C * g t) • v) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      have hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K i p.2 := (K.contDiff i).comp contDiff_snd
      have hg' : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.2 := hgs.comp contDiff_snd
      exact hK.add (((contDiff_fst.mul contDiff_const).mul hg').smul contDiff_const)
    · exact fun u _ => hper u
    · exact fun u hu => hreg u hu.1
    · exact fun u _ => hinj u
    · intro i t
      show K i t + (0 * C * g t) • v = K i t
      rw [zero_mul, zero_mul, zero_smul, add_zero]
    · intro i t
      rfl
  -- the height on the new knot
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s => K' 0 s 2 := ⟨_, rfl⟩
  have hval : ∀ s, h s = z s + C * g s := by
    intro s
    rw [hh]
    show (K 0 s + (1 * C * g s) • v) 2 = z s + C * g s
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv2, mul_one, one_mul, hKz]
  have hhs : ContDiff ℝ 2 h := hh ▸ (K'.contDiff_coord 0 2).of_le (by norm_cast)
  have hhd : ∀ t, deriv h t = deriv z t + C * deriv g t := fun t => by
    rw [funext hval]
    exact ((hzd t).hasDerivAt.add ((hgd t).hasDerivAt.const_mul C)).deriv
  have hcrit : ∀ t, deriv h t = 0 → deriv z t = 0 := fun t ht =>
    hgcrit t C hCpos.le (by rw [← hhd]; exact ht)
  have hev : ∀ t, deriv z t = 0 → h =ᶠ[𝓝 t] fun s => z s + C * g t := by
    intro t ht
    by_cases hmax : IsLocalMax z t
    · have h1 := hg1 t hmax
      filter_upwards [h1] with s hs
      rw [hval, hs, h1.self_of_nhds]
    · have h0 := hg0 t ht hmax
      filter_upwards [h0] with s hs
      rw [hval, hs, h0.self_of_nhds]
  have hmaxiff : ∀ t, IsLocalMax h t ↔ IsLocalMax z t := by
    intro t
    constructor
    · intro hm
      filter_upwards [hm, hev t (hcrit t hm.deriv_eq_zero)] with s hs hs'
      have h1 := hval t
      linarith
    · intro hm
      filter_upwards [hm, hev t hm.deriv_eq_zero] with s hs hs'
      have h1 := hval t
      linarith
  have hmorse : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0 := by
    intro t ht
    have h0 := hcrit t ht
    have h1 : deriv h =ᶠ[𝓝 t] deriv z := by
      filter_upwards [(hev t h0).eventually_nhds] with u hu
      have hu' : h =ᶠ[𝓝 u] fun s => z s + C * g t := hu
      rw [hu'.deriv_eq, deriv_add_const]
    rw [h1.deriv_eq]
    exact hM t h0
  have hmaxval : ∀ t, IsLocalMax h t → z t₁ + 1 / 2 < h t := by
    intro t hm
    rw [hval, (hg1 t ((hmaxiff t).1 hm)).self_of_nhds]
    linarith [ht₀ t]
  have hminval : ∀ t, IsLocalMin h t → h t < z t₁ + 1 / 2 := by
    intro t hm
    have hnm : ¬ IsLocalMax z t := by
      intro hm'
      have h1 := NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hhs ((hmaxiff t).2 hm')
      have h2 := NondegenerateCritical.deriv_deriv_nonneg_of_isLocalMin hhs hm
      exact hmorse t hm.deriv_eq_zero (le_antisymm h1 h2)
    rw [hval, (hg0 t (hcrit t hm.deriv_eq_zero) hnm).self_of_nhds]
    linarith [ht₁ t]
  subst hh
  exact ⟨K', hiso, hmorse, hmaxiff, z t₁ + 1 / 2, hmaxval, hminval⟩

/-- **Bridge position.**  Every Morse knot of `ℝ³` is isotopic to a Morse knot with the same
number of maxima of the height that is in bridge position: there is a level `c` with all the maxima
of the height above it and all the minima below it. -/
theorem IsMorse.exists_isotopic_bridgePosition
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = (heightMaxima K).encard ∧
      ∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
        ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c := by
  obtain ⟨K', hiso, hM, hmax, c, hc1, hc2⟩ := K.exists_isotopic_coord_bridgePosition (hK 0)
  refine ⟨K', hiso, fun i t => ?_, ?_, c, hc1, hc2⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hM t
  · have h1 := K'.encard_setOf_isLocalMax_coord 0 2
    have h2 := K.encard_setOf_isLocalMax_coord 0 2
    have h3 : {t | t ∈ Set.Ico 0 (2 * π) ∧ IsLocalMax (fun s => K' 0 s 2) t} =
        {t | t ∈ Set.Ico 0 (2 * π) ∧ IsLocalMax (fun s => K 0 s 2) t} := by
      ext t
      exact and_congr_right fun _ => hmax t
    rw [h3] at h1
    exact h1.trans h2.symm

end Link

/-- Every knot `K` of `ℝ³` is isotopic to a Morse knot in bridge position on which the height has
`bridgeNumber K` maxima and `bridgeNumber K` minima. -/
theorem exists_isotopic_bridgePosition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = bridgeNumber K ∧
      {p | ∃ t, K' 0 t = p ∧ IsLocalMin (K'.height 0) t}.encard = bridgeNumber K ∧
      ∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
        ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c := by
  obtain ⟨K₁, hiso₁, hM₁, hn₁⟩ := exists_isMorse_encard_eq_bridgeNumber K
  obtain ⟨K', hiso, hM, hn, hc⟩ := hM₁.exists_isotopic_bridgePosition
  exact ⟨K', hiso₁.trans hiso, hM, hn.trans hn₁, (encard_heightMinima_eq hM).trans (hn.trans hn₁),
    hc⟩

/-- The bridge number does not depend on whether the knots are required to be in bridge position:
it is also the least number of maxima of the height on the Morse knots of the isotopy class that
are in bridge position. -/
theorem bridgeNumber_eq_sInf_bridgePosition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse ∧
        (∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
          ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c) ∧
        (heightMaxima K').encard = n} := by
  unfold bridgeNumber
  congr 1
  ext n
  constructor
  · rintro ⟨K', hiso, hM, hn⟩
    obtain ⟨K'', hiso', hM', hn', hc⟩ := hM.exists_isotopic_bridgePosition
    exact ⟨K'', hiso.trans hiso', hM', hc, hn'.trans hn⟩
  · rintro ⟨K', hiso, hM, -, hn⟩
    exact ⟨K', hiso, hM, hn⟩

end Knot
