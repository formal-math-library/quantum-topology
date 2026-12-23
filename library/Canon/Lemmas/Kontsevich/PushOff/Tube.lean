/-
The distance of the points of a curve from the points of its push-off along a normal field.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Curves and their push-offs

Let `γ` be an embedded curve and `ν` a field of vectors along it that is nowhere tangent to it.
Then the push-off of `γ` by a small `ε` along `ν` stays away from `γ`: the distance of the point
`γ x` from the point `γ y + ε ν y` is at least a constant times `‖γ x - γ y‖ + |ε|`, for all `x` and
`y`. Near the diagonal this is the linear independence of the velocity and of the field, away
from it the injectivity of the curve, and the rest is compactness.

## Main results

* `Kontsevich.PushOff.eventually_le_norm_sub_sub_smul`: the bound near a point of the curve.
* `Kontsevich.PushOff.exists_forall_le_norm_sub_sub_smul`: the bound on a compact set of parameters.
-/

open Set Filter Topology

noncomputable section

namespace Kontsevich.PushOff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A combination of two independent vectors is at least as long as a constant times the sum of the
sizes of its coefficients. -/
theorem exists_pos_forall_le_norm_smul_sub_smul {v n : E} (h : LinearIndependent ℝ ![v, n]) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, c * (|a| + |b|) ≤ ‖a • v - b • n‖ := by
  let f : ℝ × ℝ →ₗ[ℝ] E :=
    (LinearMap.toSpanSingleton ℝ E v).coprod (-LinearMap.toSpanSingleton ℝ E n)
  have hf : ∀ p : ℝ × ℝ, f p = p.1 • v - p.2 • n := fun p => by simp [f, sub_eq_add_neg]
  have hker : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun p hp => ?_
    rw [hf, sub_eq_add_neg, ← neg_smul] at hp
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hp
    exact Prod.ext h1 (neg_eq_zero.1 h2)
  obtain ⟨K, hK, hanti⟩ := f.exists_antilipschitzWith hker
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(2 * K)⁻¹, by positivity, fun a b => ?_⟩
  have h1 := hanti.le_mul_dist (a, b) 0
  rw [map_zero, dist_zero_right, dist_zero_right, hf] at h1
  have h2 : |a| ≤ ‖(a, b)‖ := norm_fst_le (a, b)
  have h3 : |b| ≤ ‖(a, b)‖ := norm_snd_le (a, b)
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **A curve and its push-off near a point.** If a curve has at a point a strict derivative which
is independent of the value of a field of vectors at this point, then near this point the distance
of `γ x` from `γ y + ε ν y` is at least a constant times `‖γ x - γ y‖ + |ε|`, for small `ε`. -/
theorem eventually_le_norm_sub_sub_smul {γ ν : ℝ → E} {s : ℝ} {v : E} (hγ : HasStrictDerivAt γ v s)
    (hν : ContinuousAt ν s) (h : LinearIndependent ℝ ![v, ν s]) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((s, s), 0),
      c * (‖γ q.1.1 - γ q.1.2‖ + |q.2|) ≤ ‖γ q.1.1 - γ q.1.2 - q.2 • ν q.1.2‖ := by
  obtain ⟨c, hc, hmain⟩ := exists_pos_forall_le_norm_smul_sub_smul h
  have hc2 : 0 < c / 2 := half_pos hc
  have hV : 0 < 1 + ‖v‖ + c / 2 := by positivity
  refine ⟨c / 2 / (1 + ‖v‖ + c / 2), by positivity, ?_⟩
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, s),
      ‖γ p.1 - γ p.2 - (p.1 - p.2) • v‖ ≤ c / 2 * ‖p.1 - p.2‖ := by
    have := (hasStrictDerivAt_iff_hasStrictFDerivAt.1 hγ).isLittleO.def hc2
    filter_upwards [this] with p hp
    simpa using hp
  have h2 : ∀ᶠ u in 𝓝 s, ‖ν u - ν s‖ ≤ c / 2 := by
    filter_upwards [hν.eventually (Metric.closedBall_mem_nhds (ν s) hc2)] with u hu
    rwa [← dist_eq_norm]
  have h3 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((s, s), 0), ‖ν q.1.2 - ν s‖ ≤ c / 2 :=
    ((continuous_snd.comp continuous_fst).tendsto ((s, s), (0 : ℝ))).eventually h2
  filter_upwards [(continuous_fst.tendsto ((s, s), (0 : ℝ))).eventually h1, h3] with q hq1 hq2
  set x := q.1.1
  set y := q.1.2
  set ε := q.2
  set Δ := γ x - γ y with hΔ
  have e1 : ‖Δ‖ ≤ (‖v‖ + c / 2) * |x - y| := by
    calc ‖Δ‖ = ‖(Δ - (x - y) • v) + (x - y) • v‖ := by rw [sub_add_cancel]
      _ ≤ ‖Δ - (x - y) • v‖ + ‖(x - y) • v‖ := norm_add_le _ _
      _ ≤ c / 2 * |x - y| + |x - y| * ‖v‖ := by
        refine add_le_add hq1 ?_
        rw [norm_smul, Real.norm_eq_abs]
      _ = _ := by ring
  have e2 : c / 2 * (|x - y| + |ε|) ≤ ‖Δ - ε • ν y‖ := by
    have h4 : ‖(x - y) • v - ε • ν s‖ ≤ ‖Δ - ε • ν y‖ + c / 2 * |x - y| + |ε| * (c / 2) := by
      have h5 : (x - y) • v - ε • ν s =
          (Δ - ε • ν y) - (Δ - (x - y) • v) + ε • (ν y - ν s) := by
        rw [smul_sub]
        abel
      rw [h5]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
      · exact add_le_add le_rfl hq1
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hq2 (abs_nonneg _)
    have h6 := hmain (x - y) ε
    linarith
  refine le_trans ?_ e2
  rw [div_mul_eq_mul_div, div_le_iff₀ hV]
  have h7 : ‖Δ‖ + |ε| ≤ (|x - y| + |ε|) * (1 + ‖v‖ + c / 2) := by
    have h8 : 0 ≤ |x - y| := abs_nonneg _
    have h9 : 0 ≤ |ε| * (‖v‖ + c / 2) := by positivity
    nlinarith
  calc c / 2 * (‖Δ‖ + |ε|) ≤ c / 2 * ((|x - y| + |ε|) * (1 + ‖v‖ + c / 2)) :=
        mul_le_mul_of_nonneg_left h7 hc2.le
    _ = _ := by ring

/-- **A curve and its push-off.** Let a family `γ` of points be injective and continuous on a
compact set `K` of parameters, and let `ν` be continuous on `K`. If near every parameter in `K` the
distance of `γ x` from `γ y + ε ν y` is at least a constant times `‖γ x - γ y‖ + |ε|`, for small
`ε`, then this holds with one constant on all of `K`, for all small `ε`. -/
theorem exists_forall_le_norm_sub_sub_smul {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {γ ν : X → E} (hγ : ContinuousOn γ K) (hν : ContinuousOn ν K)
    (hinj : InjOn γ K)
    (hloc : ∀ x ∈ K, ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : (X × X) × ℝ in 𝓝 ((x, x), 0),
      c * (‖γ q.1.1 - γ q.1.2‖ + |q.2|) ≤ ‖γ q.1.1 - γ q.1.2 - q.2 • ν q.1.2‖) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → ∀ x ∈ K, ∀ y ∈ K,
      c * (‖γ x - γ y‖ + |ε|) ≤ ‖γ x - γ y - ε • ν y‖ := by
  have key : ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → ∀ p ∈ K ×ˢ K,
      c * (‖γ p.1 - γ p.2‖ + |ε|) ≤ ‖γ p.1 - γ p.2 - ε • ν p.2‖ := by
    refine (hK.prod hK).induction_on (p := fun S => ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, |ε| < ε₀ → ∀ p ∈ S, c * (‖γ p.1 - γ p.2‖ + |ε|) ≤ ‖γ p.1 - γ p.2 - ε • ν p.2‖)
      ⟨1, one_pos, 1, one_pos, fun _ _ p hp => absurd hp (notMem_empty p)⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨c, hc, ε₀, hε₀, h⟩
      exact ⟨c, hc, ε₀, hε₀, fun ε hε p hp => h ε hε p (hS hp)⟩
    · rintro S S' ⟨c, hc, ε₀, hε₀, h⟩ ⟨c', hc', ε₀', hε₀', h'⟩
      refine ⟨min c c', lt_min hc hc', min ε₀ ε₀', lt_min hε₀ hε₀', fun ε hε p hp => ?_⟩
      have h0 : 0 ≤ ‖γ p.1 - γ p.2‖ + |ε| := by positivity
      rcases hp with hp | hp
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h0).trans
          (h ε (hε.trans_le (min_le_left _ _)) p hp)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h0).trans
          (h' ε (hε.trans_le (min_le_right _ _)) p hp)
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      suffices h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : (X × X) × ℝ in 𝓝[K ×ˢ K] (x, y) ×ˢ 𝓝 0,
          c * (‖γ q.1.1 - γ q.1.2‖ + |q.2|) ≤ ‖γ q.1.1 - γ q.1.2 - q.2 • ν q.1.2‖ by
        obtain ⟨c, hc, h⟩ := h
        obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
        obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hQ
        exact ⟨{p | P p}, hP, c, hc, ε₀, hε₀, fun ε hε p hp =>
          hPQ hp (hball (by rwa [dist_zero_right, Real.norm_eq_abs]))⟩
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨c, hc, h⟩ := hloc x hx
        refine ⟨c, hc, ?_⟩
        rw [nhds_prod_eq] at h
        exact h.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl)
      · have hne : 0 < ‖γ x - γ y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxy (hinj hx hy h))
        have t1 : Tendsto (fun p : X × X => γ p.1 - γ p.2) (𝓝[K ×ˢ K] (x, y)) (𝓝 (γ x - γ y)) := by
          have h1 : ContinuousOn (fun p : X × X => γ p.1 - γ p.2) (K ×ˢ K) :=
            (hγ.comp continuousOn_fst fun p hp => hp.1).sub
              (hγ.comp continuousOn_snd fun p hp => hp.2)
          exact h1 (x, y) ⟨hx, hy⟩
        have t2 : Tendsto (fun p : X × X => ν p.2) (𝓝[K ×ˢ K] (x, y)) (𝓝 (ν y)) := by
          have h1 : ContinuousOn (fun p : X × X => ν p.2) (K ×ˢ K) :=
            hν.comp continuousOn_snd fun p hp => hp.2
          exact h1 (x, y) ⟨hx, hy⟩
        have t3 : Tendsto (fun q : (X × X) × ℝ => ‖γ q.1.1 - γ q.1.2‖ + |q.2|)
            (𝓝[K ×ˢ K] (x, y) ×ˢ 𝓝 0) (𝓝 (‖γ x - γ y‖ + |(0 : ℝ)|)) :=
          (t1.comp tendsto_fst).norm.add (continuous_abs.continuousAt.tendsto.comp tendsto_snd)
        have t4 : Tendsto (fun q : (X × X) × ℝ => ‖γ q.1.1 - γ q.1.2 - q.2 • ν q.1.2‖)
            (𝓝[K ×ˢ K] (x, y) ×ˢ 𝓝 0) (𝓝 ‖γ x - γ y - (0 : ℝ) • ν y‖) :=
          ((t1.comp tendsto_fst).sub (tendsto_snd.smul (t2.comp tendsto_fst))).norm
        refine ⟨1 / 2, by norm_num, ?_⟩
        refine ((t3.const_mul (1 / 2)).eventually_lt t4 ?_).mono fun q hq => hq.le
        rw [abs_zero, add_zero, zero_smul, sub_zero]
        linarith
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := key
  exact ⟨c, hc, ε₀, hε₀, fun ε hε x hx y hy => h ε hε (x, y) ⟨hx, hy⟩⟩

end Kontsevich.PushOff

end
