/-
Knots on which the first coordinate is a Morse function, and caps around the parameter zero.
-/
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.OneBridge.Arcs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Knots with a Morse first coordinate

The bridge number of a knot may be computed with any direction of the height.  For connected sums
the convenient direction is the first coordinate, because the plane `x = 0` separates the two
summands of a sum position.  This file collects the tools used to move a knot while keeping track
of the maxima of its first coordinate.

## Main definitions and results

* `Knot.BridgeSum.IsCoordMorse K N`: the first coordinate has only non-degenerate critical points
  along the knot `K` and has a local maximum at exactly `N` points of `K`.
* `Knot.BridgeSum.IsCoordMorse.of_comp`: the property survives a change of parameter combined with
  a map of space that acts on the first coordinate by an increasing function.
* `Knot.BridgeSum.IsCoordMorse.of_isLocalMax_iff`: it survives a change of the knot that keeps the
  parameters of the maxima.
* `Knot.BridgeSum.exists_cap_of_eventually`: a periodic property that holds near the parameter `0`
  holds on a cap `cos t > a`.
* `Knot.BridgeSum.cap_injective`, `Knot.BridgeSum.cap_partner_lt`: a periodic function with
  positive derivative on a cap separates the points of the cap.
* `Knot.BridgeSum.exists_monotone_cutoff`: monotone smooth step functions.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

namespace BridgeSum

/-- The first coordinate is a Morse function with `N` maxima along the knot `K`: its critical
points are non-degenerate, and the points of `K` at which it has a local maximum are `N` in
number. -/
def IsCoordMorse (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (N : ℕ∞) : Prop :=
  (∀ t, deriv (fun s => K 0 s 0) t = 0 → deriv (deriv fun s => K 0 s 0) t ≠ 0) ∧
    {p | ∃ t, K 0 t = p ∧ IsLocalMax (fun s => K 0 s 0) t}.encard = N

/-! ### Compositions -/

section Comp

variable {x ψ f f' : ℝ → ℝ} {S : Set ℝ}

/-- The derivative of `f ∘ x ∘ ψ`. -/
theorem hasDerivAt_comp_comp (hx : Differentiable ℝ x) (hψ : Differentiable ℝ ψ)
    (hxS : ∀ t, x t ∈ S) (hf : ∀ m ∈ S, HasDerivAt f (f' m) m) (t : ℝ) :
    HasDerivAt (fun s => f (x (ψ s))) (f' (x (ψ t)) * (deriv x (ψ t) * deriv ψ t)) t := by
  have h1 : HasDerivAt (fun s => x (ψ s)) (deriv x (ψ t) * deriv ψ t) t :=
    (hx (ψ t)).hasDerivAt.comp t (hψ t).hasDerivAt
  exact (hf (x (ψ t)) (hxS (ψ t))).comp t h1

/-- The second derivative of `f ∘ x ∘ ψ` at a parameter that `ψ` maps to a critical point of
`x`. -/
theorem deriv_deriv_comp_comp (hx : ContDiff ℝ 2 x) (hψ : ContDiff ℝ 2 ψ)
    (hxS : ∀ t, x t ∈ S) (hf : ∀ m ∈ S, HasDerivAt f (f' m) m)
    (hf' : ∀ m ∈ S, DifferentiableAt ℝ f' m) {t : ℝ} (ht : deriv x (ψ t) = 0) :
    deriv (deriv fun s => f (x (ψ s))) t =
      f' (x (ψ t)) * deriv (deriv x) (ψ t) * deriv ψ t ^ 2 := by
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have e : deriv (fun s => f (x (ψ s))) = fun s => f' (x (ψ s)) * (deriv x (ψ s) * deriv ψ s) :=
    funext fun s => (hasDerivAt_comp_comp hxd hψd hxS hf s).deriv
  rw [e]
  have h1 : HasDerivAt (fun s => x (ψ s)) (deriv x (ψ t) * deriv ψ t) t :=
    (hxd (ψ t)).hasDerivAt.comp t (hψd t).hasDerivAt
  have hA : HasDerivAt (fun s => f' (x (ψ s)))
      (deriv f' (x (ψ t)) * (deriv x (ψ t) * deriv ψ t)) t :=
    (hf' (x (ψ t)) (hxS (ψ t))).hasDerivAt.comp t h1
  have hB : HasDerivAt (fun s => deriv x (ψ s)) (deriv (deriv x) (ψ t) * deriv ψ t) t :=
    (NondegenerateCritical.differentiable_deriv hx (ψ t)).hasDerivAt.comp t (hψd t).hasDerivAt
  have hC : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t :=
    (NondegenerateCritical.differentiable_deriv hψ t).hasDerivAt
  have hD := hA.fun_mul (hB.fun_mul hC)
  rw [hD.deriv, ht]
  ring

/-- Composition with an increasing function and an increasing change of parameter keeps the
critical points non-degenerate. -/
theorem nondegenerate_comp_comp (hx : ContDiff ℝ 2 x) (hψ : ContDiff ℝ 2 ψ)
    (hψ' : ∀ t, 0 < deriv ψ t) (hxS : ∀ t, x t ∈ S) (hf : ∀ m ∈ S, HasDerivAt f (f' m) m)
    (hfpos : ∀ m ∈ S, 0 < f' m) (hf' : ∀ m ∈ S, DifferentiableAt ℝ f' m)
    (hM : ∀ t, deriv x t = 0 → deriv (deriv x) t ≠ 0) (t : ℝ)
    (ht : deriv (fun s => f (x (ψ s))) t = 0) : deriv (deriv fun s => f (x (ψ s))) t ≠ 0 := by
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  rw [(hasDerivAt_comp_comp hxd hψd hxS hf t).deriv] at ht
  have h0 : deriv x (ψ t) = 0 := by
    rcases mul_eq_zero.1 ht with h | h
    · exact absurd h (hfpos _ (hxS _)).ne'
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (hψ' t).ne'
  rw [deriv_deriv_comp_comp hx hψ hxS hf hf' h0]
  exact mul_ne_zero (mul_ne_zero (hfpos _ (hxS _)).ne' (hM _ h0)) (pow_ne_zero 2 (hψ' t).ne')

/-- Composition with an increasing function and an increasing change of parameter keeps the
local maxima of a function with non-degenerate critical points. -/
theorem isLocalMax_comp_comp_iff (hx : ContDiff ℝ 2 x) (hψ : ContDiff ℝ 2 ψ)
    (hψ' : ∀ t, 0 < deriv ψ t) (hxS : ∀ t, x t ∈ S) (hf : ∀ m ∈ S, HasDerivAt f (f' m) m)
    (hfpos : ∀ m ∈ S, 0 < f' m) (hf' : ∀ m ∈ S, DifferentiableAt ℝ f' m)
    (hM : ∀ t, deriv x t = 0 → deriv (deriv x) t ≠ 0)
    (hc : ContDiff ℝ 2 fun s => f (x (ψ s))) (t : ℝ) :
    IsLocalMax (fun s => f (x (ψ s))) t ↔ IsLocalMax x (ψ t) := by
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  rw [NondegenerateCritical.isLocalMax_iff hc
      (nondegenerate_comp_comp hx hψ hψ' hxS hf hfpos hf' hM),
    NondegenerateCritical.isLocalMax_iff hx hM, (hasDerivAt_comp_comp hxd hψd hxS hf t).deriv]
  have hp := hfpos _ (hxS (ψ t))
  have hq := hψ' t
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : deriv x (ψ t) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hp.ne'
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hq.ne'
    refine ⟨h0, ?_⟩
    rw [deriv_deriv_comp_comp hx hψ hxS hf hf' h0] at h2
    by_contra hge
    rw [not_lt] at hge
    have : 0 ≤ f' (x (ψ t)) * deriv (deriv x) (ψ t) * deriv ψ t ^ 2 :=
      mul_nonneg (mul_nonneg hp.le hge) (sq_nonneg _)
    linarith
  · rintro ⟨h0, h2⟩
    refine ⟨by rw [h0]; ring, ?_⟩
    rw [deriv_deriv_comp_comp hx hψ hxS hf hf' h0]
    have h3 : f' (x (ψ t)) * deriv (deriv x) (ψ t) < 0 := mul_neg_of_pos_of_neg hp h2
    exact mul_neg_of_neg_of_pos h3 (pow_pos hq 2)

end Comp

/-- The first coordinate stays a Morse function with the same number of maxima when the knot is
reparametrised by an increasing change of parameter `ψ` and moved by a map `Φ` of space that is
injective on the knot and acts on the first coordinate by a function `f` with positive
derivative `f'`. -/
theorem IsCoordMorse.of_comp
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {N : ℕ∞}
    (h : IsCoordMorse K N) (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ψ f f' : ℝ → ℝ) (S : Set ℝ) (hψ : ContDiff ℝ 2 ψ) (hψ' : ∀ t, 0 < deriv ψ t)
    (hsurj : Function.Surjective ψ) (hxS : ∀ t, K 0 t 0 ∈ S)
    (hf : ∀ m ∈ S, HasDerivAt f (f' m) m) (hfpos : ∀ m ∈ S, 0 < f' m)
    (hf' : ∀ m ∈ S, DifferentiableAt ℝ f' m) (hΦ : Set.InjOn Φ (Set.range (K 0)))
    (hK' : ∀ t, K' 0 t = Φ (K 0 (ψ t))) (hx : ∀ t, K' 0 t 0 = f (K 0 (ψ t) 0)) :
    IsCoordMorse K' N := by
  obtain ⟨hM, hN⟩ := h
  have hxc : ContDiff ℝ 2 fun s => K 0 s 0 := (K.contDiff_coord 0 0).of_le (by norm_cast)
  have hx'c : ContDiff ℝ 2 fun s => K' 0 s 0 := (K'.contDiff_coord 0 0).of_le (by norm_cast)
  have e : (fun s => K' 0 s 0) = fun s => f ((fun r => K 0 r 0) (ψ s)) := funext hx
  have hiff : ∀ t, IsLocalMax (fun s => K' 0 s 0) t ↔ IsLocalMax (fun s => K 0 s 0) (ψ t) := by
    intro t
    rw [e]
    exact isLocalMax_comp_comp_iff hxc hψ hψ' hxS hf hfpos hf' hM (e ▸ hx'c) t
  refine ⟨fun t => ?_, ?_⟩
  · rw [e]
    exact nondegenerate_comp_comp hxc hψ hψ' hxS hf hfpos hf' hM t
  · rw [← hN]
    have himage : {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => K' 0 s 0) t} =
        Φ '' {p | ∃ t, K 0 t = p ∧ IsLocalMax (fun s => K 0 s 0) t} := by
      ext p
      constructor
      · rintro ⟨t, rfl, ht⟩
        exact ⟨K 0 (ψ t), ⟨ψ t, rfl, (hiff t).1 ht⟩, (hK' t).symm⟩
      · rintro ⟨q, ⟨s, rfl, hs⟩, rfl⟩
        obtain ⟨t, rfl⟩ := hsurj s
        exact ⟨t, hK' t, (hiff t).2 hs⟩
    rw [himage]
    refine Set.InjOn.encard_image (hΦ.mono ?_)
    rintro p ⟨t, rfl, -⟩
    exact Set.mem_range_self t

/-- The first coordinate stays a Morse function with the same number of maxima when the knot is
changed so that the critical points stay non-degenerate and the parameters of the maxima stay the
same. -/
theorem IsCoordMorse.of_isLocalMax_iff
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {N : ℕ∞}
    (h : IsCoordMorse K N)
    (hM : ∀ t, deriv (fun s => K' 0 s 0) t = 0 → deriv (deriv fun s => K' 0 s 0) t ≠ 0)
    (hiff : ∀ t, IsLocalMax (fun s => K' 0 s 0) t ↔ IsLocalMax (fun s => K 0 s 0) t) :
    IsCoordMorse K' N := by
  refine ⟨hM, ?_⟩
  rw [← h.2, K'.encard_setOf_isLocalMax_coord 0 0, K.encard_setOf_isLocalMax_coord 0 0]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, hiff]

/-! ### Caps -/

/-- A property of the parameter that is invariant under the shifts by multiples of `2π` and holds
near `0` holds at all parameters `t` with `cos t > a`, for some `a` in `[0, 1)`. -/
theorem exists_cap_of_eventually {P : ℝ → Prop}
    (hper : ∀ (t : ℝ) (k : ℤ), P t → P (t + k * (2 * Real.pi))) (h0 : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ t, a < Real.cos t → P t := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h0
  have hπ := Real.pi_pos
  have hd0 : 0 < min δ (Real.pi / 2) := lt_min hδ (by positivity)
  have hd1 : min δ (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
  refine ⟨Real.cos (min δ (Real.pi / 2)),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hd1⟩, ?_, fun t ht => ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : min δ (Real.pi / 2) ≤ Real.pi)
      hd0
    rwa [Real.cos_zero] at this
  · obtain ⟨t₀, ht₀, k, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul (-Real.pi) t
    rw [Real.cos_add_int_mul_two_pi] at ht
    have habs : |t₀| < min δ (Real.pi / 2) := by
      by_contra hge
      rw [not_lt] at hge
      have h1 : |t₀| ≤ Real.pi := abs_le.2 ⟨ht₀.1, by linarith [ht₀.2]⟩
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hd0.le h1 hge
      rw [Real.cos_abs] at h2
      linarith
    refine hper t₀ k (hP ?_)
    rw [Real.dist_eq, sub_zero]
    exact habs.trans_le (min_le_left _ _)

/-- A function with positive derivative on the cap `cos t > a` is strictly increasing along the
cap, read in the interval `(-π, π)`. -/
theorem cap_lt {y : ℝ → ℝ} (hy : Differentiable ℝ y) {a : ℝ}
    (hpos : ∀ t, a < Real.cos t → 0 < deriv y t) {s t : ℝ} (hs : -Real.pi ≤ s)
    (ht : t ≤ Real.pi) (hst : s < t) (hcs : a < Real.cos s) (hct : a < Real.cos t) :
    y s < y t := by
  have hmono : StrictMonoOn y (Icc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s t) hy.continuous.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    apply hpos
    have h1 : |r| ≤ max |s| |t| := by
      rcases le_total 0 r with h | h
      · rw [abs_of_nonneg h]
        exact (hr.2.le.trans (le_abs_self t)).trans (le_max_right _ _)
      · rw [abs_of_nonpos h]
        exact ((neg_le_neg hr.1.le).trans (neg_le_abs s)).trans (le_max_left _ _)
    have h2 : max |s| |t| ≤ Real.pi := by
      refine max_le (abs_le.2 ⟨hs, by linarith⟩) (abs_le.2 ⟨by linarith, ht⟩)
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg r) h2 h1
    rw [Real.cos_abs] at h3
    rcases max_cases |s| |t| with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, Real.cos_abs] at h3
      linarith
    · rw [h, Real.cos_abs] at h3
      linarith
  exact hmono (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst

/-- A periodic function with positive derivative on the cap `cos t > a` takes
different values at parameters of the cap that are not congruent modulo `2π`. -/
theorem cap_injective {y : ℝ → ℝ} (hy : Differentiable ℝ y)
    (hper : Function.Periodic y (2 * Real.pi)) {a : ℝ}
    (hpos : ∀ t, a < Real.cos t → 0 < deriv y t) {s t : ℝ} (hcs : a < Real.cos s)
    (hct : a < Real.cos t) (h : y s = y t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨s₀, hs₀, k, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul (-Real.pi) s
  obtain ⟨t₀, ht₀, l, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul (-Real.pi) t
  rw [Real.cos_add_int_mul_two_pi] at hcs hct
  rw [(hper.int_mul k) s₀, (hper.int_mul l) t₀] at h
  have hs₁ : s₀ ≤ Real.pi := by linarith [hs₀.2]
  have ht₁ : t₀ ≤ Real.pi := by linarith [ht₀.2]
  rcases lt_trichotomy s₀ t₀ with hlt | heq | hgt
  · exact absurd h (cap_lt hy hpos hs₀.1 ht₁ hlt hcs hct).ne
  · refine ⟨k - l, ?_⟩
    rw [heq]
    push_cast
    ring
  · exact absurd h (cap_lt hy hpos ht₀.1 hs₁ hgt hct hcs).ne'

/-- A periodic function with positive derivative on the cap `cos t > a` is larger at a parameter
`s` of the cap with `sin s > 0` than at the opposite parameter `-s`. -/
theorem cap_partner_lt {y : ℝ → ℝ} (hy : Differentiable ℝ y)
    (hper : Function.Periodic y (2 * Real.pi)) {a : ℝ}
    (hpos : ∀ t, a < Real.cos t → 0 < deriv y t) {s : ℝ} (hcs : a < Real.cos s)
    (hsin : 0 < Real.sin s) : y (-s) < y s := by
  obtain ⟨s₀, hs₀, k, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul (-Real.pi) s
  rw [Real.cos_add_int_mul_two_pi] at hcs
  rw [Real.sin_add_int_mul_two_pi] at hsin
  have hs₁ : s₀ ≤ Real.pi := by linarith [hs₀.2]
  have hs₂ : 0 < s₀ := by
    by_contra hle
    rw [not_lt] at hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hs₀.1
    linarith
  have e : -(s₀ + k * (2 * Real.pi)) = -s₀ + (-k : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, (hper.int_mul (-k)) (-s₀), (hper.int_mul k) s₀]
  exact cap_lt hy hpos (by linarith) hs₁ (by linarith) (by rwa [Real.cos_neg]) hcs

/-! ### Step functions -/

/-- For `a < b` there is a smooth monotone function with values in `[0, 1]` that vanishes on
`(-∞, a]` and is equal to `1` on `[b, ∞)`. -/
theorem exists_monotone_cutoff {a b : ℝ} (hab : a < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Monotone χ ∧ (∀ m, m ≤ a → χ m = 0) ∧
      (∀ m, b ≤ m → χ m = 1) ∧ (∀ m, 0 ≤ χ m) ∧ ∀ m, χ m ≤ 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun m => Real.smoothTransition ((m - a) / (b - a)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · intro m m' hmm'
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hba.le)
  · intro m hm
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  · intro m hm
    exact Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))
  · exact fun m => Real.smoothTransition.nonneg _
  · exact fun m => Real.smoothTransition.le_one _

/-- The derivative of a function with values in `[0, ∞)` vanishes where the function does. -/
theorem deriv_eq_zero_of_nonneg_of_eq_zero {χ : ℝ → ℝ} (h0 : ∀ m, 0 ≤ χ m) {m : ℝ}
    (hm : χ m = 0) : deriv χ m = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun m' => by rw [hm]; exact h0 m')

end BridgeSum

end Knot
