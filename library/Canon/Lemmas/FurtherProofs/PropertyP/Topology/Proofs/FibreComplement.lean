/-
The complement of a connected fibre that is crossed once by a closed curve is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree

/-!
# The complement of a fibre

A connected regular fibre of a map to the circle has two sides.  If the complement were not
connected, the map would be the exponential of a function, so its degree along each closed curve
would be zero.

## Main results

* `FurtherProofs.PropertyP.IsCollar.isPreconnected_ne_one_or_exists_exp`
* `FurtherProofs.PropertyP.isPreconnected_ne_one`
-/

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [ConnectedSpace N] {E : N → ℂ}

/-- **The complement of a fibre.** A connected fibre with a collar does not separate the manifold,
unless the map is the exponential of a function. -/
theorem IsCollar.isPreconnected_ne_one_or_exists_exp {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (hE : Continuous E) (hE1 : ∀ x, ‖E x‖ = 1) :
    IsPreconnected {x | E x ≠ 1} ∨
      ∃ β : N → ℝ, Continuous β ∧ ∀ x, E x = exp (2 * Real.pi * β x * I) := by
  refine or_iff_not_imp_right.2 fun hlog => ?_
  have hexp : ∀ x, exp (arg (E x) * I) = E x := fun x => by
    simpa [hE1 x] using norm_mul_exp_arg_mul_I (E x)
  have hnear : ∀ x, E x = 1 → ∀ᶠ y in 𝓝 x, |arg (E y)| < ρ := fun x hx =>
    ((continuousAt_arg (hx ▸ one_mem_slitPlane)).comp hE.continuousAt).abs.eventually
      (gt_mem_nhds (by simpa [hx] using hJ.pos))
  refine isPreconnected_of_forall_constant fun f hf => ?_
  have hside : ∀ T ⊆ Ioo (-ρ) ρ, (0 : ℝ) ∉ T → IsPreconnected T → ∀ s s' : S, ∀ t ∈ T, ∀ t' ∈ T,
      f (J (s, t)) = f (J (s', t')) := fun T hT h0 hp s s' t ht t' ht' => by
    have h := ((isPreconnected_univ (α := S)).prod hp).image J hJ.contMDiff.continuous.continuousOn
    refine h.constant (hf.mono ?_) ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
      ⟨(s', t'), ⟨mem_univ _, ht'⟩, rfl⟩
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ h1
    have h2 := hJ.arg_apply hρ.le s (hT ht)
    rw [h1, arg_one] at h2
    exact h0 (h2 ▸ ht)
  obtain ⟨s₀⟩ := ‹ConnectedSpace S›.toNonempty
  have hup : ∀ y, 0 < arg (E y) → arg (E y) < ρ → f y = f (J (s₀, ρ / 2)) := fun y h0 h1 => by
    obtain ⟨s, hs⟩ := hJ.exists_eq y (by rwa [abs_of_pos h0])
    rw [← hs]
    exact hside (Ioo 0 ρ) (Ioo_subset_Ioo_left (neg_nonpos.2 hJ.pos.le)) (fun h => h.1.false)
      isPreconnected_Ioo _ _ _ ⟨h0, h1⟩ _ ⟨half_pos hJ.pos, half_lt_self hJ.pos⟩
  have hlow : ∀ y, -ρ < arg (E y) → arg (E y) < 0 → f y = f (J (s₀, -(ρ / 2))) := fun y h0 h1 => by
    obtain ⟨s, hs⟩ := hJ.exists_eq y (abs_lt.2 ⟨h0, h1.trans hJ.pos⟩)
    rw [← hs]
    exact hside (Ioo (-ρ) 0) (Ioo_subset_Ioo_right hJ.pos.le) (fun h => h.2.false)
      isPreconnected_Ioo _ _ _ ⟨h0, h1⟩ _
      ⟨neg_lt_neg (half_lt_self hJ.pos), neg_lt_zero.2 (half_pos hJ.pos)⟩
  have hU : IsOpen {x | E x ≠ 1} := isOpen_ne_fun hE continuous_const
  have hone : ∀ y, arg (E y) = 0 → E y = 1 := fun y h => by
    rw [← hexp, h, ofReal_zero, zero_mul, exp_zero]
  by_cases hpm : f (J (s₀, ρ / 2)) = f (J (s₀, -(ρ / 2)))
  · -- the function extends over the fibre
    let g : N → Bool := fun x => if E x = 1 then f (J (s₀, ρ / 2)) else f x
    have hg : Continuous g := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : E x = 1
      · refine continuousAt_const.congr (f := fun _ => f (J (s₀, ρ / 2))) ?_
        filter_upwards [hnear x hx] with y hy
        rcases lt_trichotomy (arg (E y)) 0 with h | h | h
        · simp [g, hlow y (abs_lt.1 hy).1 h, hpm]
        · simp [g, hone y h]
        · simp [g, hup y h (abs_lt.1 hy).2]
      · refine (hf.continuousAt (hU.mem_nhds hx)).congr ?_
        filter_upwards [hU.mem_nhds hx] with y hy
        simp [g, show E y ≠ 1 from hy]
    intro x hx y hy
    have h := PreconnectedSpace.constant ‹ConnectedSpace N›.toPreconnectedSpace hg (x := x) (y := y)
    simpa [g, show E x ≠ 1 from hx, show E y ≠ 1 from hy] using h
  · -- the map has a logarithm
    let k : N → ℝ := fun x => if f x = f (J (s₀, -(ρ / 2))) then 1 else 0
    let β : N → ℝ := fun x => if E x = 1 then 0 else (arg (-E x) + Real.pi) / (2 * Real.pi) - k x
    have hβ : Continuous β := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : E x = 1
      · refine ContinuousAt.congr (f := fun y => arg (E y) / (2 * Real.pi))
          (((continuousAt_arg (hx ▸ one_mem_slitPlane)).comp
            hE.continuousAt).div_const _) ?_
        filter_upwards [hnear x hx] with y hy
        obtain ⟨h2, h3⟩ := abs_lt.1 hy
        have him : (E y).im = Real.sin (arg (E y)) := by rw [← exp_ofReal_mul_I_im, hexp]
        rcases lt_trichotomy (arg (E y)) 0 with h | h | h
        · have h1 : E y ≠ 1 := fun h1 => h.ne (by rw [h1, arg_one])
          have h4 : (E y).im < 0 := him ▸ Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
          rw [show β y = _ from if_neg h1, show k y = 1 from if_pos (hlow y h2 h),
            arg_neg_eq_arg_add_pi_of_im_neg h4]
          field_simp
          ring
        · rw [h, zero_div]
          exact (if_pos (hone y h)).symm
        · have h1 : E y ≠ 1 := fun h1 => h.ne' (by rw [h1, arg_one])
          have h4 : 0 < (E y).im := him ▸ Real.sin_pos_of_pos_of_lt_pi h (by linarith)
          rw [show β y = _ from if_neg h1, show k y = 0 from if_neg (hup y h h3 ▸ hpm),
            arg_neg_eq_arg_sub_pi_of_im_pos h4]
          simp
      · have h1 : ContinuousAt k x :=
          (continuous_of_discreteTopology (f := fun b : Bool =>
            if b = f (J (s₀, -(ρ / 2))) then (1 : ℝ) else 0)).continuousAt.comp
              (hf.continuousAt (hU.mem_nhds hx))
        have h2 : ContinuousAt (fun y => arg (-E y)) x :=
          (continuousAt_arg (neg_mem_slitPlane (hE1 x) hx)).comp (f := fun y => -E y)
            hE.continuousAt.neg
        refine (((h2.add_const Real.pi).div_const (2 * Real.pi)).sub h1).congr ?_
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (if_neg hy).symm
    refine (hlog ⟨β, hβ, fun x => ?_⟩).elim
    by_cases hx : E x = 1
    · simp [β, hx]
    · have h1 : exp (arg (-E x) * I) = -E x := by
        simpa [hE1] using norm_mul_exp_arg_mul_I (-E x)
      have h2 : exp (2 * Real.pi * k x * I) = 1 := by
        by_cases h : f x = f (J (s₀, -(ρ / 2))) <;> simp [k, h, exp_two_pi_mul_I]
      have h3 : 2 * Real.pi * β x * I =
          arg (-E x) * I + Real.pi * I - 2 * Real.pi * k x * I := by
        rw [show β x = _ from if_neg hx]
        push_cast
        field_simp
      simp only [h3, Complex.exp_sub, Complex.exp_add, h1, h2, exp_pi_mul_I]
      simp

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
  (hreg : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hcon : IsConnected {x | E x = 1})

include hE hE1 hreg hcon

/-- A connected regular fibre does not separate the manifold, unless the map is the exponential of a
function. -/
theorem isPreconnected_ne_one_or_exists_exp : IsPreconnected {x | E x ≠ 1} ∨
    ∃ β : N → ℝ, Continuous β ∧ ∀ x, E x = exp (2 * Real.pi * β x * I) := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE hE1 hreg hcon
  exact hJ.isPreconnected_ne_one_or_exists_exp hρ hE.continuous hE1

/-- A connected regular fibre does not separate the manifold if the map has degree one along some
closed curve. -/
theorem isPreconnected_ne_one {c : ℝ → N} (hc : IsClosedCurve univ c) (hd : HasDegree E c 1) :
    IsPreconnected {x | E x ≠ 1} :=
  (isPreconnected_ne_one_or_exists_exp hE hE1 hreg hcon).resolve_right fun ⟨β, hβ, h⟩ =>
    one_ne_zero (hd.unique ⟨fun t => β (c t), hβ.comp hc.continuous,
      fun t => by simp [hc.periodic t], fun t => h _⟩)

end FurtherProofs.PropertyP
