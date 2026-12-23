/-
Free ends of ribbons: changes near them, and their place along a deformation.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Perturb
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The free ends of ribbons

Near a free end a ribbon of a diagram over a surface can run through its points over the surface
at another pace than through its heights. If its heights still change monotonically there and it
stays near the point of the face, the result is a diagram.

Along a deformation of ribbon diagrams over a surface a free end stays at its point of the
bottom or top, with its framing. The parameters near the end at which the ribbon is nearly
vertical and away from the rest of the diagram can be chosen once for all times.

## Main statements

* `FurtherNotions.SurfaceDeformation.exists_pace`: the identity of the line is joined to a smooth
  function that is constant near a given point, with a bound of the derivatives that does not
  depend on the size of the neighbourhood.
* `FurtherNotions.SurfaceDeformation.exists_even_height`: a smooth family of functions with a common
  value and steep enough at a point can be made affine near this point, and remains as steep.
* `FurtherNotions.SurfaceDeformation.exists_data_eq_bent`: a diagram changed near a free end.
* `FurtherNotions.SurfaceDeformation.exists_verticalEnd_of_family`: a free end does not move.
* `FurtherNotions.SurfaceDeformation.exists_slope_of_family`: the heights change steadily near it.
* `FurtherNotions.SurfaceDeformation.eventually_linearIndependent_end`: there the framing stays
  independent when the velocity along the surface is changed by a bounded factor.
* `FurtherNotions.SurfaceDeformation.exists_end_neighbourhood`: a neighbourhood of the end point meets
  the diagrams only near this end.
-/

open FurtherNotions
open Set CategoryTheory MonoidalCategory Function Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceDeformation

/-! ### Paces and heights near one parameter -/

/-- A smooth function that is `1` near zero and falls to `0` in both directions. -/
theorem exists_plateau : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
    (∀ y, |y| ≤ 1 → χ y = 1) ∧ (∀ y, 2 ≤ |y| → χ y = 0) ∧
    ∃ L : ℝ, ∀ y, y * deriv χ y ∈ Icc (-L) 0 := by
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (2 - y ^ 2) with hχ
  have hsm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hzero (y : ℝ) (hy : 2 ≤ |y|) : χ y = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y])
  have hneg (y : ℝ) : y * deriv χ y ≤ 0 := by
    have hd : HasDerivAt χ (deriv Real.smoothTransition (2 - y ^ 2) * (0 - 2 * y)) y := by
      have h1 : HasDerivAt (fun y : ℝ => 2 - y ^ 2) (0 - 2 * y) y := by
        refine (hasDerivAt_const y (2 : ℝ)).sub ?_
        simpa using hasDerivAt_pow 2 y
      have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - y ^ 2))
          (2 - y ^ 2) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      exact h2.comp y h1
    rw [hd.deriv]
    have h3 : 0 ≤ deriv Real.smoothTransition (2 - y ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith [mul_nonneg h3 (sq_nonneg y)]
  refine ⟨χ, hsm, fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hy => Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs y, abs_nonneg y]),
    hzero, ?_⟩
  have hcont : Continuous fun y => y * deriv χ y :=
    continuous_id.mul (hsm.continuous_deriv (by simp))
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max L 0, fun y => ⟨?_, hneg y⟩⟩
  by_cases hy : |y| ≤ 2
  · have := hL y (abs_le.1 hy)
    rw [Real.norm_eq_abs, abs_le] at this
    linarith [this.1, le_max_left L 0]
  · have hy' : 2 < |y| := not_le.1 hy
    have h0 : χ =ᶠ[𝓝 y] fun _ => 0 :=
      (continuous_abs.tendsto y |>.eventually (lt_mem_nhds hy')).mono fun x hx => hzero x hx.le
    rw [h0.deriv_eq, deriv_const, mul_zero]
    exact neg_nonpos.2 (le_max_right L 0)

/-- The identity of the line is joined to a smooth function that is constant near a given point,
through functions that only approach this point and change nothing farther away; the bound `L`
of their derivatives does not depend on the size of the neighbourhood. -/
theorem exists_pace : ∃ L : ℝ, ∀ a w : ℝ, 0 < w → ∃ l : ℝ × ℝ → ℝ, ContDiff ℝ ∞ l ∧
    (∀ s, l (0, s) = s) ∧ (∀ s, |s - a| ≤ w → l (1, s) = a) ∧
    (∀ u s, 2 * w ≤ |s - a| → l (u, s) = s) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, l (u, s) ∈ uIcc a s ∧ |deriv (fun y => l (u, y)) s| ≤ L := by
  obtain ⟨χ, hχ, h01, h1, h0, L, hL⟩ := exists_plateau
  refine ⟨1 + L, fun a w hw => ⟨fun p => p.2 - p.1 * ((p.2 - a) * χ ((p.2 - a) / w)), ?_,
    fun s => by simp, fun s hs => ?_, fun u s hs => ?_, fun u hu s => ⟨?_, ?_⟩⟩⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - a := contDiff_snd.sub contDiff_const
    exact contDiff_snd.sub (contDiff_fst.mul (h2.mul (hχ.comp (h2.div_const w))))
  · have : |(s - a) / w| ≤ 1 := by rwa [abs_div, abs_of_pos hw, div_le_one hw]
    simp [h1 _ this]
  · have : 2 ≤ |(s - a) / w| := by rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw]
    simp [h0 _ this]
  · have h2 := h01 ((s - a) / w)
    set c := u * χ ((s - a) / w) with hc
    have hc0 : 0 ≤ c := mul_nonneg hu.1 h2.1
    have hc1 : c ≤ 1 := mul_le_one₀ hu.2 h2.1 h2.2
    have e : s - u * ((s - a) * χ ((s - a) / w)) = (1 - c) • s + c • a := by
      simp only [hc, smul_eq_mul]
      ring
    show s - u * ((s - a) * χ ((s - a) / w)) ∈ uIcc a s
    rw [e, uIcc_comm]
    exact (convex_uIcc s a) left_mem_uIcc right_mem_uIcc (by linarith) hc0 (by ring)
  · set y := (s - a) / w with hy
    have hd : HasDerivAt (fun y => y - u * ((y - a) * χ ((y - a) / w)))
        (1 - u * (1 * χ y + (s - a) * (deriv χ y * (1 / w)))) s := by
      have h2 : HasDerivAt (fun y => y - a) 1 s := (hasDerivAt_id s).sub_const a
      have h3 : HasDerivAt χ (deriv χ y) ((s - a) / w) :=
        (hχ.differentiable (by simp) _).hasDerivAt
      exact (hasDerivAt_id s).sub ((h2.mul (h3.comp s (h2.div_const w))).const_mul u)
    show |deriv (fun y => y - u * ((y - a) * χ ((y - a) / w))) s| ≤ 1 + L
    rw [hd.deriv]
    have e : (s - a) * (deriv χ y * (1 / w)) = y * deriv χ y := by
      rw [hy]
      field_simp
    rw [e, one_mul]
    obtain ⟨h4, h5⟩ := hL y
    obtain ⟨h6, h7⟩ := h01 y
    have h8 : 0 ≤ u * (-(y * deriv χ y)) := mul_nonneg hu.1 (by linarith)
    have h9 : u * (-(y * deriv χ y)) ≤ L := by nlinarith [hu.2, hu.1]
    have h10 : 0 ≤ u * χ y := mul_nonneg hu.1 h6
    have h11 : u * χ y ≤ 1 := mul_le_one₀ hu.2 h6 h7
    rw [abs_le]
    constructor <;> nlinarith

/-- A smooth family of functions `z t` with the common value `v` at `a`, which for the times in
`T` rise near `a` at least as fast as the affine function with value `v` and slope `m ≠ 0`, or
fall as fast when `m < 0`, can be changed near `a` into this affine function. The new functions
have values between `v` and those of `z` and change as fast. -/
theorem exists_even_height {z : ℝ × ℝ → ℝ} (hz : ContDiff ℝ ∞ z) {a v m w w₀ : ℝ} (hm : m ≠ 0)
    (hw : 0 < w) {T : Set ℝ} (hv : ∀ t ∈ T, z (t, a) = v)
    (hz' : ∀ t ∈ T, ∀ s, |s - a| ≤ w₀ → m ^ 2 ≤ m * deriv (fun y => z (t, y)) s) :
    ∃ ζ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ t s, |s - a| ≤ w → ζ (t, s) = v + m * (s - a)) ∧
      (∀ t s, 2 * w ≤ |s - a| → ζ (t, s) = z (t, s)) ∧
      ∀ t ∈ T, ∀ s, |s - a| ≤ w₀ → ζ (t, s) ∈ uIcc v (z (t, s)) ∧
        m ^ 2 ≤ m * deriv (fun y => ζ (t, y)) s := by
  obtain ⟨χ, hχ, h01, h1, h0, L, hL⟩ := exists_plateau
  refine ⟨fun p => z p + χ ((p.2 - a) / w) * (v + m * (p.2 - a) - z p), ?_, fun t s hs => ?_,
    fun t s hs => ?_, fun t ht s hs => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - a := contDiff_snd.sub contDiff_const
    exact hz.add ((hχ.comp (h2.div_const w)).mul
      ((contDiff_const.add (contDiff_const.mul h2)).sub hz))
  · have : |(s - a) / w| ≤ 1 := by rwa [abs_div, abs_of_pos hw, div_le_one hw]
    simp [h1 _ this]
  · have : 2 ≤ |(s - a) / w| := by rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw]
    simp [h0 _ this]
  · -- the excess of the function over the affine one, in the direction of the latter
    set F : ℝ → ℝ := fun y => m * (z (t, y) - v) - m ^ 2 * (y - a) with hF
    have hzd (y : ℝ) : HasDerivAt (fun y => z (t, y)) (deriv (fun y => z (t, y)) y) y :=
      ((hz.comp (contDiff_prodMk_right t)).differentiable (by simp) y).hasDerivAt
    have hFd (y : ℝ) : HasDerivAt F (m * deriv (fun y => z (t, y)) y - m ^ 2 * 1) y :=
      (((hzd y).sub_const v).const_mul m).sub (((hasDerivAt_id y).sub_const a).const_mul _)
    have hw₀ : 0 ≤ w₀ := (abs_nonneg _).trans hs
    have hmono : MonotoneOn F (Icc (a - w₀) (a + w₀)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y _ => (hFd y).continuousAt.continuousWithinAt)
        (fun y _ => (hFd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hFd y).deriv]
      have hy' := interior_subset hy
      linarith [hz' t ht y (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)]
    have hFa : F a = 0 := by simp [hF, hv t ht]
    have hsI : s ∈ Icc (a - w₀) (a + w₀) := by
      have := abs_le.1 hs
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have haI : a ∈ Icc (a - w₀) (a + w₀) := ⟨by linarith, by linarith⟩
    have hFs : 0 ≤ (s - a) * F s := by
      rcases le_total a s with h | h
      · exact mul_nonneg (by linarith) (hFa ▸ hmono haI hsI h)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hFa ▸ hmono hsI haI h)
    set y := (s - a) / w with hy
    obtain ⟨h2, h3⟩ := h01 y
    have hm2 : 0 < m ^ 2 := by positivity
    set P := z (t, s) - v with hP
    set q := m * (s - a) with hq
    have hqP : q ^ 2 ≤ q * P := by
      have e : (s - a) * F s = q * P - q ^ 2 := by
        simp only [hF, hq, hP]
        ring
      linarith
    show z (t, s) + χ y * (v + q - z (t, s)) ∈ uIcc v (z (t, s)) ∧
      m ^ 2 ≤ m * deriv (fun y => z (t, y) + χ ((y - a) / w) * (v + m * (y - a) - z (t, y))) s
    have eζ : z (t, s) + χ y * (v + q - z (t, s)) = v + ((1 - χ y) * P + χ y * q) := by
      simp only [hP]
      ring
    refine ⟨?_, ?_⟩
    · have hz2 : z (t, s) = v + P := by simp [hP]
      rw [eζ, hz2, mem_uIcc]
      rcases lt_trichotomy q 0 with h | h | h
      · have : P ≤ q := by nlinarith
        exact Or.inr ⟨by nlinarith, by nlinarith⟩
      · have hsa : s = a := by
          rcases mul_eq_zero.1 h with h | h
          exacts [absurd h hm, sub_eq_zero.1 h]
        have : P = 0 := by rw [hP, hsa, hv t ht, sub_self]
        simp [this, h]
      · have : q ≤ P := by nlinarith
        exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · have hχd : HasDerivAt (fun y => χ ((y - a) / w)) (deriv χ y * (1 / w)) s :=
        HasDerivAt.comp s (hχ.differentiable (by simp) _).hasDerivAt
          (((hasDerivAt_id s).sub_const a).div_const w)
      have hd := (hzd s).add (hχd.mul (((((hasDerivAt_id s).sub_const a).const_mul m).const_add
        v).sub (hzd s)))
      have hd' : deriv (fun y => z (t, y) + χ ((y - a) / w) * (v + m * (y - a) - z (t, y))) s =
        deriv (fun y => z (t, y)) s + (deriv χ y * (1 / w) * (v + q - z (t, s)) +
          χ y * (m * 1 - deriv (fun y => z (t, y)) s)) := hd.deriv
      rw [hd']
      have h4 := hz' t ht s hs
      have h5 : 0 ≤ -(deriv χ y * (1 / w)) * F s := by
        rcases eq_or_ne y 0 with h | h
        · have hsa : s = a := by
            rcases div_eq_zero_iff.1 h with h | h
            exacts [sub_eq_zero.1 h, absurd h hw.ne']
          rw [hsa, hFa, mul_zero]
        · have h6 := (hL y).2
          have h7 : s - a = w * y := by rw [hy]; field_simp
          rw [h7] at hFs
          have h8 : 0 ≤ y * F s := by
            by_contra h'
            nlinarith [mul_pos hw (neg_pos.2 (not_le.1 h'))]
          have h9 : 0 ≤ -(y * deriv χ y) * (y * F s) := mul_nonneg (by linarith) h8
          have h10 : 0 < y ^ 2 := by positivity
          have h11 : 0 ≤ -(deriv χ y) * F s := by
            by_contra h'
            nlinarith [mul_pos h10 (neg_pos.2 (not_le.1 h'))]
          have h12 : 0 ≤ 1 / w * (-(deriv χ y) * F s) := mul_nonneg (by positivity) h11
          linarith [show 1 / w * (-(deriv χ y) * F s) = -(deriv χ y * (1 / w)) * F s by ring]
      have e : m * (deriv (fun y => z (t, y)) s + (deriv χ y * (1 / w) * (v + q - z (t, s)) +
          χ y * (m * 1 - deriv (fun y => z (t, y)) s))) =
          (1 - χ y) * (m * deriv (fun y => z (t, y)) s) + χ y * m ^ 2 +
            -(deriv χ y * (1 / w)) * F s := by
        simp only [hF, hq]
        ring
      rw [e]
      nlinarith

/-! ### A ribbon changed near a free end -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- Whether a curve is attached to a square depends only on the curve near its end. -/
theorem isSurfaceLegAt_congr {γ γ' : ℝ → M × ℝ} {ν ν' : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → M × ℝ}
    {e top : Bool} {x : ℝ} (h : IsSurfaceLegAt γ ν κ e top x) (hγ : γ' =ᶠ[𝓝 (level e)] γ)
    (hν : ν' (level e) = ν (level e)) : IsSurfaceLegAt γ' ν' κ e top x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hγ.eq_of_nhds.trans h1, ?_, hν ▸ h3⟩
  rw [spaceDeriv_congr hγ]
  exact h2

/-- Whether a curve ends vertically depends only on the curve near its end. -/
theorem isSurfaceVerticalEnd_congr {γ γ' : ℝ → M × ℝ} {ν ν' : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (h : IsSurfaceVerticalEnd γ ν e top ξ)
    (hγ : γ' =ᶠ[𝓝 (level e)] γ) (hν : ν' =ᶠ[𝓝 (level e)] ν) :
    IsSurfaceVerticalEnd γ' ν' e top ξ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hγ.eq_of_nhds.trans h1, hν.eq_of_nhds.trans h2, ?_⟩
  filter_upwards [h3, hγ.filter_mono nhdsWithin_le_nhds, hν.filter_mono nhdsWithin_le_nhds]
    with s hs hs1 hs2
  rw [hs1, hs2, hν.eq_of_nhds]
  exact hs

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **A ribbon changed near a free end.** Let the ribbon `r₀` of the diagram `S` have a free end
`e₀`, and run through its points over the surface at the pace `l` and through the heights `z`,
both unchanged at the distance `w₁` from the end. If there the heights are distinct, the ribbon
keeps its framing independent and stays in a set `N` that meets `S` near the end only, the
result is a diagram. -/
theorem exists_data_eq_bent (S : SurfaceDiagram U A B) {r₀ : Fin S.graph.ribbons} {e₀ : Bool}
    (hfree : S.graph.IsFree (r₀, e₀)) {l z : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hz : ContDiff ℝ ∞ z)
    {w₁ w₀ : ℝ} (hw : w₁ < w₀) (hw₀ : w₀ < 1) {N : Set (M × ℝ)}
    (hN : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ N → r = r₀ ∧ |s - level e₀| < w₀)
    (hNc : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ N)
    (hle : l (level e₀) = level e₀) (hze : z (level e₀) = (S.strand r₀ (level e₀)).2)
    (hl₁ : ∀ s, w₁ ≤ |s - level e₀| → l s = s)
    (hz₁ : ∀ s, w₁ ≤ |s - level e₀| → z s = (S.strand r₀ s).2)
    (hl₂ : ∀ s ∈ Icc (0 : ℝ) 1, l s ∈ Icc (0 : ℝ) 1)
    (hinj : InjOn z {s | s ∈ Icc (0 : ℝ) 1 ∧ |s - level e₀| < w₀})
    (hzN : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e₀| ≤ w₁ → ((S.strand r₀ (l s)).1, z s) ∈ N)
    (hzI : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e₀| ≤ w₁ → s ≠ level e₀ → z s ∈ Ioo (0 : ℝ) 1)
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e₀| ≤ w₁ → LinearIndependent ℝ
      ![spaceDeriv (fun s => ((S.strand r₀ (l s)).1, z s)) s 1, S.framing r₀ (l s)]) :
    ∃ S' : SurfaceDiagram U A B, S'.data = ⟨S.graph, S.colouring,
      update S.strand r₀ fun s => ((S.strand r₀ (l s)).1, z s),
      update S.framing r₀ fun s => S.framing r₀ (l s), S.plaque⟩ := by
  set γ : Fin S.graph.ribbons → ℝ → M × ℝ :=
    update S.strand r₀ fun s => ((S.strand r₀ (l s)).1, z s) with hγ
  set ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ :=
    update S.framing r₀ fun s => S.framing r₀ (l s) with hν
  have hγ₀ : γ r₀ = fun s => ((S.strand r₀ (l s)).1, z s) := update_self _ _ _
  have hν₀ : ν r₀ = fun s => S.framing r₀ (l s) := update_self _ _ _
  have hγ₁ (r) (hr : r ≠ r₀) : γ r = S.strand r := update_of_ne hr _ _
  have hν₁ (r) (hr : r ≠ r₀) : ν r = S.framing r := update_of_ne hr _ _
  -- away from the end nothing has changed
  have hold (r) (s : ℝ) (h : r = r₀ → w₁ ≤ |s - level e₀|) :
      γ r s = S.strand r s ∧ ν r s = S.framing r s := by
    by_cases hr : r = r₀
    · subst hr
      rw [hγ₀, hν₀]
      simp only [hl₁ s (h rfl), hz₁ s (h rfl), and_self]
    · rw [hγ₁ r hr, hν₁ r hr]
      exact ⟨rfl, rfl⟩
  have hgerm (r) (s : ℝ) (h : r = r₀ → w₁ < |s - level e₀|) :
      γ r =ᶠ[𝓝 s] S.strand r ∧ ν r =ᶠ[𝓝 s] S.framing r := by
    have hev : ∀ᶠ y in 𝓝 s, r = r₀ → w₁ ≤ |y - level e₀| := by
      by_cases hr : r = r₀
      · exact (((continuous_abs.comp (continuous_sub_right (level e₀))).tendsto s).eventually
          (lt_mem_nhds (h hr))).mono fun y hy _ => (show w₁ < |y - level e₀| from hy).le
      · exact Filter.Eventually.of_forall fun y hy => absurd hy hr
    exact ⟨hev.mono fun y hy => (hold r y hy).1, hev.mono fun y hy => (hold r y hy).2⟩
  have hw₁1 : w₁ < 1 := hw.trans hw₀
  have hend (e : Bool) (he : e ≠ e₀) : w₁ < |level e - level e₀| := by
    have : |level e - level e₀| = 1 := by
      cases e <;> cases e₀ <;> simp [level] at he ⊢
    rwa [this]
  have hends (b : Fin S.graph.ribbons × Bool) (hb : b ≠ (r₀, e₀)) :
      γ b.1 =ᶠ[𝓝 (level b.2)] S.strand b.1 ∧ ν b.1 =ᶠ[𝓝 (level b.2)] S.framing b.1 :=
    hgerm b.1 _ fun hr => hend b.2 fun he => hb (Prod.ext hr he)
  have hlevel (b : Fin S.graph.ribbons × Bool) :
      γ b.1 (level b.2) = S.strand b.1 (level b.2) := by
    by_cases hb : b = (r₀, e₀)
    · subst hb
      simp only [hγ₀, hle, hze]
    · exact (hends b hb).1.eq_of_nhds
  refine ⟨{ graph := S.graph
            colouring := S.colouring
            strand := γ
            framing := ν
            plaque := S.plaque
            boundary_covered := ?_
            plaque_upward := S.plaque_upward
            strand_contMDiff := ?_
            framing_contMDiff := ?_
            plaque_contMDiff := S.plaque_contMDiff
            framing_independent := ?_
            plaque_immersion := S.plaque_immersion
            annular_periodic := ?_
            strand_injective := ?_
            plaque_injective := S.plaque_injective
            strand_plaque := ?_
            legs_attached := ?_
            strand_mem := ?_
            plaque_mem := S.plaque_mem
            free_end := ?_ }, rfl⟩
  · intro top a ha
    obtain ⟨b, hb, h⟩ := S.boundary_covered top a ha
    exact ⟨b, hb, (hlevel b).trans h⟩
  · intro r
    by_cases hr : r = r₀
    · subst hr
      rw [hγ₀]
      exact ⟨(S.strand_contMDiff r).1.comp hl.contMDiff, hz⟩
    · rw [hγ₁ r hr]
      exact S.strand_contMDiff r
  · intro r
    by_cases hr : r = r₀
    · subst hr
      rw [hγ₀, hν₀]
      exact ⟨(S.framing_contMDiff r).1.comp hl.contMDiff, (S.framing_contMDiff r).2.comp hl⟩
    · rw [hγ₁ r hr, hν₁ r hr]
      exact S.framing_contMDiff r
  · intro r s hs
    by_cases h : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h⟩ := h
      rw [hγ₀, hν₀]
      exact hind s hs h
    · obtain ⟨h1, h2⟩ := hgerm r s fun hr => not_le.1 fun h' => h ⟨hr, h'⟩
      rw [spaceDeriv_congr h1, h2.eq_of_nhds]
      exact S.framing_independent r s hs
  · intro r hr
    have hne : r ≠ r₀ := by
      rintro rfl
      exact absurd hfree.1 (by simp [hr])
    rw [hγ₁ r hne, hν₁ r hne]
    exact S.annular_periodic r hr
  · -- distinct parameters give distinct points
    have key (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hsw : |s - level e₀| ≤ w₁) (r') (s' : ℝ)
        (hs' : s' ∈ Icc (0 : ℝ) 1) (h : γ r₀ s = γ r' s') : r₀ = r' ∧ s = s' := by
      have hmem : γ r' s' ∈ N := by
        rw [← h, hγ₀]
        exact hzN s hs hsw
      have hr : r' = r₀ ∧ |s' - level e₀| < w₀ := by
        by_cases h' : r' = r₀ ∧ |s' - level e₀| ≤ w₁
        · exact ⟨h'.1, h'.2.trans_lt hw⟩
        · refine hN r' s' hs' ?_
          rwa [← (hold r' s' fun hr => (not_le.1 fun h'' => h' ⟨hr, h''⟩).le).1]
      obtain ⟨rfl, hw'⟩ := hr
      refine ⟨rfl, hinj ⟨hs, hsw.trans_lt hw⟩ ⟨hs', hw'⟩ ?_⟩
      rw [hγ₀] at h
      exact (congrArg Prod.snd h :)
    intro r r' s s' hs hs' h
    by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      obtain ⟨h2, h3⟩ := key s hs h1 r' s' hs' h
      exact ⟨h2, Or.inl h3⟩
    by_cases h2 : r' = r₀ ∧ |s' - level e₀| ≤ w₁
    · obtain ⟨rfl, h2⟩ := h2
      obtain ⟨h3, h4⟩ := key s' hs' h2 r s hs h.symm
      exact ⟨h3.symm, Or.inl h4.symm⟩
    rw [(hold r s fun hr => (not_le.1 fun h' => h1 ⟨hr, h'⟩).le).1,
      (hold r' s' fun hr => (not_le.1 fun h' => h2 ⟨hr, h'⟩).le).1] at h
    exact S.strand_injective r r' s s' hs hs' h
  · intro r c s q hs hq h
    by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      refine absurd ?_ (hNc c q hq)
      rw [← h, hγ₀]
      exact hzN s hs h1
    · rw [(hold r s fun hr => (not_le.1 fun h' => h1 ⟨hr, h'⟩).le).1] at h
      exact S.strand_plaque r c s q hs hq h
  · intro c top
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    obtain ⟨h4, h5⟩ := hends b fun hb => hfree.2 c top (hb ▸ (List.of_mem_zip hbx).1)
    exact isSurfaceLegAt_congr (h3.2 hbx) h4 h5.eq_of_nhds
  · intro r s hs h
    by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      rw [hγ₀]
      exact ⟨S.strand_fst_mem r (hl₂ s hs), hzI s hs h1 (h e₀ hfree)⟩
    · rw [(hold r s fun hr => (not_le.1 fun h' => h1 ⟨hr, h'⟩).le).1]
      exact S.strand_mem r s hs h
  · intro b hb
    obtain ⟨top, a, ha, h1, h2, h3⟩ := S.free_end b hb
    refine ⟨top, a, ha, h1, h2, ?_⟩
    by_cases hb' : b = (r₀, e₀)
    · subst hb'
      obtain ⟨h4, h5, h6⟩ := h3
      refine ⟨(hlevel (r₀, e₀)).trans h4, ?_, ?_⟩
      · simp only [hν₀, hle, h5]
      · have hlt : Filter.Tendsto l (𝓝[Icc 0 1] level e₀) (𝓝[Icc 0 1] level e₀) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hl₂⟩
          have := hl.continuous.tendsto (level e₀)
          rw [hle] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine (hlt.eventually h6).mono fun s hs => ?_
        simp only [hγ₀, hν₀, hle]
        exact hs
    · obtain ⟨h4, h5⟩ := hends b hb'
      exact isSurfaceVerticalEnd_congr h3 h4 h5

end

/-! ### A free end along a deformation -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {Γ : RibbonGraphB} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- The curves of a smooth family are continuous in time and parameter. -/
theorem continuous_strand_of_family (hs : IsSmoothFamily univ γ ν κ) (r : Fin Γ.ribbons) :
    Continuous (γ r) := by
  obtain ⟨h1, h2⟩ := hs.strand r
  rw [univ_prod_univ] at h1 h2
  exact (contMDiffOn_univ.1 h1).continuous.prodMk (contDiffOn_univ.1 h2).continuous

/-- The squares of a smooth family are continuous in time and parameters. -/
theorem continuous_plaque_of_family (hs : IsSmoothFamily univ γ ν κ)
    (c : Fin Γ.coupons) : Continuous (κ c) := by
  obtain ⟨h1, h2⟩ := hs.plaque c
  rw [univ_prod_univ] at h1 h2
  exact (contMDiffOn_univ.1 h1).continuous.prodMk (contDiffOn_univ.1 h2).continuous

/-- Near a vertical end that does not move a ribbon stays independent of its framing when its
velocity along the surface is changed by a bounded factor. -/
theorem eventually_linearIndependent_end (hs : IsSmoothFamily univ γ ν κ) {r : Fin Γ.ribbons}
    {e top : Bool} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (hξ : ξ.snd ≠ 0) {T : Set ℝ}
    (hT : IsCompact T)
    (hend : ∀ t ∈ T, IsSurfaceVerticalEnd (fun s => γ r (t, s)) (fun s => ν r (t, s)) e top ξ)
    (R : ℝ) : ∀ᶠ s in 𝓝 (level e), ∀ t ∈ T, ∀ α β : ℝ, β ≠ 0 → |α| ≤ R * |β| →
      LinearIndependent ℝ ![(α * (spaceDeriv (fun y => γ r (t, y)) s 1).1,
        α * (spaceDeriv (fun y => γ r (t, y)) s 1).2.1, β), ν r (t, s)] := by
  obtain ⟨h1, -⟩ := hs.strand r
  obtain ⟨h2, h3⟩ := hs.framing r
  rw [univ_prod_univ, contMDiffOn_univ] at h1 h2
  rw [univ_prod_univ, contDiffOn_univ] at h3
  set P : ℝ × ℝ → M := fun p => (γ r p).1 with hP
  set F : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) M := fun p =>
    ⟨P p, ((ν r p).1, (ν r p).2.1)⟩ with hF
  -- the velocity along the surface, as a map to the tangent bundle
  set G : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) M := fun p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) P (⟨p, ((0 : ℝ), (1 : ℝ))⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) with hG
  have hGc : Continuous G := by
    refine (ContMDiff.continuous_tangentMap h1 (by simp)).comp ?_
    have : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
        (⟨p, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact this.continuous
  set τ := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) ξ.proj with hτ
  have hbase : IsOpen τ.baseSet := τ.open_baseSet
  have hτ0 : ξ.proj ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ ξ.proj
  refine (hT.eventually_forall_of_forall_eventually (x₀ := level e)
    (P := fun s t => ∀ α β : ℝ, β ≠ 0 → |α| ≤ R * |β| →
      LinearIndependent ℝ ![(α * (spaceDeriv (fun y => γ r (t, y)) s 1).1,
        α * (spaceDeriv (fun y => γ r (t, y)) s 1).2.1, β), ν r (t, s)]) ?_)
  intro t ht
  obtain ⟨he1, he2, -⟩ := hend t ht
  have hP0 : P (t, level e) = ξ.proj := congrArg Prod.fst he1
  have hswap : Continuous fun z : ℝ × ℝ => (z.2, z.1) := continuous_snd.prodMk continuous_fst
  have hat (H : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hH : Continuous H)
      (hH0 : (H (t, level e)).proj = ξ.proj) :
      ContinuousAt (fun z : ℝ × ℝ => (τ (H (z.2, z.1))).2) (level e, t) := by
    have hmem : H (t, level e) ∈ τ.source := by
      rw [τ.mem_source, hH0]
      exact hτ0
    have h4 : ContinuousAt τ (H (t, level e)) :=
      τ.continuousOn.continuousAt (τ.open_source.mem_nhds hmem)
    have h5 : ContinuousAt (fun z : ℝ × ℝ => H (z.2, z.1)) (level e, t) :=
      (hH.comp hswap).continuousAt
    exact (h4.comp (f := fun z : ℝ × ℝ => H (z.2, z.1)) h5).snd
  have hFat := hat F h2.continuous hP0
  have hGat := hat G hGc hP0
  have hbat : ∀ᶠ z : ℝ × ℝ in 𝓝 (level e, t), P (z.2, z.1) ∈ τ.baseSet :=
    ((h1.continuous.comp hswap).tendsto (level e, t)).eventually
      (hbase.mem_nhds (show P (t, level e) ∈ τ.baseSet from hP0 ▸ hτ0))
  -- the framing stays longer than the correction by the velocity
  have hlong : ∀ᶠ z : ℝ × ℝ in 𝓝 (level e, t),
      R * |(ν r (z.2, z.1)).2.2| * ‖(τ (G (z.2, z.1))).2‖ < ‖(τ (F (z.2, z.1))).2‖ := by
    refine ContinuousAt.eventually_lt ?_ hFat.norm ?_
    · exact (continuousAt_const.mul ((h3.continuous.comp hswap).continuousAt.abs)).mul hGat.norm
    · have e1 : (ν r (t, level e)).2.2 = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) he2
      have e2 : F (t, level e) = ξ := by
        have e3 : ((ν r (t, level e)).1, (ν r (t, level e)).2.1) = (ξ.snd : ℝ × ℝ) :=
          congrArg (fun v : ℝ × ℝ × ℝ => (v.1, v.2.1)) he2
        show (⟨P (t, level e), ((ν r (t, level e)).1, (ν r (t, level e)).2.1)⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) M) = ξ
        rw [e3]
        exact congrArg (fun p => (⟨p, (ξ.snd : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) hP0
      simp only [e1, e2, abs_zero, mul_zero, zero_mul, norm_pos_iff]
      intro h0
      refine hξ ((τ.continuousLinearEquivAt ℝ ξ.proj hτ0).injective ?_)
      rw [map_zero]
      exact h0
  filter_upwards [hlong, hbat] with z hz hzb α β hβ hα
  set q : ℝ × ℝ := (z.2, z.1) with hq
  set X : ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) P q ((0 : ℝ), (1 : ℝ)) with hX
  have hXs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ r (z.2, y)).1) z.1 (1 : ℝ) = X := by
    have h4 : HasFDerivAt (fun y : ℝ => (z.2, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) z.1 :=
      hasFDerivAt_prodMk_right z.2 z.1
    refine (mfderiv_comp_apply (f := fun y : ℝ => (z.2, y)) (g := P) z.1
      (h1.mdifferentiableAt (by simp)) h4.hasMFDerivAt.mdifferentiableAt (1 : ℝ)).trans ?_
    rw [h4.hasMFDerivAt.mfderiv]
    rfl
  have e1 : (spaceDeriv (fun y => γ r (z.2, y)) z.1 1).1 = X.1 := congrArg Prod.fst hXs
  have e2 : (spaceDeriv (fun y => γ r (z.2, y)) z.1 1).2.1 = X.2 := congrArg Prod.snd hXs
  rw [e1, e2, LinearIndependent.pair_iff]
  intro c d hcd
  have h4 : c * (α * X.1) + d * (ν r q).1 = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hcd
  have h5 : c * (α * X.2) + d * (ν r q).2.1 = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hcd
  have h6 : c * β + d * (ν r q).2.2 = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hcd
  have hd : d = 0 := by
    by_contra hd
    have e3 : (((ν r q).1, (ν r q).2.1) : ℝ × ℝ) = (α / β * (ν r q).2.2) • X := by
      have h7 : c = -d * (ν r q).2.2 / β := by
        field_simp
        linarith
      rw [h7] at h4 h5
      refine Prod.ext ?_ ?_
      · have : d * ((ν r q).1 - α / β * (ν r q).2.2 * X.1) = 0 := by
          rw [← h4]
          field_simp
          ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hd)
      · have : d * ((ν r q).2.1 - α / β * (ν r q).2.2 * X.2) = 0 := by
          rw [← h5]
          field_simp
          ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hd)
    have e4 : (τ (F q)).2 = (α / β * (ν r q).2.2) • (τ (G q)).2 := by
      have h7 := congrArg (τ.continuousLinearEquivAt ℝ (P q) hzb) e3
      exact h7.trans (map_smul (τ.continuousLinearEquivAt ℝ (P q) hzb) _ X)
    have h8 : |α / β| ≤ R := by
      rwa [abs_div, div_le_iff₀ (abs_pos.2 hβ)]
    rw [e4, norm_smul, Real.norm_eq_abs, abs_mul] at hz
    exact absurd hz (not_lt.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h8 (abs_nonneg _)) (norm_nonneg _)))
  subst hd
  rw [zero_mul, add_zero] at h6
  exact ⟨(mul_eq_zero.1 h6).resolve_right hβ, rfl⟩

variable [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {x : Γ.Colouring C}

/-- A free end stays at one point of the bottom or top along a deformation, with its framing. -/
theorem exists_verticalEnd_of_family [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    {r : Fin Γ.ribbons} {e : Bool} (hb : Γ.IsFree (r, e)) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, ∀ t,
      IsSurfaceVerticalEnd (fun s => γ r (t, s)) (fun s => ν r (t, s)) e top a.1 := by
  have hend (t : ℝ) : ∃ top, ∃ a ∈ (if top then B else A).pts,
      IsSurfaceVerticalEnd (fun s => γ r (t, s)) (fun s => ν r (t, s)) e top a.1 := by
    obtain ⟨top, a, ha, -, -, h⟩ := (ofData _ (hS t)).free_end (r, e) hb
    exact ⟨top, a, ha, h⟩
  obtain ⟨top, a, ha, h0⟩ := hend 0
  refine ⟨top, a, ha, fun t => ?_⟩
  obtain ⟨top', a', ha', h'⟩ := hend t
  have h1 := h'.1.symm.trans ((strand_free_end hs hS hb t 0).trans h0.1)
  obtain rfl := level_injective (congrArg Prod.snd h1)
  obtain rfl := SurfaceBoundary.position_injective _ a' ha' a ha (congrArg Prod.fst h1)
  exact h'

/-- Near a free end the height along the ribbon changes at least at a given speed, in the same
direction at all times. -/
theorem exists_slope_of_family (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    {r : Fin Γ.ribbons} {e top : Bool} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    (hend : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSurfaceVerticalEnd (fun s => γ r (t, s)) (fun s => ν r (t, s)) e top ξ) :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ᶠ s in 𝓝 (level e), ∀ t ∈ Icc (0 : ℝ) 1,
      m ^ 2 ≤ m * deriv (fun y => (γ r (t, y)).2) s := by
  obtain ⟨-, h2⟩ := hs.strand r
  rw [univ_prod_univ, contDiffOn_univ] at h2
  set σ : ℝ := if e = top then 1 else -1 with hσ
  have hσ2 : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  set V : ℝ × ℝ → ℝ := fun p => σ * deriv (fun y => (γ r (p.1, y)).2) p.2 with hV
  have hVc : Continuous V := by
    have e1 (p : ℝ × ℝ) : deriv (fun y => (γ r (p.1, y)).2) p.2 =
        fderiv ℝ (fun p => (γ r p).2) p ((0 : ℝ), (1 : ℝ)) := by
      have h3 : HasFDerivAt (fun p => (γ r p).2) (fderiv ℝ (fun p => (γ r p).2) p) (p.1, p.2) :=
        (h2.differentiable (by simp) p).hasFDerivAt
      exact (h3.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    simp only [hV, e1]
    exact continuous_const.mul ((h2.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < V (t, level e) := by
    obtain ⟨h3, h4⟩ := (ofData _ (hS t)).speed_ne_of_verticalEnd r (hend t ht)
    have h5 : V (t, level e) = σ * (ofData _ (hS t)).speed r (level e) := rfl
    rw [h5, hσ]
    split_ifs with h6
    · simpa using h4.2 h6
    · have h7 := lt_of_le_of_ne (not_lt.1 fun h7 => h6 (h4.1 h7)) h3
      linarith
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one)
    (hVc.comp (continuous_id.prodMk (continuous_const (y := level e)))).continuousOn
  set c := V (t₀, level e) / 2 with hc
  have hc0 : 0 < c := half_pos (hpos t₀ ht₀)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ2
  refine ⟨σ * c, mul_ne_zero hσ0 hc0.ne', ?_⟩
  have hev := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := level e) (P := fun s t => c < V (t, s)) fun t ht =>
      ((hVc.comp (continuous_snd.prodMk continuous_fst)).tendsto (level e, t)).eventually
        (lt_mem_nhds (show c < V (t, level e) from
          (half_lt_self (hpos t₀ ht₀)).trans_le (hmin ht)))
  refine hev.mono fun s h3 t ht => ?_
  have h4 := h3 t ht
  have e1 : (σ * c) ^ 2 = c * c := by
    rw [mul_pow, sq, hσ2, one_mul, sq]
  have e2 : σ * c * deriv (fun y => (γ r (t, y)).2) s = c * V (t, s) := by
    simp only [hV]
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h4.le hc0.le

/-- The end point of a free end has a neighbourhood that meets the diagrams of a deformation only
near this end. -/
theorem exists_end_neighbourhood [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    {r : Fin Γ.ribbons} {e top : Bool} (hb : Γ.IsFree (r, e)) {y : M × ℝ} (hy : y.2 = level top)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, γ r (t, level e) = y) {w : ℝ} (hw : 0 < w) :
    ∃ N : Set (M × ℝ), IsOpen N ∧ y ∈ N ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ r', ∀ s ∈ Icc (0 : ℝ) 1, γ r' (t, s) ∈ N → r' = r ∧ |s - level e| < w) ∧
        ∀ c, ∀ q ∈ unitSquare, κ c (t, q) ∉ N := by
  set I : Fin Γ.ribbons → Set (ℝ × ℝ) := fun r' =>
    (Icc 0 1 ×ˢ Icc 0 1) ∩ {p | r' = r → w ≤ |p.2 - level e|} with hI
  have hIc (r') : IsCompact (I r') := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    by_cases h : r' = r
    · simp only [h, forall_const]
      exact isClosed_le continuous_const (continuous_snd.sub continuous_const).abs
    · simp [h]
  have hK : IsCompact ((⋃ r', γ r' '' I r') ∪ ⋃ c, κ c '' (Icc 0 1 ×ˢ unitSquare)) :=
    (isCompact_iUnion fun r' => (hIc r').image (continuous_strand_of_family hs r')).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
        (continuous_plaque_of_family hs c))
  refine ⟨_, hK.isClosed.isOpen_compl, ?_, fun t ht => ⟨fun r' s hs' h => ?_, fun c q hq h => ?_⟩⟩
  · rintro (h | h)
    · obtain ⟨r', ⟨t, s⟩, ⟨⟨ht, hs'⟩, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨h1, h2⟩ := (ofData _ (hS t)).strand_injective r' r s (level e) hs'
        (level_mem_Icc e) (h.trans (hend t ht).symm)
      rcases h2 with h2 | ⟨h2, -⟩
      · have := hw' h1
        simp only [h2, sub_self, abs_zero] at this
        exact absurd this (not_le.2 hw)
      · subst h1
        exact absurd (hb.1.symm.trans h2) (by simp)
    · obtain ⟨c, ⟨t, q⟩, ⟨ht, hq⟩, h⟩ := mem_iUnion.1 h
      have h1 := ((ofData _ (hS t)).plaque_mem c q hq).2
      have h2 : (κ c (t, q)).2 = level top := (congrArg Prod.snd h).trans hy
      exact level_notMem_openUnit top (h2 ▸ h1)
  · by_contra hcon
    refine h (Or.inl (mem_iUnion.2 ⟨r', (t, s), ⟨⟨ht, hs'⟩, fun hr => ?_⟩, rfl⟩))
    exact not_lt.1 fun h1 => hcon ⟨hr, h1⟩
  · exact h (Or.inr (mem_iUnion.2 ⟨c, (t, q), ⟨ht, hq⟩, rfl⟩))

end

end FurtherNotions.SurfaceDeformation

end
