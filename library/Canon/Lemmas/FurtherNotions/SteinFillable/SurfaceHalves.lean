/-
The two halves of the surface of a tube with tunnels in a page.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PageTunnels

/-!
# The halves of the surface over and under a page

Let tunnels for a tube of the binding of an open book lie in one page, as in
`FarFloer.LensSpace.IsPageTunnels`.  That page and one more page off the tunnels cut the surface of
the tube with its tunnels into two parts.  The turn of the pages carries one part to the other: each
point is turned by twice its angle from the page of the tunnels, which reflects the tunnels in this
page, and beyond a right angle the angles are stretched.

## Main results

* `FurtherNotions.SteinFillable.exists_homeomorph_halves`: the two parts are homeomorphic.
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FarFloer.LensSpace (IsPageTunnels pageTunnel)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.SteinFillable

namespace SurfaceHalves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {θ : M → ℂ} {H : ℝ → M ≃ₜ M} {T : Knot.Tube K}
  {G : Fin d → ℝ × ℝ → M}

/-- The reflection of space in the page of the tunnels. -/
def reflectPage (q : E3) : E3 := WithLp.toLp 2 ![-q 0, q 1, q 2]

/-- The reflection keeps the side of the model tunnel. -/
theorem mem_tunnelSide_reflectPage {q : E3} : reflectPage q ∈ tunnelSide ↔ q ∈ tunnelSide := by
  simp [tunnelSide, reflectPage, modelDefect]

/-- The reflection keeps the feet of the model tunnel. -/
theorem mem_tunnelFeet_reflectPage {q : E3} : reflectPage q ∈ tunnelFeet ↔ q ∈ tunnelFeet := by
  simp [tunnelFeet, reflectPage]

/-- The angle of a point of a tunnel. -/
theorem angle_pageTunnel (h : IsPageTunnels θ H T G) (i : Fin d) (q : E3) :
    θ (pageTunnel H G i q) = -(Circle.exp (Real.arctan (q 0)) : ℂ) := by
  rw [pageTunnel, h.isPageTurn.2.2.2 _ _ (h.mem_page i _).2, (h.mem_page i _).1, mul_neg_one]

/-- The angle of a point of a tunnel over the page, read between `θ₀ - 2 π` and `θ₀`. -/
theorem eq_neg_arctan (h : IsPageTunnels θ H T G) {θ₀ s : ℝ} (hθ₀ : θ₀ ∈ Ioo (π / 2) π)
    (hs : s ∈ Ioo (θ₀ - 2 * π) θ₀) {i : Fin d} {q : E3}
    (hq : θ (pageTunnel H G i q) = -(Circle.exp (-s) : ℂ)) : s = -Real.arctan (q 0) := by
  rw [angle_pageTunnel h, neg_inj, Circle.coe_inj] at hq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hq
  have h1 := Real.neg_pi_div_two_lt_arctan (q 0)
  have h2 := Real.arctan_lt_pi_div_two (q 0)
  have hm0 : m = 0 := by
    have h3 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hs.1, hs.2, hθ₀.1, hθ₀.2]
    have h4 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by linarith [hs.1, hs.2, hθ₀.1, hθ₀.2]
    have h5 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h3 (by positivity)
    have h6 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h4 (by positivity)
    have h7 : m < 1 := by exact_mod_cast h5
    have h8 : -1 < m := by exact_mod_cast h6
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  linarith

/-- The turn by twice the angle reflects the tunnels in the page. -/
theorem turn_pageTunnel (h : IsPageTunnels θ H T G) (i : Fin d) (q : E3) :
    H (-Real.arctan (q 0) - Real.arctan (q 0)) (pageTunnel H G i q) =
      pageTunnel H G i (reflectPage q) := by
  rw [pageTunnel, ← h.turn_add]
  simp [pageTunnel, reflectPage, Real.arctan_neg]

variable [T2Space M]

/-- The surface of a tube with tunnels in a page is kept by a turn that reflects the tunnels. -/
theorem turn_mem_frontier (h : IsPageTunnels θ H T G) {θ₀ s u : ℝ} (hθ₀ : θ₀ ∈ Ioo (π / 2) π)
    (hs : s ∈ Ioo (θ₀ - 2 * π) θ₀) (hu : u ∈ Ioo (θ₀ - 2 * π) θ₀) (hsu : |s| < π / 2 → u = -s)
    (hus : |u| < π / 2 → s = -u) {x : M} (hx : x ∈ frontier (tunnelBody T (pageTunnel H G)))
    (hθ : θ x = -(Circle.exp (-s) : ℂ)) :
    H (s - u) x ∈ frontier (tunnelBody T (pageTunnel H G)) := by
  have hT := h.isTunnelCharts
  have habs (a : ℝ) : |-Real.arctan a| < π / 2 := by
    rw [abs_neg, abs_lt]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan a], Real.arctan_lt_pi_div_two a⟩
  by_cases hr : ∃ i q, pageTunnel H G i q = x
  · obtain ⟨i, q, rfl⟩ := hr
    have h1 := eq_neg_arctan h hθ₀ hs hθ
    have h2 := hsu (h1 ▸ habs _)
    rw [h2, h1, neg_neg, turn_pageTunnel h]
    have h3 := preimage_frontier_tunnelBody hT i
    have h4 : q ∈ tunnelSide ∪ ({q | |q 2| = 1} \ tunnelFeet) := h3 ▸ hx
    rw [← mem_preimage, h3]
    refine h4.imp mem_tunnelSide_reflectPage.2 fun h5 => ⟨?_, fun h6 =>
      h5.2 (mem_tunnelFeet_reflectPage.1 h6)⟩
    simpa [reflectPage] using h5.1
  · push Not at hr
    have hno (A : Set E3) {y : M} (hy : ∀ i q, pageTunnel H G i q ≠ y) :
        y ∉ ⋃ i, pageTunnel H G i '' A := fun h' => by
      obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h'
      exact hy i q hq
    rw [frontier_tunnelBody hT] at hx ⊢
    obtain ⟨⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, -⟩ := hx.resolve_right (hno _ hr)
    rw [mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    have hH := h.turn_tube (s - u) t w hw.le
    have hw' : ‖(Circle.exp (s - u) : ℂ) * w‖ = 1 := by rw [norm_mul, Circle.norm_coe, one_mul, hw]
    refine .inl ⟨hH ▸ ⟨(t, _), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hw'⟩, rfl⟩,
      hno _ fun i q hq => ?_⟩
    have h1 : θ (pageTunnel H G i q) = -(Circle.exp (-u) : ℂ) := by
      rw [h.angle_tube _ _ hw0, hw] at hθ
      rw [hq, hH, h.angle_tube _ _ (norm_ne_zero_iff.1 (hw' ▸ one_ne_zero)), hw']
      simp only [Complex.ofReal_one, div_one] at hθ ⊢
      rw [hθ, mul_neg, ← Circle.coe_mul, ← Circle.exp_add]
      congr 3
      ring
    have h2 := eq_neg_arctan h hθ₀ hu h1
    have h3 := hus (h2 ▸ habs _)
    refine hr i (reflectPage q) ?_
    rw [← turn_pageTunnel h, hq, ← h.turn_add, show -Real.arctan (q 0) - Real.arctan (q 0) +
      (s - u) = 0 by linarith, h.isPageTurn.2.1]

/-- Stretch the angles beyond a right angle by the factor `c`. -/
def stretchAngle (c s : ℝ) : ℝ := s + (c - 1) * max (s - π / 2) 0

/-- Stretching is continuous. -/
theorem continuous_stretchAngle (c : ℝ) : Continuous (stretchAngle c) := by
  unfold stretchAngle
  fun_prop

/-- Angles up to a right angle stay. -/
theorem stretchAngle_of_le (c : ℝ) {s : ℝ} (hs : s ≤ π / 2) : stretchAngle c s = s := by
  rw [stretchAngle, max_eq_right (by linarith), mul_zero, add_zero]

/-- The part beyond a right angle is multiplied by `c`. -/
theorem stretchAngle_of_ge (c : ℝ) {s : ℝ} (hs : π / 2 ≤ s) :
    stretchAngle c s = π / 2 + c * (s - π / 2) := by
  rw [stretchAngle, max_eq_left (by linarith)]
  ring

/-- The factor `c⁻¹` undoes the factor `c`. -/
theorem stretchAngle_inv {c : ℝ} (hc : 0 < c) (s : ℝ) :
    stretchAngle c⁻¹ (stretchAngle c s) = s := by
  obtain hs | hs := le_total s (π / 2)
  · rw [stretchAngle_of_le c hs, stretchAngle_of_le _ hs]
  · rw [stretchAngle_of_ge c hs, stretchAngle_of_ge _ (by nlinarith)]
    field_simp
    ring

/-- Stretching carries the angles below `π / 2 + a` to those below `π / 2 + c a`. -/
theorem stretchAngle_mem {a b c s : ℝ} (hc : 0 < c) (hb : b = c * a) (hs : s ∈ Ioo 0 (π / 2 + a))
    (ha : 0 < a) : stretchAngle c s ∈ Ioo 0 (π / 2 + b) := by
  have hπ := Real.pi_pos
  obtain h | h := le_total s (π / 2)
  · rw [stretchAngle_of_le c h]
    exact ⟨hs.1, by nlinarith [mul_pos hc ha]⟩
  · rw [stretchAngle_of_ge c h]
    exact ⟨by nlinarith, by rw [hb]; nlinarith [hs.2]⟩

/-- An angle whose image is less than a right angle stays. -/
theorem stretchAngle_eq {c s : ℝ} (hc : 0 < c) (h : stretchAngle c s < π / 2) :
    stretchAngle c s = s :=
  stretchAngle_of_le c (le_of_not_gt fun hs => by
    rw [stretchAngle_of_ge c hs.le] at h
    nlinarith)

end SurfaceHalves

open SurfaceHalves in
/-- **The halves of the surface** of a tube with tunnels in a page, over and under the page, up to a
parallel: the turn of the pages carries one to the other. -/
theorem exists_homeomorph_halves {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {θ : M → ℂ}
    {H : ℝ → M ≃ₜ M} {T : Knot.Tube K} {G : Fin d → ℝ × ℝ → M} (h : IsPageTunnels θ H T G)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (π / 2) π) :
    Nonempty (↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
        ∃ s ∈ Ioo 0 θ₀, θ x = -(Circle.exp (-s) : ℂ)} ≃ₜ
      ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
        ∃ s ∈ Ioo (θ₀ - 2 * π) 0, θ x = -(Circle.exp (-s) : ℂ)}) := by
  have hK {x} (hx : x ∈ frontier (tunnelBody T (pageTunnel H G))) : x ∉ ⋃ j, range (K j) :=
    tunnelExterior_subset_complement
      ((tunnelExterior_inter_tunnelBody h.isTunnelCharts).symm ▸ hx).1
  have h1 : 0 < θ₀ - π / 2 := by linarith [hθ₀.1]
  have h2 : 0 < 3 * π / 2 - θ₀ := by linarith [hθ₀.2, Real.pi_pos]
  set c := (3 * π / 2 - θ₀) / (θ₀ - π / 2)
  have hc : 0 < c := div_pos h2 h1
  have hA {x : M} {s : ℝ} (hs : s ∈ Ioo 0 θ₀) (hx : θ x = -(Circle.exp (-s) : ℂ)) :
      -(-θ x).arg = s := by
    rw [hx, neg_neg, Circle.arg_exp (by linarith [hs.2, hθ₀.2]) (by linarith [hs.1, Real.pi_pos]),
      neg_neg]
  have hB {x : M} {s : ℝ} (hs : s ∈ Ioo (θ₀ - 2 * π) 0) (hx : θ x = -(Circle.exp (-s) : ℂ)) :
      (θ x).arg + π = -s := by
    have h3 : θ x = (Circle.exp (-s - π) : ℂ) := by
      rw [hx, Circle.exp_sub, Circle.coe_div, Circle.coe_exp π, Complex.exp_pi_mul_I, div_neg,
        div_one]
    rw [h3, Circle.arg_exp (by linarith [hs.2]) (by linarith [hs.1, hθ₀.1, hθ₀.2, Real.pi_pos])]
    ring
  have hturn {x : M} (hx : x ∈ frontier (tunnelBody T (pageTunnel H G))) {s v : ℝ}
      (hs : θ x = -(Circle.exp (-s) : ℂ)) : θ (H (s + v) x) = -(Circle.exp v : ℂ) := by
    rw [h.isPageTurn.2.2.2 _ _ (hK hx), hs, mul_neg, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  have hmem {s : ℝ} (hs : s ∈ Ioo 0 θ₀) : -stretchAngle c s ∈ Ioo (θ₀ - 2 * π) 0 := by
    have := stretchAngle_mem hc (b := 3 * π / 2 - θ₀) (div_mul_cancel₀ _ h1.ne').symm
      (s := s) (by simpa using hs) h1
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hmem' {u : ℝ} (hu : u ∈ Ioo (θ₀ - 2 * π) 0) : stretchAngle c⁻¹ (-u) ∈ Ioo 0 θ₀ := by
    have := stretchAngle_mem (inv_pos.2 hc) (a := 3 * π / 2 - θ₀) (b := θ₀ - π / 2) (s := -u)
      (by simp only [c, inv_div]; exact (div_mul_cancel₀ _ h2.ne').symm)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ h2
    simpa using this
  have hf (x : ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
      ∃ s ∈ Ioo 0 θ₀, θ x = -(Circle.exp (-s) : ℂ)}) :
      H (-(-θ x).arg + stretchAngle c (-(-θ x).arg)) x ∈
        {x ∈ frontier (tunnelBody T (pageTunnel H G)) |
          ∃ s ∈ Ioo (θ₀ - 2 * π) 0, θ x = -(Circle.exp (-s) : ℂ)} := by
    obtain ⟨x, hx, s, hs, hsx⟩ := x
    simp only [hA hs hsx]
    have h3 := hmem hs
    refine ⟨?_, _, h3, by rw [hturn hx hsx, neg_neg]⟩
    rw [← sub_neg_eq_add]
    refine turn_mem_frontier h hθ₀ ⟨by linarith [hs.1, hθ₀.2, Real.pi_pos], hs.2⟩
      ⟨h3.1, by linarith [h3.2, hθ₀.1, Real.pi_pos]⟩ (fun h4 => ?_) (fun h4 => ?_) hx hsx
    · rw [stretchAngle_of_le c (abs_lt.1 h4).2.le]
    · rw [abs_neg] at h4
      rw [stretchAngle_eq hc (abs_lt.1 h4).2, neg_neg]
  have hg (x : ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
      ∃ s ∈ Ioo (θ₀ - 2 * π) 0, θ x = -(Circle.exp (-s) : ℂ)}) :
      H (-((θ x).arg + π + stretchAngle c⁻¹ ((θ x).arg + π))) x ∈
        {x ∈ frontier (tunnelBody T (pageTunnel H G)) |
          ∃ s ∈ Ioo 0 θ₀, θ x = -(Circle.exp (-s) : ℂ)} := by
    obtain ⟨x, hx, u, hu, hux⟩ := x
    simp only [hB hu hux]
    have h3 := hmem' hu
    rw [show -(-u + stretchAngle c⁻¹ (-u)) = u - stretchAngle c⁻¹ (-u) by ring]
    refine ⟨?_, _, h3, by rw [sub_eq_add_neg, hturn hx hux]⟩
    refine turn_mem_frontier h hθ₀ ⟨hu.1, by linarith [hu.2, hθ₀.1, Real.pi_pos]⟩
      ⟨by linarith [h3.1, hθ₀.2, Real.pi_pos], h3.2⟩ (fun h4 => ?_) (fun h4 => ?_) hx hux
    · rw [stretchAngle_of_le _ (by linarith [(abs_lt.1 h4).1])]
    · rw [stretchAngle_eq (inv_pos.2 hc) (abs_lt.1 h4).2, neg_neg]
  refine ⟨⟨⟨fun x => ⟨_, hf x⟩, fun x => ⟨_, hg x⟩, fun ⟨x, hx, s, hs, hsx⟩ => ?_,
    fun ⟨x, hx, u, hu, hux⟩ => ?_⟩, ?_, ?_⟩⟩
  · refine Subtype.ext ?_
    simp only [hA hs hsx]
    have h3 := hB (hmem hs) (by rw [hturn hx hsx, neg_neg])
    rw [h3, neg_neg, stretchAngle_inv hc, ← h.turn_add, neg_add_eq_sub, add_comm s, sub_self]
    exact h.isPageTurn.2.1 x
  · refine Subtype.ext ?_
    simp only [hB hu hux]
    have h3 := hA (hmem' hu) (hturn hx hux)
    have h4 := stretchAngle_inv (inv_pos.2 hc) (-u)
    rw [inv_inv] at h4
    rw [show -(-u + stretchAngle c⁻¹ (-u)) = u + -stretchAngle c⁻¹ (-u) by ring, h3, h4,
      ← h.turn_add, show stretchAngle c⁻¹ (-u) + -u + (u + -stretchAngle c⁻¹ (-u)) = 0 by ring]
    exact h.isPageTurn.2.1 x
  · have hθ : Continuous fun x : ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
        ∃ s ∈ Ioo 0 θ₀, θ x = -(Circle.exp (-s) : ℂ)} => θ x :=
      h.continuousOn.comp_continuous continuous_subtype_val fun x => hK x.2.1
    have harg : Continuous fun x : ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
        ∃ s ∈ Ioo 0 θ₀, θ x = -(Circle.exp (-s) : ℂ)} => (-θ x).arg := by
      refine continuous_iff_continuousAt.2 fun x => (Complex.continuousAt_arg ?_).comp
        hθ.neg.continuousAt
      obtain ⟨x, hx, s, hs, hsx⟩ := x
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h4 => ?_, ?_⟩
      · linarith [hA hs hsx, hs.1, Real.pi_pos]
      · simp [hsx]
    exact (h.isPageTurn.1.comp ((harg.neg.add ((continuous_stretchAngle c).comp harg.neg)).prodMk
      continuous_subtype_val)).subtype_mk _
  · have hθ : Continuous fun x : ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
        ∃ s ∈ Ioo (θ₀ - 2 * π) 0, θ x = -(Circle.exp (-s) : ℂ)} => θ x :=
      h.continuousOn.comp_continuous continuous_subtype_val fun x => hK x.2.1
    have harg : Continuous fun x : ↥{x ∈ frontier (tunnelBody T (pageTunnel H G)) |
        ∃ s ∈ Ioo (θ₀ - 2 * π) 0, θ x = -(Circle.exp (-s) : ℂ)} => (θ x).arg + π := by
      refine (continuous_iff_continuousAt.2 fun x => (Complex.continuousAt_arg ?_).comp
        hθ.continuousAt).add continuous_const
      obtain ⟨x, hx, u, hu, hux⟩ := x
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h4 => ?_, ?_⟩
      · linarith [hB hu hux, hu.1, hθ₀.1, Real.pi_pos]
      · simp [hux]
    exact (h.isPageTurn.1.comp ((harg.add ((continuous_stretchAngle c⁻¹).comp harg)).neg.prodMk
      continuous_subtype_val)).subtype_mk _

end FurtherNotions.SteinFillable

end
