/-
Circles made of an arc over the page and its mirror image.
-/
import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageSweep

/-!
# Doubled arcs

The boundary of a tube with tunnels in a page is symmetric in this page.  An arc on it whose ends
lie in the page and whose inside lies over the page makes a circle with its mirror image.  The
circle bounds a singular disc in the tube with tunnels, swept by the turn of the pages.

## Main definitions

* `FurtherProofs.ContactClass.pageAngle`: the angle of a point over the page.
* `FurtherProofs.ContactClass.mirror`: the mirror image.

## Main results

* `FurtherProofs.ContactClass.exists_doubledArc`: the circle.
-/

open Set Function Metric Topology Filter FloerAnalysis.Surgery FarFloer.LensSpace Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

/-- The angle of a point over the page of angle `π`. -/
def pageAngle (θ : M → ℂ) (x : M) : ℝ :=
  Complex.arg (-θ x)

/-- The mirror image of a point in the page of angle `π`. -/
def mirror (θ : M → ℂ) (H : ℝ → M ≃ₜ M) (x : M) : M :=
  H (-2 * pageAngle θ x) x

section Angle

variable (h : IsPageTunnels θ H T G)
include h

/-- The angle of a turned point. -/
theorem pageAngle_turn {x : M} (hx : x ∉ ⋃ j, range (K j)) {u : ℝ}
    (hu : u + pageAngle θ x ∈ Ioc (-π) π) : pageAngle θ (H u x) = u + pageAngle θ x := by
  have h1 : -θ x = Complex.exp (pageAngle θ x * Complex.I) := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (-θ x)
    rw [norm_neg, h.norm_eq_one x hx, Complex.ofReal_one, one_mul] at h2
    exact h2.symm
  rw [pageAngle, h.isPageTurn.2.2.2 u x hx, ← mul_neg, h1, Circle.coe_exp, ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add, Complex.arg_exp_mul_I, toIocMod_eq_self,
    show -π + 2 * π = π by ring]
  exact hu

/-- The angle of a point of a tunnel. -/
theorem pageAngle_pageTunnel (i : Fin d) (q : EuclideanSpace ℝ (Fin 3)) :
    pageAngle θ (pageTunnel H G i q) = Real.arctan (q 0) := by
  have hp := h.mem_page i (q 1, q 2)
  have hb := Real.arctan_mem_Ioo (q 0)
  have h0 : pageAngle θ (G i (q 1, q 2)) = 0 := by simp [pageAngle, hp.1]
  have h1 := pageAngle_turn h hp.2 (u := Real.arctan (q 0))
    (by rw [h0]; exact ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩)
  rwa [h0, add_zero] at h1

/-- A turned point of a tunnel. -/
theorem turn_pageTunnel (i : Fin d) (q : EuclideanSpace ℝ (Fin 3)) {v : ℝ}
    (hv : v + Real.arctan (q 0) ∈ Ioo (-(π / 2)) (π / 2)) : H v (pageTunnel H G i q) =
      pageTunnel H G i (WithLp.toLp 2 ![Real.tan (v + Real.arctan (q 0)), q 1, q 2]) := by
  rw [pageTunnel, ← h.turn_add, pageTunnel]
  simp [Real.arctan_tan hv.1 hv.2]

/-- The mirror image of a point of a tunnel. -/
theorem mirror_pageTunnel (i : Fin d) (q : EuclideanSpace ℝ (Fin 3)) :
    mirror θ H (pageTunnel H G i q) = pageTunnel H G i (WithLp.toLp 2 ![-q 0, q 1, q 2]) := by
  have hb := Real.arctan_mem_Ioo (q 0)
  have e : -2 * Real.arctan (q 0) + Real.arctan (q 0) = -Real.arctan (q 0) := by ring
  rw [mirror, pageAngle_pageTunnel h, turn_pageTunnel h i q
    (by rw [e]; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩), e, Real.tan_neg, Real.tan_arctan]

/-- The tube with tunnels contains with a point those of smaller angle. -/
theorem turn_mem_tunnelBody {x : M} (hx : x ∈ tunnelBody T (pageTunnel H G)) {v : ℝ}
    (hv : |v + pageAngle θ x| ≤ |pageAngle θ x|) : H v x ∈ tunnelBody T (pageTunnel H G) := by
  rcases hx with hx | hx
  · exact Or.inl ((h.turn_mem_tube_iff v x).2.2 hx)
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    rw [pageAngle_pageTunnel h] at hv
    have hb := Real.arctan_mem_Ioo (q 0)
    have hb' : |Real.arctan (q 0)| < π / 2 := abs_lt.2 ⟨by linarith [hb.1], hb.2⟩
    have hv' := abs_lt.1 (hv.trans_lt hb')
    rw [turn_pageTunnel h i q ⟨by linarith [hv'.1], hv'.2⟩]
    refine Or.inr (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
    have h1 : Real.tan (v + Real.arctan (q 0)) ^ 2 ≤ q 0 ^ 2 := by
      rw [← sq_abs, ← sq_abs (q 0)]
      have h2 : ∀ y : ℝ, |y| < π / 2 → |Real.tan y| = Real.tan |y| := fun y hy => by
        rcases le_total 0 y with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0
            ((le_abs_self y).trans hy.le))]
        · rw [abs_of_nonpos h0, Real.tan_neg, abs_of_nonpos]
          have := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (x := -y) (by linarith)
            ((neg_le_abs y).trans hy.le)
          rw [Real.tan_neg] at this
          linarith
      have h3 : |q 0| = Real.tan |Real.arctan (q 0)| := by
        rw [← h2 _ hb', Real.tan_arctan]
      rw [h2 _ (hv.trans_lt hb'), h3]
      have h4 : Real.tan |v + Real.arctan (q 0)| ≤ Real.tan |Real.arctan (q 0)| :=
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith [abs_nonneg (v + Real.arctan (q 0))],
          hv.trans_lt hb'⟩ ⟨by linarith [abs_nonneg (Real.arctan (q 0))], hb'⟩ hv
      have h5 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (abs_nonneg (v + Real.arctan (q 0)))
        (hv.trans_lt hb').le
      gcongr
    have h2 := Real.smoothTransition.monotone (add_le_add_left h1 (q 1 ^ 2))
    have h3 : 1 ≤ q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2)) := hq
    rw [tunnelModel, mem_ofPred_eq]
    simp only [Matrix.cons_val]
    linarith

/-- The mirror image is on the other side, and its mirror image is the point. -/
theorem pageAngle_mirror {x : M} (hx : x ∉ ⋃ j, range (K j)) (h1 : pageAngle θ x ≠ π) :
    pageAngle θ (mirror θ H x) = -pageAngle θ x ∧ mirror θ H (mirror θ H x) = x := by
  have h2 : pageAngle θ x < π := (Complex.arg_le_pi _).lt_of_ne h1
  have h3 : -π < pageAngle θ x := Complex.neg_pi_lt_arg _
  have h4 : pageAngle θ (mirror θ H x) = -pageAngle θ x := by
    rw [mirror, pageAngle_turn h hx ⟨by linarith, by linarith⟩]
    ring
  refine ⟨h4, ?_⟩
  rw [mirror, h4, mirror, ← h.turn_add, show -2 * -pageAngle θ x + -2 * pageAngle θ x = 0 by ring]
  exact h.isPageTurn.2.1 x

/-- **The boundary of the tube with tunnels is symmetric.** -/
theorem mirror_mem_frontier [T2Space M] {x : M} (hx : x ∈ frontier (tunnelBody T (pageTunnel H G)))
    (hxK : x ∉ ⋃ j, range (K j)) (h1 : pageAngle θ x ≠ π) :
    mirror θ H x ∈ frontier (tunnelBody T (pageTunnel H G)) := by
  rw [frontier_tunnelBody h.isTunnelCharts] at hx ⊢
  rcases hx with ⟨hx, hxf⟩ | hx
  · refine Or.inl ⟨?_, fun hm => hxf ?_⟩
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hx
      rw [mem_sphere_zero_iff_norm] at hw
      rw [mirror, h.turn_tube _ _ _ hw.le, T.apply_mem_boundaryTorus_iff]
      exact ⟨rfl, by rw [norm_mul, Circle.norm_coe, hw, one_mul]⟩
    · obtain ⟨i, q, ⟨hz, hr⟩, e⟩ := mem_iUnion.1 hm
      rw [← (pageAngle_mirror h hxK h1).2, ← e, mirror_pageTunnel h]
      exact mem_iUnion.2 ⟨i, _, ⟨by simpa using hz, by simpa using hr⟩, rfl⟩
  · obtain ⟨i, q, ⟨hz, hr⟩, rfl⟩ := mem_iUnion.1 hx
    rw [mirror_pageTunnel h]
    refine Or.inr (mem_iUnion.2 ⟨i, _, ⟨by simpa using hz, ?_⟩, rfl⟩)
    rw [modelDefect] at hr ⊢
    simpa using hr

/-- **Doubled arcs.**  An arc on the boundary of the tube with tunnels from the page over it back to
the page makes a circle with its mirror image, which bounds a singular disc in the tube with
tunnels. -/
theorem exists_doubledArc [T2Space M] {γ : ℝ → M} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hinj : InjOn γ (Icc (-1) 1))
    (hfr : ∀ x ∈ Icc (-1 : ℝ) 1, γ x ∈ frontier (tunnelBody T (pageTunnel H G)))
    (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, pageAngle θ (γ x) ∈ Ioo 0 π)
    (h₁ : pageAngle θ (γ (-1)) = 0) (h₂ : pageAngle θ (γ 1) = 0) :
    ∃ e : Circle → M, IsEmbedding e ∧ (∀ z, e z ∈ frontier (tunnelBody T (pageTunnel H G))) ∧
      (∀ z : Circle, 0 ≤ (z : ℂ).im → e z = γ (z : ℂ).re) ∧
      (∀ z : Circle, (z : ℂ).im ≤ 0 → e z = mirror θ H (γ (z : ℂ).re)) ∧
      Bridge.BoundsSingularDisc (tunnelBody T (pageTunnel H G)) (range e) := by
  have hcl : IsClosed (tunnelBody T (pageTunnel H G)) :=
    (isCompact_tunnelBody h.isTunnelCharts).isClosed
  have hoff : ∀ x ∈ Icc (-1 : ℝ) 1, γ x ∉ ⋃ j, range (K j) := fun x hx hm => by
    have h1 := hfr x hx
    rw [← tunnelExterior_inter_tunnelBody h.isTunnelCharts] at h1
    exact tunnelExterior_subset_complement h1.1 hm
  -- the angle along the arc
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun x => pageAngle θ (γ x) := ⟨_, rfl⟩
  have hu0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ u x ∧ u x < π := fun x hx => by
    rw [hu]
    rcases hx.1.eq_or_lt with rfl | h1
    · simp only [h₁]
      exact ⟨le_rfl, Real.pi_pos⟩
    rcases hx.2.eq_or_lt with rfl | h2
    · simp only [h₂]
      exact ⟨le_rfl, Real.pi_pos⟩
    · exact ⟨(hpos x ⟨h1, h2⟩).1.le, (hpos x ⟨h1, h2⟩).2⟩
  have huc : ContinuousOn u (Icc (-1) 1) := fun x hx => by
    have h1 : ContinuousWithinAt (fun x => -θ (γ x)) (Icc (-1) 1) x :=
      ((h.continuousOn _ (hoff x hx)).comp (hγ x hx) hoff).neg
    have h2 : -θ (γ x) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, fun h0 => ?_⟩
      · have := (hu0 x hx).2
        rw [hu] at this
        exact this.ne
      · have := h.norm_eq_one _ (hoff x hx)
        rw [neg_eq_zero.1 h0, norm_zero] at this
        exact zero_ne_one this
    rw [hu]
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => -θ (γ x))
      (Complex.continuousAt_arg h2) h1
  have hend : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  -- the turn on the disc
  obtain ⟨β, hβ⟩ : ∃ β : ℂ → ℝ, β = fun z => z.im / √(1 - z.re ^ 2) := ⟨_, rfl⟩
  have hβ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → |β z| ≤ 1 := fun z hz => by
    rw [hβ]
    simp only
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_one_of_le₀ (Real.abs_le_sqrt ?_) (Real.sqrt_nonneg _)
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h1
    nlinarith [norm_nonneg z]
  have hw : ContinuousOn (fun z : ℂ => β z * u z.re) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    have h1 : ContinuousWithinAt (fun z : ℂ => u z.re) (closedBall 0 1) z :=
      (huc _ (hend z hz)).comp Complex.continuous_re.continuousWithinAt fun y hy =>
        hend y (mem_closedBall_zero_iff.1 hy)
    by_cases h2 : 1 - z.re ^ 2 = 0
    · have h3 : u z.re = 0 := by
        have h4 : z.re = 1 ∨ z.re = -1 := mul_self_eq_one_iff.1 (by linarith [sq z.re])
        rw [hu]
        rcases h4 with h4 | h4 <;> simp only [h4, h₁, h₂]
      rw [ContinuousWithinAt, h3, mul_zero]
      rw [ContinuousWithinAt, h3] at h1
      refine squeeze_zero_norm' ?_ (by simpa using h1.norm)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hβ1 y (mem_closedBall_zero_iff.1 hy))
    · refine ContinuousWithinAt.mul (ContinuousAt.continuousWithinAt ?_) h1
      rw [hβ]
      refine Complex.continuous_im.continuousAt.div (by fun_prop) ?_
      rw [Ne, Real.sqrt_eq_zero']
      have h3 := hend z hz
      exact fun h4 => h2 (h4.antisymm (by nlinarith [h3.1, h3.2]))
  obtain ⟨F, hF⟩ : ∃ F : ℂ → M, F = fun z => H (β z * u z.re - u z.re) (γ z.re) := ⟨_, rfl⟩
  have hFc : ContinuousOn F (closedBall 0 1) := by
    have hre : MapsTo (fun z : ℂ => z.re) (closedBall 0 1) (Icc (-1) 1) := fun z hz =>
      hend z (mem_closedBall_zero_iff.1 hz)
    rw [hF]
    exact h.isPageTurn.1.comp_continuousOn ((hw.sub (huc.comp Complex.continuous_re.continuousOn
      hre)).prodMk (hγ.comp Complex.continuous_re.continuousOn hre))
  -- the circle
  have hsq : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    have h1 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h1
    linarith
  have hz1 : ∀ z : Circle, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z => hend z (Circle.norm_coe z).le
  have hup : ∀ z : Circle, 0 < (z : ℂ).im → F z = γ (z : ℂ).re := fun z hz => by
    have h1 : β z = 1 := by
      rw [hβ]
      simp only
      rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith [hsq z], Real.sqrt_sq hz.le,
        div_self hz.ne']
    rw [hF]
    simp only
    rw [h1, one_mul, sub_self]
    exact h.isPageTurn.2.1 _
  have hlow : ∀ z : Circle, (z : ℂ).im < 0 → F z = mirror θ H (γ (z : ℂ).re) := fun z hz => by
    have h1 : β z = -1 := by
      rw [hβ]
      simp only
      rw [show 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 by linarith [hsq z],
        Real.sqrt_sq (by linarith), div_neg, div_self hz.ne]
    rw [hF, mirror]
    simp only
    rw [h1, hu]
    congr 1
    ring_nf
  have hmid : ∀ z : Circle, (z : ℂ).im = 0 → F z = γ (z : ℂ).re ∧
      F z = mirror θ H (γ (z : ℂ).re) := fun z hz => by
    have h1 : u (z : ℂ).re = 0 := by
      have h2 : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 :=
        mul_self_eq_one_iff.1 (by have := hsq z; rw [hz] at this; linarith [sq (z : ℂ).re])
      rw [hu]
      rcases h2 with h2 | h2 <;> simp only [h2, h₁, h₂]
    rw [hF, mirror]
    simp only
    rw [h1, mul_zero, sub_zero, show pageAngle θ (γ (z : ℂ).re) = 0 by rw [← h1, hu], mul_zero]
    exact ⟨h.isPageTurn.2.1 _, rfl⟩
  have hup' : ∀ z : Circle, 0 ≤ (z : ℂ).im → F z = γ (z : ℂ).re := fun z hz =>
    hz.eq_or_lt.elim (fun h0 => (hmid z h0.symm).1) (hup z)
  have hlow' : ∀ z : Circle, (z : ℂ).im ≤ 0 → F z = mirror θ H (γ (z : ℂ).re) := fun z hz =>
    hz.eq_or_lt.elim (fun h0 => (hmid z h0).2) (hlow z)
  have hne : ∀ x ∈ Icc (-1 : ℝ) 1, pageAngle θ (γ x) ≠ π := fun x hx => by
    have := (hu0 x hx).2.ne
    rwa [hu] at this
  have hec : Continuous fun z : Circle => F z :=
    hFc.comp_continuous continuous_subtype_val fun z =>
      mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  have hin : ∀ z : Circle, (z : ℂ).im ≠ 0 → 0 < pageAngle θ (γ (z : ℂ).re) := fun z hz => by
    have h1 := hsq z
    have h2 := sq_pos_of_ne_zero hz
    exact (hpos _ ⟨by nlinarith, by nlinarith⟩).1
  have key : ∀ z z' : Circle, F z = F z' → 0 ≤ (z : ℂ).im → (z : ℂ).re = (z' : ℂ).re ∧
      0 ≤ (z' : ℂ).im := fun z z' he hz => by
    have hz' : 0 ≤ (z' : ℂ).im := by
      by_contra! hn
      have h1 := (pageAngle_mirror h (hoff _ (hz1 z')) (hne _ (hz1 z'))).1
      rw [← hlow z' hn, ← he, hup' z hz] at h1
      have h2 := hin z' hn.ne
      have h3 := (hu0 _ (hz1 z)).1
      rw [hu] at h3
      simp only at h3
      linarith
    refine ⟨hinj (hz1 z) (hz1 z') ?_, hz'⟩
    rw [← hup' z hz, he, hup' z' hz']
  have heinj : Injective fun z : Circle => F z := fun z z' he => by
    replace he : F z = F z' := he
    obtain ⟨h1, h2⟩ : (z : ℂ).re = (z' : ℂ).re ∧ 0 ≤ (z : ℂ).im * (z' : ℂ).im := by
      rcases le_total 0 (z : ℂ).im with h0 | h0
      · obtain ⟨h1, h2⟩ := key z z' he h0
        exact ⟨h1, mul_nonneg h0 h2⟩
      · rcases le_total 0 (z' : ℂ).im with h0' | h0'
        · obtain ⟨h1, h2⟩ := key z' z he.symm h0'
          exact ⟨h1.symm, mul_nonneg h2 h0'⟩
        · refine ⟨hinj (hz1 z) (hz1 z') ?_, mul_nonneg_of_nonpos_of_nonpos h0 h0'⟩
          rw [← (pageAngle_mirror h (hoff _ (hz1 z)) (hne _ (hz1 z))).2, ← hlow' z h0, he,
            hlow' z' h0', (pageAngle_mirror h (hoff _ (hz1 z')) (hne _ (hz1 z'))).2]
    refine Subtype.ext (Complex.ext h1 ?_)
    have h3 := hsq z
    have h4 := hsq z'
    rw [h1] at h3
    have h5 : ((z : ℂ).im - (z' : ℂ).im) * ((z : ℂ).im - (z' : ℂ).im) ≤ 0 := by nlinarith
    linarith [mul_self_eq_zero.1 (h5.antisymm (mul_self_nonneg _))]
  have hemb : IsEmbedding fun z : Circle => F z := (hec.isClosedEmbedding heinj).isEmbedding
  refine ⟨fun z => F z, hemb, fun z => ?_, hup', hlow', ?_⟩
  · rcases le_total 0 (z : ℂ).im with h0 | h0
    · exact mem_of_eq_of_mem (hup' z h0) (hfr _ (hz1 z))
    · exact mem_of_eq_of_mem (hlow' z h0)
        (mirror_mem_frontier h (hfr _ (hz1 z)) (hoff _ (hz1 z)) (hne _ (hz1 z)))
  · refine Bridge.BoundsSingularDisc.of_disc hemb rfl (F := fun z => F z)
      (continuousOn_iff_continuous_domRestrict.1 hFc) (fun z => ?_) fun z v hz => congrArg F hz
    have hz0 := mem_closedBall_zero_iff.1 z.2
    have h1 := hfr _ (hend z hz0)
    rw [hF]
    refine turn_mem_tunnelBody h (hcl.frontier_subset h1) ?_
    have h2 : u (z : ℂ).re = pageAngle θ (γ (z : ℂ).re) := by rw [hu]
    rw [h2, sub_add_cancel, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ1 z hz0)

end Angle

end FurtherProofs.ContactClass

end
