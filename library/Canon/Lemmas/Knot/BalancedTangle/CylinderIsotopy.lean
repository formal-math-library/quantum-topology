/-
Isotopies of the cylinder over the disc keep its interior and its two end discs.
-/
import Canon.Lemmas.Knot.TangleClosure.ArcFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Isotopies of the cylinder keep its end discs

A diffeomorphism of the cylinder `D × I` has an invertible derivative at every point.  Hence it
keeps the interior, and no point of an open end disc goes to the edge of the disc.  In an isotopy
that begins at the identity every open end disc is therefore kept.

## Main results

* `Knot.BalancedTangle.IsCylinderDiffeomorphism.mem_openCylinder_iff`
* `Knot.BalancedTangle.mem_endDiscs_of_isotopy`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Knot.BalancedTangle

namespace IsCylinderDiffeomorphism

variable {h : ℂ × ℝ → ℂ × ℝ}

/-- Derivatives within the cylinder are unique. -/
theorem uniqueDiffOn_cylinder : UniqueDiffOn ℝ cylinder :=
  (uniqueDiffOn_convex (convex_closedBall 0 1) ⟨0, by
    rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self one_pos⟩).prod (uniqueDiffOn_Icc zero_lt_one)

/-- The derivative of a diffeomorphism of the cylinder is invertible, at the boundary too. -/
theorem exists_hasFDerivWithinAt (hh : IsCylinderDiffeomorphism h) {x : ℂ × ℝ}
    (hx : x ∈ cylinder) : ∃ D : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ,
      HasFDerivWithinAt h (D : ℂ × ℝ →L[ℝ] ℂ × ℝ) cylinder x := by
  obtain ⟨hs, hm, g, hg, hgm, hl, hr⟩ := hh
  have h1 := (hs.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have h2 := (hg.differentiableOn (by simp) (h x) (hm hx)).hasFDerivWithinAt
  have h1' : HasFDerivWithinAt h (fderivWithin ℝ h cylinder x) cylinder (g (h x)) := by
    rwa [hl hx]
  refine ⟨ContinuousLinearEquiv.equivOfInverse _ (fderivWithin ℝ g cylinder (h x))
    (fun v => ?_) (fun v => ?_), h1⟩
  · have h3 := (h2.comp x h1 hm).congr (f₁ := id) (fun y hy => (hl hy).symm) (hl hx).symm
    exact (congrArg (· v) ((uniqueDiffOn_cylinder x hx).eq h3 (hasFDerivWithinAt_id x _)))
  · have h3 := (h1'.comp (h x) h2 hgm).congr (f₁ := id) (fun y hy => (hr hy).symm)
      (hr (hm hx)).symm
    exact (congrArg (· v) ((uniqueDiffOn_cylinder _ (hm hx)).eq h3 (hasFDerivWithinAt_id _ _)))

/-- The inverse is a diffeomorphism. -/
theorem exists_inverse (hh : IsCylinderDiffeomorphism h) :
    ∃ g, IsCylinderDiffeomorphism g ∧ InvOn g h cylinder cylinder :=
  let ⟨hs, hm, g, hg, hgm, hinv⟩ := hh
  ⟨g, ⟨hg, hgm, h, hs, hm, hinv.symm⟩, hinv⟩

/-- At a point that goes to an end disc or to the side the derivative maps the directions in which
the cylinder goes on both ways to directions along the disc or the side. -/
theorem tangent (hh : IsCylinderDiffeomorphism h) {x : ℂ × ℝ} {D : ℂ × ℝ →L[ℝ] ℂ × ℝ}
    (hD : HasFDerivWithinAt h D cylinder x) {v : ℂ × ℝ}
    (hv : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ cylinder) :
    ((h x).2 = 0 ∨ (h x).2 = 1 → (D v).2 = 0) ∧
      (‖(h x).1‖ = 1 → inner ℝ (h x).1 (D v).1 = 0) := by
  have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hc0 : x + (0 : ℝ) • v = x := by simp
  have hd : HasDerivAt (fun t : ℝ => h (x + t • v)) (D v) 0 :=
    (hD.comp_hasDerivWithinAt_of_eq (0 : ℝ) (s := {t | x + t • v ∈ cylinder})
      hc.hasDerivWithinAt (fun t ht => ht) hc0.symm).hasDerivAt hv
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), h (x + t • v) ∈ cylinder := hv.mono fun t ht => hh.2.1 ht
  refine ⟨fun h2 => ?_, fun h1 => ?_⟩
  · have hd2 : HasDerivAt (fun t : ℝ => (h (x + t • v)).2) (D v).2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    rcases h2 with h2 | h2
    · refine IsLocalMin.hasDerivAt_eq_zero (hmem.mono fun t ht => ?_) hd2
      rw [hc0, h2]
      exact ht.2.1
    · refine IsLocalMax.hasDerivAt_eq_zero (hmem.mono fun t ht => ?_) hd2
      rw [hc0, h2]
      exact ht.2.2
  · have hd1 : HasDerivAt (fun t : ℝ => (h (x + t • v)).1) (D v).1 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have hn := hd1.norm_sq
    rw [hc0] at hn
    have h0 := IsLocalMax.hasDerivAt_eq_zero (hmem.mono fun t ht => by
      show ‖(h (x + t • v)).1‖ ^ 2 ≤ ‖(h (x + (0 : ℝ) • v)).1‖ ^ 2
      rw [hc0, h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ht.1) 2) hn
    simpa using h0

/-- A diffeomorphism of the cylinder maps the interior to the interior. -/
theorem mem_openCylinder (hh : IsCylinderDiffeomorphism h) {x : ℂ × ℝ} (hx : x ∈ openCylinder) :
    h x ∈ openCylinder := by
  have hsub : openCylinder ⊆ cylinder := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  obtain ⟨D, hD⟩ := hh.exists_hasFDerivWithinAt (hsub hx)
  have hv : ∀ v : ℂ × ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ cylinder := fun v => by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    refine (hc.eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds ?_)).mono fun t ht => hsub ht
    show x + (0 : ℝ) • v ∈ openCylinder
    rwa [zero_smul, add_zero]
  have hm := hh.2.1 (hsub hx)
  have h2 : ¬ ((h x).2 = 0 ∨ (h x).2 = 1) := fun hc => by
    have := (hh.tangent hD (hv (D.symm (0, 1)))).1 hc
    simp at this
  have h1 : ‖(h x).1‖ ≠ 1 := fun hc => by
    have := (hh.tangent hD (hv (D.symm ((h x).1, 0)))).2 hc
    simp [hc] at this
  rw [not_or] at h2
  exact ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) h1),
    lt_of_le_of_ne hm.2.1 (Ne.symm h2.1), lt_of_le_of_ne hm.2.2 h2.2⟩

/-- **A diffeomorphism of the cylinder keeps the interior.** -/
theorem mem_openCylinder_iff (hh : IsCylinderDiffeomorphism h) {x : ℂ × ℝ} (hx : x ∈ cylinder) :
    h x ∈ openCylinder ↔ x ∈ openCylinder := by
  refine ⟨fun hx' => ?_, hh.mem_openCylinder⟩
  obtain ⟨g, hg, hl, -⟩ := hh.exists_inverse
  rw [← hl hx]
  exact hg.mem_openCylinder hx'

/-- At a point of an open end disc the cylinder goes on both ways in every horizontal direction. -/
theorem eventually_mem_cylinder {x : ℂ × ℝ} (hx : x ∈ endDiscs) (w : ℂ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x + t • (w, (0 : ℝ)) ∈ cylinder := by
  have hc : ContinuousAt (fun t : ℝ => x.1 + t • w) 0 := by fun_prop
  refine (hc.eventually (isOpen_ball.mem_nhds (?_ : _ ∈ ball (0 : ℂ) 1))).mono fun t ht =>
    ⟨ball_subset_closedBall ht, ?_⟩
  · show x.1 + (0 : ℝ) • w ∈ ball (0 : ℂ) 1
    rw [zero_smul, add_zero]
    exact hx.1
  · have h2 : (x + t • (w, (0 : ℝ))).2 = x.2 := by simp
    rw [h2]
    rcases hx.2 with h | h <;> rw [h] <;> simp

/-- No point of an open end disc goes to the edge of an end disc. -/
theorem norm_fst_ne_one (hh : IsCylinderDiffeomorphism h) {x : ℂ × ℝ} (hx : x ∈ endDiscs)
    (h2 : (h x).2 = 0 ∨ (h x).2 = 1) : ‖(h x).1‖ ≠ 1 := fun h1 => by
  obtain ⟨D, hD⟩ := hh.exists_hasFDerivWithinAt (endDiscs_subset_cylinder hx)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (innerₛₗ ℝ (Complex.I * (h x).1)) ∘ₗ (LinearMap.fst ℝ ℂ ℝ) ∘ₗ
      (D : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ₗ LinearMap.inl ℝ ℂ ℝ) (by simp [Complex.finrank_real_complex]))
  have ht := hh.tangent hD (eventually_mem_cylinder hx w)
  have hi : inner ℝ (Complex.I * (h x).1) (D (w, 0)).1 = 0 := hw
  have hr : inner ℝ (h x).1 (D (w, 0)).1 = 0 := ht.2 h1
  have h0 : (D (w, 0)).2 = 0 := ht.1 h2
  have hn : (h x).1.re * (h x).1.re + (h x).1.im * (h x).1.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.mul_im] at hi hr
  have hz : (D (w, 0)).1 = 0 := Complex.ext
    (by
      simp only [Complex.zero_re]
      linear_combination (-(D (w, 0)).1.re) * hn + (h x).1.re * hr - (h x).1.im * hi)
    (by
      simp only [Complex.zero_im]
      linear_combination (-(D (w, 0)).1.im) * hn + (h x).1.im * hr + (h x).1.re * hi)
  have hD0 : D (w, 0) = 0 := Prod.ext hz h0
  exact hw0 (congrArg Prod.fst ((map_eq_zero_iff D D.injective).1 hD0))

/-- At a point of an open end disc that goes to an end disc, only the horizontal velocities go to
horizontal ones. -/
theorem snd_ne_zero (hh : IsCylinderDiffeomorphism h) {x : ℂ × ℝ} (hx : x ∈ endDiscs)
    (h2 : (h x).2 = 0 ∨ (h x).2 = 1) {D : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ}
    (hD : HasFDerivWithinAt h (D : ℂ × ℝ →L[ℝ] ℂ × ℝ) cylinder x) {v : ℂ × ℝ} (hv : v.2 ≠ 0) :
    (D v).2 ≠ 0 := fun h0 => by
  have hw : ∀ w : ℂ, (D (w, 0)).2 = 0 := fun w =>
    (hh.tangent hD (eventually_mem_cylinder hx w)).1 h2
  have ha : ∀ u : ℂ × ℝ, (D u).2 = 0 := fun u => by
    have hu : u = (u.1 - (u.2 / v.2) • v.1, 0) + (u.2 / v.2) • v := Prod.ext (by simp)
      (by simp [hv])
    rw [hu, map_add, map_smul, Prod.snd_add, Prod.smul_snd, hw, h0, smul_zero, add_zero]
  have := ha (D.symm (0, 1))
  simp at this

end IsCylinderDiffeomorphism

/-- **An isotopy of the cylinder from the identity keeps each of the two open end discs.** -/
theorem mem_endDiscs_of_isotopy {H : (ℂ × ℝ) × ℝ → ℂ × ℝ}
    (hH : ContinuousOn H (cylinder ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u))
    (hid : ∀ x ∈ cylinder, H (x, 0) = x) {x : ℂ × ℝ} (hx : x ∈ endDiscs) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : H (x, u) ∈ endDiscs ∧ (H (x, u)).2 = x.2 := by
  have hxc := endDiscs_subset_cylinder hx
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, H (x, s) ∈ cylinder := fun s hs => (hdiff s hs).2.1 hxc
  -- the points of the boundary that are near the end disc of the point, and the others
  set U : Set (ℂ × ℝ) := {p | 2 * |p.2 - x.2| < 1 - ‖p.1‖}
  set V : Set (ℂ × ℝ) := {p | 1 - ‖p.1‖ < 2 * |p.2 - x.2|}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hV : IsOpen V := isOpen_lt (by fun_prop) (by fun_prop)
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, H (x, s) ∉ openCylinder := fun s hs h =>
    notMem_endDiscs_of_mem_openCylinder (((hdiff s hs).mem_openCylinder_iff hxc).1 h) hx
  have hcov : (fun s => H (x, s)) '' Icc 0 1 ⊆ U ∪ V := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 (hmem s hs).1
    have h2 := (hmem s hs).2
    by_cases he : (H (x, s)).2 = 0 ∨ (H (x, s)).2 = 1
    · have hlt := lt_of_le_of_ne h1 ((hdiff s hs).norm_fst_ne_one hx he)
      by_cases hk : (H (x, s)).2 = x.2
      · exact Or.inl (by simpa [U, hk] using hlt)
      · refine Or.inr ?_
        have hk1 : |(H (x, s)).2 - x.2| = 1 := by
          rcases he with he | he <;> rcases hx.2 with hx2 | hx2 <;> rw [he, hx2] at hk ⊢ <;>
            simp at hk ⊢
        show 1 - ‖(H (x, s)).1‖ < 2 * |(H (x, s)).2 - x.2|
        rw [hk1]
        linarith [norm_nonneg (H (x, s)).1]
    · rw [not_or] at he
      have hn : ‖(H (x, s)).1‖ = 1 := le_antisymm h1 (not_lt.1 fun hlt => hbd s hs
        ⟨mem_ball_zero_iff.2 hlt, lt_of_le_of_ne h2.1 (Ne.symm he.1), lt_of_le_of_ne h2.2 he.2⟩)
      refine Or.inr ?_
      show 1 - ‖(H (x, s)).1‖ < 2 * |(H (x, s)).2 - x.2|
      have hk : (H (x, s)).2 - x.2 ≠ 0 := by
        rcases hx.2 with hx2 | hx2 <;> rw [hx2]
        exacts [by simpa using he.1, sub_ne_zero.2 he.2]
      rw [hn, sub_self]
      positivity
  have hc : ContinuousOn (fun s => H (x, s)) (Icc 0 1) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hxc, hs⟩
  have hsub := (isPreconnected_Icc.image _ hc).subset_left_of_subset_union hU hV
    (Set.disjoint_left.2 fun p hp hp' =>
      lt_asymm (show 2 * |p.2 - x.2| < 1 - ‖p.1‖ from hp) hp') hcov
    ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), by
      show 2 * |(H (x, 0)).2 - x.2| < 1 - ‖(H (x, 0)).1‖
      rw [hid x hxc, sub_self, abs_zero, mul_zero, sub_pos]
      exact mem_ball_zero_iff.1 hx.1⟩
  have hin : 2 * |(H (x, u)).2 - x.2| < 1 - ‖(H (x, u)).1‖ := hsub (mem_image_of_mem _ hu)
  have h1 : ‖(H (x, u)).1‖ < 1 := by linarith [abs_nonneg ((H (x, u)).2 - x.2)]
  have h2 : (H (x, u)).2 = 0 ∨ (H (x, u)).2 = 1 := by
    by_contra he
    rw [not_or] at he
    exact hbd u hu ⟨mem_ball_zero_iff.2 h1, lt_of_le_of_ne (hmem u hu).2.1 (Ne.symm he.1),
      lt_of_le_of_ne (hmem u hu).2.2 he.2⟩
  refine ⟨⟨mem_ball_zero_iff.2 h1, h2⟩, ?_⟩
  by_contra hk
  have hk1 : |(H (x, u)).2 - x.2| = 1 := by
    rcases h2 with he | he <;> rcases hx.2 with hx2 | hx2 <;> rw [he, hx2] at hk ⊢ <;>
      simp at hk ⊢
  rw [hk1] at hin
  linarith [norm_nonneg (H (x, u)).1]

end Knot.BalancedTangle
