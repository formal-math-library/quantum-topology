/-
Pushing a part of a strip over a ring.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Site
import Canon.Lemmas.Skein.StripBands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing a strip over a ring

A part of the straight strip of a site is lifted in the plane, so that it passes above the ring
instead of below.  Maps into the link are moved along with the strip, and stay smooth immersions.

## Main definitions

* `FurtherNotions.RelativeHandlebody.lift`: the height of the lift over each point of the line.
* `FurtherNotions.RelativeHandlebody.push`: the map of the plane that lifts the points, with weights
  that depend on their heights.
* `FurtherNotions.RelativeHandlebody.move`: the same motion, read in the manifold.

## Main results

* `FurtherNotions.RelativeHandlebody.IsSite.exists_local_move`: maps into the link are moved smoothly.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The height of the lift: `8` over `[-3, 3]` and `0` outside `[-9 / 2, 9 / 2]`. -/
def lift (x : ℝ) : ℝ :=
  8 * Real.smoothTransition ((81 - 4 * x ^ 2) / 45)

/-- The height of the lift is `8` over `[-3, 3]`. -/
theorem lift_of_abs_le {x : ℝ} (hx : |x| ≤ 3) : lift x = 8 := by
  have h1 := abs_le.1 hx
  rw [lift, Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]

/-- The height of the lift is `0` outside `[-9 / 2, 9 / 2]`. -/
theorem lift_of_le_abs {x : ℝ} (hx : 9 / 2 ≤ |x|) : lift x = 0 := by
  have h1 : (9 / 2) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    gcongr
  rw [lift, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The height of the lift is nowhere negative. -/
theorem lift_nonneg (x : ℝ) : 0 ≤ lift x :=
  mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)

/-- The height of the lift is at most `8`. -/
theorem lift_le (x : ℝ) : lift x ≤ 8 := by
  have := Real.smoothTransition.le_one ((81 - 4 * x ^ 2) / 45)
  rw [lift]
  linarith

/-- The height of the lift is a smooth function. -/
theorem contDiff_lift : ContDiff ℝ ∞ lift :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const _))

/-- The map that lifts the points of the plane, each with the weight of its height. -/
def push (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, z.im + lift z.re * u z.im⟩

variable {u : ℝ → ℝ}

/-- A push fixes the points with real part at least `9 / 2` in absolute value. -/
theorem push_of_le_abs {z : ℂ} (hz : 9 / 2 ≤ |z.re|) : push u z = z := by
  rw [push, lift_of_le_abs hz, zero_mul, add_zero]

/-- A push whose weight does not decrease with the height is injective. -/
theorem injective_push (hm : Monotone u) : Injective (push u) := fun z w hzw => by
  obtain ⟨hre, him⟩ := Complex.mk.inj hzw
  rw [hre] at him
  refine Complex.ext hre ?_
  rcases lt_trichotomy z.im w.im with hlt | heq | hlt
  · nlinarith [hm hlt.le, lift_nonneg w.re]
  · exact heq
  · nlinarith [hm hlt.le, lift_nonneg w.re]

/-- A push written with the continuous linear coordinates of the plane. -/
theorem push_eq (u : ℝ → ℝ) : push u = fun z => Complex.equivRealProdCLM.symm
    (Complex.reCLM z, Complex.imCLM z + lift (Complex.reCLM z) * u (Complex.imCLM z)) := by
  funext z
  rw [Complex.equivRealProdCLM_symm_apply, push, Complex.mk_eq_add_mul_I]
  rfl

/-- A push with smooth weight is smooth. -/
theorem contDiff_push (hh : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (push u) := by
  rw [push_eq]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk
    (Complex.imCLM.contDiff.add ((contDiff_lift.comp Complex.reCLM.contDiff).mul
      (hh.comp Complex.imCLM.contDiff))))

/-- A push with smooth weight that does not decrease is an immersion. -/
theorem injective_fderiv_push (hh : ContDiff ℝ ∞ u) (hm : Monotone u) (z : ℂ) :
    Injective (fderiv ℝ (push u) z) := by
  have h1 := ((contDiff_lift.differentiable (by simp) z.re).hasDerivAt).comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt
  have h2 := ((hh.differentiable (by simp) z.im).hasDerivAt).comp_hasFDerivAt z
    Complex.imCLM.hasFDerivAt
  have h3 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    (Complex.reCLM.hasFDerivAt.prodMk (Complex.imCLM.hasFDerivAt.add (h1.mul h2)))
  have h4 := h3.fderiv
  rw [push_eq]
  refine (congrArg (fun D : ℂ →L[ℝ] ℂ => Injective D) h4).mpr
    (Complex.equivRealProdCLM.symm.injective.comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_))
  obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
  have hre : v.re = 0 := hv1
  have him : v.im + (lift z.re * (deriv u z.im * v.im) + u z.im * (deriv lift z.re * v.re)) = 0 :=
    hv2
  have hpos : 0 ≤ lift z.re * deriv u z.im := mul_nonneg (lift_nonneg _) hm.deriv_nonneg
  refine Complex.ext hre ?_
  have h5 : v.im * (1 + lift z.re * deriv u z.im) = 0 := by
    rw [hre] at him
    linear_combination him
  exact (mul_eq_zero.1 h5).resolve_right (by linarith)

/-- A push lifts the points of the block, but not out of the disc. -/
theorem push_mem_ball {z : ℂ} (hz : z ∈ block) (h0 : 0 ≤ u z.im) (h1 : u z.im ≤ 1) :
    push u z ∈ ball (0 : ℂ) 7 := by
  have h2 := abs_le.1 hz.2.out
  have h3 := mul_le_mul (lift_le z.re) h1 h0 (by norm_num)
  have h4 := mul_nonneg (lift_nonneg z.re) h0
  refine mem_ball_of_abs_le hz.1 (abs_le.2 ?_)
  show -(9 / 2) ≤ z.im + lift z.re * u z.im ∧ z.im + lift z.re * u z.im ≤ 9 / 2
  constructor <;> linarith

/-- The points pushed with full weight avoid the ring and the hole. -/
theorem two_lt_norm_push {z : ℂ} (hz : z ∈ block) (h1 : u z.im = 1) : 2 < ‖push u z‖ := by
  rcases le_or_gt |z.re| 3 with h3 | h3
  · have h2 := abs_le.1 hz.2.out
    have h4 := Complex.abs_im_le_norm (push u z)
    have h5 : (push u z).im = z.im + 8 := by
      show z.im + lift z.re * u z.im = _
      rw [lift_of_abs_le h3, h1, mul_one]
    rw [h5, abs_le] at h4
    linarith [h4.2]
  · have h4 : |z.re| ≤ ‖push u z‖ := Complex.abs_re_le_norm (push u z)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : ℂ → M}
  {U : Set ℂ} {R L : Set M} {f : ℂ → ℂ}

open scoped Classical in
/-- The map of the manifold that moves the images of the points of the block by the map `f` of the
plane. -/
def move (e : ℂ → M) (f : ℂ → ℂ) (x : M) : M :=
  if x ∈ e '' block then e (f (invFunOn e block x)) else x

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The image of a point of the block moves as the point does in the plane. -/
theorem move_apply (hi : InjOn e block) {z : ℂ} (hz : z ∈ block) : move e f (e z) = e (f z) := by
  have h1 : e z ∈ e '' block := mem_image_of_mem e hz
  rw [move, if_pos h1, hi (invFunOn_mem h1) hz (invFunOn_eq h1)]

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Points outside the image of the block do not move. -/
theorem move_of_notMem {x : M} (hx : x ∉ e '' block) : move e f x = x :=
  if_neg hx

namespace IsSite

/-- The block lies in the disc of radius `7` without the open disc of radius `1`. -/
theorem block_subset_region : block ⊆ closedBall (0 : ℂ) 7 \ ball 0 1 := fun _ hz =>
  (region_inter_lane.symm.subset ⟨ball_subset_closedBall (block_subset hz), hz.2⟩).1

variable (h : IsSite I e U R L)

include h

/-- **Maps into the link are moved smoothly.**  Let `g` be an immersion of a vector space into the
manifold, with values in the link on a set `s`.  After the motion it agrees near each point of `s`,
on `s`, with an immersion. -/
theorem exists_local_move [IsManifold I ∞ M] [T2Space M] (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ z, Injective (fderiv ℝ f z)) (hfx : ∀ z : ℂ, 9 / 2 ≤ |z.re| → f z = z) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → M} {v : V} {W s : Set V} (hW : IsOpen W)
    (hv : v ∈ W) (hvs : v ∈ s) (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g W)
    (hgd : Injective (mfderiv 𝓘(ℝ, V) I g v)) (hs : UniqueDiffWithinAt ℝ s v)
    (hgs : MapsTo g s L) (hfU : ∀ z ∈ block, e z = g v → f z ∈ U) :
    ∃ O ∈ 𝓝 v, ∃ G : V → M, ContMDiffOn 𝓘(ℝ, V) I ∞ G O ∧ (∀ w ∈ O ∩ s, move e f (g w) = G w) ∧
      Injective (mfderiv 𝓘(ℝ, V) I G v) := by
  have hi : InjOn e block := h.injOn.mono (block_subset_region.trans h.subset)
  by_cases hgv : g v ∈ e '' block
  · obtain ⟨z, hz, hzv⟩ := hgv
    obtain ⟨r, O, hO, hzO, hr, hrz, hrO⟩ := h.exists_chart
      ⟨block_subset hz, (block_subset_region hz).2⟩
    rw [hzv] at hzO hrz
    have hW₁ : IsOpen (W ∩ g ⁻¹' O) := hg.continuousOn.isOpen_inter_preimage hW hO
    set θ : V → ℂ := fun w => r (g w) with hθdef
    have hθ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ θ (W ∩ g ⁻¹' O) :=
      hr.comp (hg.mono inter_subset_left) fun w hw => hw.2
    have hθv : θ v = z := hrz
    set P : Set ℂ := f ⁻¹' U ∩ {w : ℂ | 2 < ‖w‖}
    have hP : IsOpen P :=
      (h.isOpen.preimage hf.continuous).inter (isOpen_lt continuous_const continuous_norm)
    have hW₂ := hθ.continuousOn.isOpen_inter_preimage hW₁ hP
    have hv₂ : v ∈ W ∩ g ⁻¹' O ∩ θ ⁻¹' P := ⟨⟨hv, hzO⟩, by
      show θ v ∈ P
      rw [hθv]
      exact ⟨hfU z hz hzv, by
        show 2 < ‖z‖
        linarith [seven_halves_le_norm hz.2]⟩⟩
    have hG : ContMDiffOn 𝓘(ℝ, V) I ∞ (fun w => e (f (θ w))) (W ∩ g ⁻¹' O ∩ θ ⁻¹' P) :=
      h.contMDiffOn.comp (hf.contMDiff.comp_contMDiffOn (hθ.mono inter_subset_left))
        fun w hw => hw.2.1
    refine ⟨_, hW₂.mem_nhds hv₂, fun w => e (f (θ w)), hG, fun w hw => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hrO _ hw.1.1.2 (hgs hw.2)
      have h3 : θ w ∈ lane := h1.2.resolve_left fun h4 => by
        have h5 := h4.1
        rw [mem_closedBall_zero_iff] at h5
        have h6 : 2 < ‖θ w‖ := hw.1.2.2
        linarith
      show move e f (g w) = e (f (θ w))
      by_cases hb : |(θ w).re| ≤ 5
      · conv_lhs => rw [← h2]
        exact move_apply hi ⟨hb, h3⟩
      · rw [hfx (θ w) (by linarith), h2]
        refine move_of_notMem ?_
        rintro ⟨z', hz', h4⟩
        have h5 : z' = θ w :=
          h.injOn (h.subset (block_subset_region hz')) (h.subset h1.1) (h4.trans h2.symm)
        exact hb (h5 ▸ hz'.1)
    · have hdθ : DifferentiableAt ℝ θ v :=
        ((hθ.contMDiffAt (hW₁.mem_nhds ⟨hv, hzO⟩)).contDiffAt).differentiableAt (by simp)
      have hzU : z ∈ U := h.subset (block_subset_region hz)
      have hdf : DifferentiableAt ℝ f (θ v) := hf.differentiable (by simp) _
      have hinj := injective_fderiv_of_comp hs hvs (f := e) (θ := θ) (g := g)
        (by rw [hθv]; exact (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hzU)).mdifferentiableAt
              (by simp)) hdθ ((hg.contMDiffAt (hW.mem_nhds hv)).mdifferentiableAt (by simp)) (by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (hW₁.mem_nhds ⟨hv, hzO⟩), self_mem_nhdsWithin]
            with w hw hws
          exact (hrO _ hw.2 (hgs hws)).2) hgd
      have hfv : f (θ v) ∈ U := hv₂.2.1
      have h1 := mfderiv_comp v (I' := 𝓘(ℝ, ℂ)) (g := e) (f := f ∘ θ)
        ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hfv)).mdifferentiableAt (by simp))
        (hdf.comp v hdθ).mdifferentiableAt
      rw [mfderiv_eq_fderiv, fderiv_comp v hdf hdθ] at h1
      show Injective (mfderiv 𝓘(ℝ, V) I (e ∘ f ∘ θ) v)
      rw [h1]
      exact (h.injective_mfderiv _ hfv).comp ((hfd _).comp hinj)
  · have hcl : IsClosed (e '' block) := (isCompact_block.image_of_continuousOn
      (h.contMDiffOn.continuousOn.mono (block_subset_region.trans h.subset))).isClosed
    exact ⟨W ∩ g ⁻¹' (e '' block)ᶜ, (hg.continuousOn.isOpen_inter_preimage hW
      hcl.isOpen_compl).mem_nhds ⟨hv, hgv⟩, g, hg.mono inter_subset_left,
      fun w hw => move_of_notMem hw.1.2, hgd⟩

end IsSite

end FurtherNotions.RelativeHandlebody

end
