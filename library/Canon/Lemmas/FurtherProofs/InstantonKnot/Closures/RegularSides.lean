/-
The two sides of a regular fibre, and maps to the circle with one fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Mathlib.Analysis.Calculus.Implicit

/-!
# Maps to the circle with one regular fibre

Near a regular point the zero set of a function has two connected sides.  So another function with
the same zeros that takes both signs has the sign of the first one there, or the opposite sign.  Two
maps to the circle with one fibre and the same signs next to it have one class.

## Main results

* `InstantonKnot.exists_isConnected_sides`
* `InstantonKnot.eventually_sign_eq`
* `InstantonKnot.SameClassOn.of_sign`
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherProofs.PropertyP (neg_mem_slitPlane)

namespace FurtherProofs.InstantonKnot

/-- **The two sides of the zero set** of a function are connected near a regular point. -/
theorem exists_isConnected_sides {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] {f : Y → ℝ} {y : Y}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y) (hy : f y = 0)
    (hd : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y ≠ 0) {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ N ⊆ U, N ∈ 𝓝 y ∧ IsConnected (N ∩ {z | 0 < f z}) ∧ IsConnected (N ∩ {z | f z < 0}) := by
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) y
  have hyφ : y ∈ φ.source := mem_chart_source _ y
  set g : EuclideanSpace ℝ (Fin n) → ℝ := f ∘ φ.symm with hg
  have hsymm : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ.symm (φ y) :=
    (contMDiffOn_chart_symm _ (φ.map_source hyφ)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hyφ))
  have hgc : ContDiffAt ℝ ∞ g (φ y) := by
    refine ContMDiffAt.contDiffAt (ContMDiffAt.comp (φ y) ?_ hsymm)
    rwa [φ.left_inv hyφ]
  have hne : fderiv ℝ g (φ y) ≠ 0 := fun h0 => hd (by
    have h1 : f =ᶠ[𝓝 y] g ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hyφ] with z hz
      exact (congrArg f (φ.left_inv hz)).symm
    have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ y :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hyφ
        (n := ∞)).mdifferentiableAt (by simp)
    rw [h1.mfderiv_eq, mfderiv_comp y (hgc.differentiableAt (by simp)).mdifferentiableAt hφ,
      mfderiv_eq_fderiv, h0]
    exact ContinuousLinearMap.zero_comp _)
  have hs : HasStrictFDerivAt g (fderiv ℝ g (φ y)) (φ y) := hgc.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ g (φ y)).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective_iff_ne_zero.2 fun h => hne (ContinuousLinearMap.coe_injective h))
  let χ := φ.trans (hs.implicitToOpenPartialHomeomorph g _ hr)
  have hyχ : y ∈ χ.source := ⟨hyφ, hs.mem_implicitToOpenPartialHomeomorph_source hr⟩
  have hχ : ∀ z ∈ χ.source, (χ z).1 = f z := fun z hz => by
    show (hs.implicitToOpenPartialHomeomorph g _ hr (φ z)).1 = f z
    rw [HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst, hg, Function.comp_apply,
      φ.left_inv hz.1]
  -- a small product in the chart
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 (χ.isOpen_inter_preimage_symm isOpen_interior)
    (χ y) ⟨χ.map_source hyχ, by
      rw [mem_preimage, χ.left_inv hyχ]
      exact mem_interior_iff_mem_nhds.2 hU⟩
  set B := Metric.ball (χ y) r
  have hB : B ⊆ χ.target := hball.trans inter_subset_left
  have hfst : ∀ q ∈ B, f (χ.symm q) = q.1 := fun q hq => by
    rw [← hχ _ (χ.map_target (hB hq)), χ.right_inv (hB hq)]
  have h0 : (χ y).1 = 0 := (hχ y hyχ).trans hy
  have side : ∀ (T : Set ℝ), Convex ℝ T → ∀ t ∈ T, |t| < r →
      IsConnected (χ.symm '' B ∩ f ⁻¹' T) := fun T hT t ht htr => by
    have h1 : χ.symm '' B ∩ f ⁻¹' T = χ.symm '' (B ∩ Prod.fst ⁻¹' T) := by
      rw [← image_inter_preimage]
      refine congrArg _ (Set.ext fun q => and_congr_right fun hq => ?_)
      rw [mem_preimage, mem_preimage, hfst q hq, mem_preimage]
    have h2 : Convex ℝ (B ∩ Prod.fst ⁻¹' T) :=
      (convex_ball _ _).inter (hT.linear_preimage (LinearMap.fst ℝ ℝ _))
    rw [h1]
    refine ⟨⟨_, mem_image_of_mem _ ⟨(?_ : (t, (χ y).2) ∈ B), ht⟩⟩, h2.isPreconnected.image _
      (χ.continuousOn_symm.mono (inter_subset_left.trans hB))⟩
    rw [Metric.mem_ball, Prod.dist_eq, h0, dist_self, Real.dist_eq, sub_zero]
    exact max_lt htr hr0
  refine ⟨χ.symm '' B, ?_, (χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hB).mem_nhds
    ⟨χ y, Metric.mem_ball_self hr0, χ.left_inv hyχ⟩, side (Ioi 0) (convex_Ioi 0) (r / 2) ?_ ?_,
    side (Iio 0) (convex_Iio 0) (-(r / 2)) ?_ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact interior_subset (hball hq).2
  · exact half_pos hr0
  · rw [abs_of_pos (half_pos hr0)]
    exact half_lt_self hr0
  · exact neg_lt_zero.2 (half_pos hr0)
  · rw [abs_neg, abs_of_pos (half_pos hr0)]
    exact half_lt_self hr0

/-- **The sign near a fibre.** A function with the same zeros as `f` that takes both signs has the
sign of `f` or the opposite one, when the two sides of the zero set are connected. -/
theorem eventually_sign_eq {P : Type*} [TopologicalSpace P] {f g : P → ℝ} (hg : Continuous g)
    {p : P} (h0 : ∀ᶠ x in 𝓝 p, f x = 0 ↔ g x = 0)
    (hf : ∀ W ∈ 𝓝 p, ∃ N ⊆ W, N ∈ 𝓝 p ∧ IsPreconnected (N ∩ {x | 0 < f x}) ∧
      IsPreconnected (N ∩ {x | f x < 0}))
    (hg' : ∀ W ∈ 𝓝 p, (∃ x ∈ W, 0 < g x) ∧ ∃ x ∈ W, g x < 0) :
    (∀ᶠ x in 𝓝 p, SignType.sign (g x) = SignType.sign (f x)) ∨
      ∀ᶠ x in 𝓝 p, SignType.sign (g x) = -SignType.sign (f x) := by
  obtain ⟨N, hN0, hN, hpos, hneg⟩ := hf _ h0
  have key : ∀ S : Set P, IsPreconnected S → (∀ x ∈ S, g x ≠ 0) →
      (∀ x ∈ S, 0 < g x) ∨ ∀ x ∈ S, g x < 0 := fun S hS h => by
    by_contra! hcon
    obtain ⟨⟨a, ha, hga⟩, b, hb, hgb⟩ := hcon
    obtain ⟨c, hc, hgc⟩ := hS.intermediate_value ha hb hg.continuousOn ⟨hga, hgb⟩
    exact h c hc hgc
  obtain ⟨⟨a, ha, hga⟩, b, hb, hgb⟩ := hg' N hN
  have hzero : ∀ x ∈ N, f x = 0 → g x = 0 := fun x hx => (hN0 hx).1
  rcases key _ hpos fun x hx h => hx.2.ne' ((hN0 hx.1).2 h) with h | h <;>
    rcases key _ hneg fun x hx h => hx.2.ne ((hN0 hx.1).2 h) with h' | h'
  · rcases lt_trichotomy (f b) 0 with h2 | h2 | h2
    exacts [absurd (h' b ⟨hb, h2⟩) hgb.not_gt, absurd (hzero b hb h2) hgb.ne,
      absurd (h b ⟨hb, h2⟩) hgb.not_gt]
  · refine .inl (mem_of_superset hN fun x hx => ?_)
    rcases lt_trichotomy (f x) 0 with h2 | h2 | h2
    · exact (sign_neg (h' x ⟨hx, h2⟩)).trans (sign_neg h2).symm
    · exact congrArg _ ((hzero x hx h2).trans h2.symm)
    · exact (sign_pos (h x ⟨hx, h2⟩)).trans (sign_pos h2).symm
  · refine .inr (mem_of_superset hN fun x hx => ?_)
    rcases lt_trichotomy (f x) 0 with h2 | h2 | h2
    · exact (sign_pos (h' x ⟨hx, h2⟩)).trans (by rw [sign_neg h2]; rfl)
    · show SignType.sign (g x) = -SignType.sign (f x)
      rw [hzero x hx h2, h2, sign_zero]
      rfl
    · exact (sign_neg (h x ⟨hx, h2⟩)).trans (by rw [sign_pos h2])
  · rcases lt_trichotomy (f a) 0 with h2 | h2 | h2
    exacts [absurd (h' a ⟨ha, h2⟩) hga.not_gt, absurd (hzero a ha h2) hga.ne',
      absurd (h a ⟨ha, h2⟩) hga.not_gt]

/-- Near `1` a point of the circle is `1` if it is real. -/
theorem eq_one_iff_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (h : 0 < z.re) : z = 1 ↔ z.im = 0 := by
  refine ⟨fun h => by rw [h, Complex.one_im], fun h0 => Complex.ext ?_ h0⟩
  have := Complex.sq_norm_sub_sq_im z
  rw [hz, h0] at this
  rw [Complex.one_re]
  nlinarith

/-- Maps to the circle with one fibre and the same signs next to it have one class. -/
theorem SameClassOn.of_sign {X : Type*} [TopologicalSpace X] {s : Set X} {θ η : X → ℂ}
    (hθ : Continuous θ) (h1 : ∀ x, ‖θ x‖ = 1) (hη : Continuous η) (h1' : ∀ x, ‖η x‖ = 1)
    (h : ∀ x ∈ s, θ x = 1 ↔ η x = 1)
    (hs : ∀ x ∈ s, θ x = 1 → ∀ᶠ z in 𝓝 x, SignType.sign (η z).im = SignType.sign (θ z).im) :
    SameClassOn s θ η := by
  have hexp {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (Complex.arg (-z) * Complex.I) = -z := by
    have := Complex.norm_mul_exp_arg_mul_I (-z)
    rwa [norm_neg, hz, Complex.ofReal_one, one_mul] at this
  refine ⟨fun x => Complex.arg (-η x) - Complex.arg (-θ x),
    fun x hx => ContinuousAt.continuousWithinAt ?_, fun x _ => ?_⟩
  · by_cases hx1 : θ x = 1
    · have hη1 := (h x hx).1 hx1
      have hc {ζ : X → ℂ} (hζ : Continuous ζ) (h1 : ζ x = 1) :
          ContinuousAt (fun x => Complex.arg (ζ x)) x :=
        ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (by simp [h1]))
          hζ.continuousAt
      have hre {ζ : X → ℂ} (hζ : Continuous ζ) (h1 : ζ x = 1) : ∀ᶠ z in 𝓝 x, 0 < (ζ z).re :=
        continuousAt_const.eventually_lt (Complex.continuous_re.comp hζ).continuousAt (by simp [h1])
      refine ((hc hη hη1).sub (hc hθ hx1)).congr ?_
      filter_upwards [hs x hx hx1, hre hθ hx1, hre hη hη1] with z hz hz1 hz2
      rw [Pi.sub_apply]
      rcases lt_trichotomy (θ z).im 0 with h0 | h0 | h0
      · rw [sign_neg h0, sign_eq_neg_one_iff] at hz
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h0, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
        ring
      · rw [h0, sign_zero, sign_eq_zero_iff] at hz
        rw [(eq_one_iff_im_eq_zero (h1 z) hz1).2 h0, (eq_one_iff_im_eq_zero (h1' z) hz2).2 hz]
        ring
      · rw [sign_pos h0, sign_eq_one_iff] at hz
        rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h0, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
        ring
    · have hc {ζ : X → ℂ} (hζ : Continuous ζ) (h1 : ‖ζ x‖ = 1) (h2 : ζ x ≠ 1) :
          ContinuousAt (fun x => Complex.arg (-ζ x)) x :=
        ContinuousAt.comp (g := Complex.arg) (f := fun x => -ζ x)
          (Complex.continuousAt_arg (neg_mem_slitPlane h1 h2)) hζ.neg.continuousAt
      exact (hc hη (h1' x) fun h2 => hx1 ((h x hx).2 h2)).sub (hc hθ (h1 x) hx1)
  · have h0 : θ x ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp (h1' x), hexp (h1 x), neg_div_neg_eq,
      mul_div_cancel₀ _ h0]

end FurtherProofs.InstantonKnot
