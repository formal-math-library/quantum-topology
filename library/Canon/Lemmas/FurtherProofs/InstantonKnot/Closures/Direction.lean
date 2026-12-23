/-
Directions in which a closed curve crosses a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# Directions of closed curves

A closed curve that is transverse to a surface can be directed, and then it crosses the surface with
signs.  If each circle of the curve crosses the surface at most once, these signs can be prescribed.

## Main results

* `InstantonKnot.exists_hasDirection`: directions exist.
* `InstantonKnot.hasDirection_of_forall_eq`: they can be prescribed.
-/

open scoped Manifold ContDiff
open Set Function Topology
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {w : Set Y}
  {θ : Y → ℂ} {ε : Y → ℝ}

/-- The crossings of a directed curve have a direction. -/
theorem HasDirection.ne_zero (h : HasDirection w θ ε) {y : Y} (hy : y ∈ w) (h1 : θ y = 1) :
    ε y ≠ 0 := by
  obtain ⟨n, c, hc, h⟩ := h
  obtain ⟨k, z, rfl⟩ := mem_iUnion.1 (hc.eq_iUnion ▸ hy)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact left_ne_zero_of_mul (h k t h1).ne'

/-- Over `1` the angular form along a circle is the speed of the imaginary part. -/
theorem angularForm_circle_eq (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (c : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯)
    {t : ℝ} (h1 : θ (c (Circle.exp t)) = 1) :
    Manifold.angularForm (𝓡 3) θ (c (Circle.exp t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) =
      (2 * Real.pi)⁻¹ * (deriv (fun s => θ (c (Circle.exp s))) t).im := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s) :=
    c.contMDiff.comp contMDiff_circleExp
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (c (Circle.exp t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) =
        deriv (fun s => θ (c (Circle.exp s))) t := by
    refine (DFunLike.congr_fun (mfderiv_comp t (hθ.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) t)) (1 : ℝ)).symm.trans ?_
    rw [mfderiv_eq_fderiv, (((hθ.comp hc).contDiff.differentiable
      (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    exact one_smul ℝ _
  refine (congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ *
    (starRingEnd ℂ (θ (c (Circle.exp t))) * a).im) h2).trans ?_
  rw [h1, map_one, one_mul]

/-- The speed along a circle depends only on the point of the circle. -/
theorem deriv_circle_eq (g : Circle → ℂ) {s t : ℝ} (h : Circle.exp s = Circle.exp t) :
    deriv (fun r => g (Circle.exp r)) s = deriv (fun r => g (Circle.exp r)) t := by
  have h1 : (fun r => g (Circle.exp (r + (s - t)))) = fun r => g (Circle.exp r) :=
    funext fun r => by rw [Circle.exp_add, Circle.exp_sub, h, div_self', mul_one]
  have h2 := deriv_comp_add_const (fun r => g (Circle.exp r)) (s - t) t
  rw [add_sub_cancel, h1] at h2
  exact h2.symm

/-- **A closed curve that is transverse to a surface can be directed.** -/
theorem exists_hasDirection [IsManifold (𝓡 3) ∞ Y] (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (h : IsTransverseCurve (𝓡 3) θ w) : ∃ ε, HasDirection w θ ε := by
  obtain ⟨n, c, hc, hd, hw, ht⟩ := h
  have key : ∀ y, ∃ e : ℝ, ∀ k t, c k (Circle.exp t) = y →
      (deriv (fun s => θ (c k (Circle.exp s))) t).im = e := fun y => by
    by_cases hy : ∃ k t, c k (Circle.exp t) = y
    · obtain ⟨k, t, rfl⟩ := hy
      refine ⟨(deriv (fun s => θ (c k (Circle.exp s))) t).im, fun l s h => ?_⟩
      obtain rfl : l = k := by_contra fun hlk =>
        disjoint_left.1 (hd hlk) (mem_range_self (Circle.exp s)) ⟨Circle.exp t, h.symm⟩
      rw [deriv_circle_eq (fun z => θ (c l z)) ((hc l).injective h)]
    · exact ⟨0, fun k t h => absurd ⟨k, t, h⟩ hy⟩
  choose ε hε using key
  refine ⟨ε, n, c, ⟨hc, hd, hw, fun k t => (ht k t).1⟩, fun k t h1 => ?_⟩
  have h2 := (ht k t).2 h1
  rw [angularForm_circle_eq hθ (c k) h1] at h2 ⊢
  rw [← hε _ k t rfl, mul_left_comm]
  exact mul_pos (by positivity) (mul_self_pos.2 (right_ne_zero_of_mul h2))

/-- A circle is run through backwards. -/
theorem exists_reverse (c : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯) : ∃ d : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯,
    (∀ z, d z = c z⁻¹) ∧ ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => d (Circle.exp s)) t (1 : ℝ) =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) (-t) (1 : ℝ) := by
  refine ⟨⟨fun z => c z⁻¹, c.contMDiff.comp (contMDiff_inv (𝓡 1) ∞)⟩, fun z => rfl, fun t => ?_⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s) :=
    c.contMDiff.comp contMDiff_circleExp
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t (-ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id t).neg.hasMFDerivAt
  have h2 := (((hc.mdifferentiable (by simp) (-t)).hasMFDerivAt).comp t h1).mfderiv
  have h3 : (fun s : ℝ => c (Circle.exp s)⁻¹) = (fun s : ℝ => c (Circle.exp s)) ∘ fun s => -s :=
    funext fun s => congrArg c (Circle.exp_neg s).symm
  refine (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ)) h3).trans ?_
  refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) (-t)) (1 : ℝ)

/-- **The directions of a closed curve can be prescribed** if each circle crosses the surface at
most once. -/
theorem hasDirection_of_forall_eq [IsManifold (𝓡 3) ∞ Y] (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (h : IsTransverseCurve (𝓡 3) θ w) (h1 : ∀ c : Circle → Y, IsEmbedding c →
      range c ⊆ w → ∀ x y, θ (c x) = 1 → θ (c y) = 1 → x = y)
    (hε : ∀ y ∈ w, θ y = 1 → ε y ≠ 0) : HasDirection w θ ε := by
  obtain ⟨n, c, hc, hd, hw, ht⟩ := h
  have hcw : ∀ k, range (c k) ⊆ w := fun k => hw ▸ subset_iUnion (fun k => range (c k)) k
  have key : ∀ k, ∃ d : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯, IsEmbedding d ∧ range d = range (c k) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => d (Circle.exp s)) t (1 : ℝ) ≠ 0) ∧
      ∀ t : ℝ, θ (d (Circle.exp t)) = 1 →
        0 < ε (d (Circle.exp t)) * (deriv (fun s => θ (d (Circle.exp s))) t).im := fun k => by
    by_cases hk : ∃ t : ℝ, θ (c k (Circle.exp t)) = 1 ∧
      ε (c k (Circle.exp t)) * (deriv (fun s => θ (c k (Circle.exp s))) t).im ≤ 0
    · obtain ⟨t, ht1, htε⟩ := hk
      obtain ⟨d, hd, hd'⟩ := exists_reverse (c k)
      have hdc : ⇑d = c k ∘ Homeomorph.inv Circle := funext hd
      refine ⟨d, hdc ▸ (hc k).comp (Homeomorph.inv Circle).isEmbedding, ?_, fun s => ?_,
        fun s hs => ?_⟩
      · rw [hdc, EquivLike.range_comp]
      · rw [hd']
        exact neg_ne_zero.2 (ht k _).1
      · have h2 : Circle.exp (-s) = Circle.exp t := h1 _ (hc k) (hcw k) _ _
          (by rwa [hd, ← Circle.exp_neg] at hs) ht1
        have h3 : (fun s => θ (d (Circle.exp s))) = fun s => θ (c k (Circle.exp (-s))) :=
          funext fun s => by rw [hd, Circle.exp_neg]
        have h4 := deriv_comp_neg (fun s => θ (c k (Circle.exp s))) s
        have h5 := (ht k t).2 ht1
        rw [angularForm_circle_eq hθ (c k) ht1] at h5
        rw [h3, h4, hd, ← Circle.exp_neg, h2, deriv_circle_eq (fun z => θ (c k z)) h2,
          Complex.neg_im, mul_neg, neg_pos]
        exact htε.lt_of_ne (mul_ne_zero (hε _ (hcw k ⟨_, rfl⟩) ht1) (right_ne_zero_of_mul h5))
    · push Not at hk
      exact ⟨c k, hc k, rfl, fun t => (ht k t).1, hk⟩
  choose d hde hdr hdm hdε using key
  refine ⟨n, d, ⟨hde, by simpa only [hdr] using hd, by simp only [hw, hdr], hdm⟩,
    fun k t h1 => ?_⟩
  rw [angularForm_circle_eq hθ (d k) h1, mul_left_comm]
  exact mul_pos (by positivity) (hdε k t h1)

end FurtherProofs.InstantonKnot
