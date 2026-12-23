/-
The boundary circle of a shrunken locally flat disc is a round circle in a chart.
-/
import Canon.Lemmas.Knot.DiscShrink
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The shrunken boundary circle of a locally flat disc

A locally flat disc `h` in a space `M` is flattened near its centre by a chart of `M` with values
in `ℝ × ℂ`.  Once the boundary circle of the disc has been pushed, by a homeomorphism of `M`, onto
the image `h (r • u)`, `‖u‖ = 1`, of a small round circle inside the domain of that chart, it is
the image of the standard unit circle of Euclidean `3`-space under an open embedding into `M`:
the chart inverse composed with radial homeomorphisms of the line and of the plane onto small
balls, the second one multiplying the unit circle by `r`.

* `Knot.exists_homeomorph_image_circle_of_shrink`: the statement, with the shrinking
  homeomorphisms as a hypothesis.
-/

open Set Metric Topology

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- The value of the radial homeomorphism of a real normed space onto the ball of radius `R`
round the origin. -/
theorem univBall_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) (w : E) :
    OpenPartialHomeomorph.univBall (0 : E) R w = (R * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
  unfold OpenPartialHomeomorph.univBall
  rw [dif_pos hR]
  show (OpenPartialHomeomorph.unitBallBall (0 : E) R hR) (OpenPartialHomeomorph.univUnitBall w) = _
  simp [OpenPartialHomeomorph.univUnitBall_apply, mul_smul]

/-- The radial homeomorphism onto the ball of radius `r * √2` multiplies the unit vectors
by `r`. -/
theorem univBall_zero_apply_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {w : E} (hw : ‖w‖ = 1) :
    OpenPartialHomeomorph.univBall (0 : E) (r * √2) w = r • w := by
  rw [univBall_zero_apply (by positivity), hw]
  congr 1
  norm_num

/-- A complex number of norm one is `cos t + sin t * I` for a real `t`. -/
theorem exists_eq_cos_add_sin_mul_I {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t : ℝ, u = Real.cos t + Real.sin t * Complex.I := by
  refine ⟨Complex.arg u, ?_⟩
  have h1 := Complex.norm_mul_cos_arg u
  have h2 := Complex.norm_mul_sin_arg u
  rw [hu, one_mul] at h1 h2
  apply Complex.ext <;> simp [h1, h2]

/-- The complex number `cos t + sin t * I` has norm one. -/
theorem norm_cos_add_sin_mul_I (t : ℝ) :
    ‖(Real.cos t + Real.sin t * Complex.I : ℂ)‖ = 1 := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.norm_cos_add_sin_mul_I t

/-- The inverse of a chart, composed with an open embedding into the range of the chart, is an
open embedding. -/
theorem isOpenEmbedding_symm_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (χ : OpenPartialHomeomorph M Y) {g : X → Y} (hg : IsOpenEmbedding g)
    (hrange : range g ⊆ χ.target) : IsOpenEmbedding (χ.symm ∘ g) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact χ.symm.continuousOn.comp_continuous hg.continuous fun x => hrange (mem_range_self x)
  · intro x y hxy
    exact hg.injective (χ.symm.injOn (hrange (mem_range_self x)) (hrange (mem_range_self y)) hxy)
  · intro U hU
    rw [image_comp]
    exact χ.isOpen_image_symm_of_subset_target (hg.isOpenMap U hU)
      ((image_subset_range g U).trans hrange)

/-- The coordinates `(x₂, x₀ + x₁ i)` identify Euclidean `3`-space with `ℝ × ℂ`. -/
theorem isOpenEmbedding_coordinates :
    IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin 3) =>
      ((x 2, Complex.equivRealProdCLM.symm (x 0, x 1)) : ℝ × ℂ) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℂ :=
    { toFun := fun x => (x 2, Complex.equivRealProdCLM.symm (x 0, x 1))
      invFun := fun p => !₂[p.2.re, p.2.im, p.1]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by
        apply Prod.ext
        · simp
        · apply Complex.ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Complex.continuous_re.comp continuous_snd
        · exact Complex.continuous_im.comp continuous_snd
        · exact continuous_fst }
  exact e.isOpenEmbedding

/-- **The shrunken boundary circle is a round circle in a chart.**  Let `h` be a locally flat
disc in a Hausdorff space `M`, and suppose that its boundary circle can be pushed by
homeomorphisms of `M` onto the images of arbitrarily small round circles.  Then some homeomorphism
of `M` carries the boundary circle of the disc onto the image of the standard unit circle of
Euclidean `3`-space under an open embedding into `M`. -/
theorem exists_homeomorph_image_circle_of_shrink {h : ℂ → M}
    (hLF : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ χ N ε, z ∈ N ∧ IsDiscChart h χ N ε)
    (hshrink : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ r : ℝ, 0 < r ∧ r < ε₀ ∧
      ∃ Θ : M ≃ₜ M, ∀ u : ℂ, ‖u‖ = 1 → Θ (h u) = h (r • u)) :
    ∃ (γ : EuclideanSpace ℝ (Fin 3) → M) (Θ : M ≃ₜ M),
      IsOpenEmbedding γ ∧ Θ '' (h '' sphere (0 : ℂ) 1) = γ '' range unknotCurve := by
  obtain ⟨χ, N, ε, h0N, hε, hN, hbox, hsrc, hval⟩ := hLF 0 (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hN 0 h0N
  obtain ⟨r, hr, hrlt, Θ, hΘ⟩ := hshrink (min (δ / 2) 1) (lt_min (half_pos hδ) one_pos)
  have hr1 : r < 1 := hrlt.trans_le (min_le_right _ _)
  have hrδ : r < δ / 2 := hrlt.trans_le (min_le_left _ _)
  have hsqrt : (√2 : ℝ) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hR : 0 < r * √2 := by positivity
  have hRδ : r * √2 < δ := by nlinarith [Real.sqrt_nonneg 2]
  -- the two radial maps
  have ha : IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℝ) ε) :=
    (OpenPartialHomeomorph.univBall (0 : ℝ) ε).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  have hb : IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2)) :=
    (OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2)).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  have ha_mem : ∀ s : ℝ, OpenPartialHomeomorph.univBall (0 : ℝ) ε s ∈ Icc (-ε) ε := fun s => by
    have h1 : OpenPartialHomeomorph.univBall (0 : ℝ) ε s ∈
        (OpenPartialHomeomorph.univBall (0 : ℝ) ε).target :=
      (OpenPartialHomeomorph.univBall (0 : ℝ) ε).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rw [OpenPartialHomeomorph.univBall_target _ hε, mem_ball_zero_iff, Real.norm_eq_abs,
      abs_lt] at h1
    exact ⟨h1.1.le, h1.2.le⟩
  have hb_mem : ∀ w : ℂ, OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2) w ∈ N := fun w => by
    have h1 : OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2) w ∈
        (OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2)).target :=
      (OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2)).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rw [OpenPartialHomeomorph.univBall_target _ hR] at h1
    exact hball (ball_subset_ball hRδ.le h1)
  -- the embedding of Euclidean space into the range of the chart
  let g : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun x =>
    (OpenPartialHomeomorph.univBall (0 : ℝ) ε (x 2),
      OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2)
        (Complex.equivRealProdCLM.symm (x 0, x 1)))
  have hg : IsOpenEmbedding g := (ha.prodMap hb).comp isOpenEmbedding_coordinates
  have hrange : range g ⊆ χ.target := by
    rintro _ ⟨x, rfl⟩
    exact hbox ⟨ha_mem _, hb_mem _⟩
  -- the round circle is carried to the shrunken boundary circle
  have key : ∀ t : ℝ, χ.symm (g (unknotCurve t)) =
      Θ (h (Real.cos t + Real.sin t * Complex.I)) := by
    intro t
    have hu : ‖(Real.cos t + Real.sin t * Complex.I : ℂ)‖ = 1 := norm_cos_add_sin_mul_I t
    have hx0 : (unknotCurve t) 0 = Real.cos t := by simp [unknotCurve]
    have hx1 : (unknotCurve t) 1 = Real.sin t := by simp [unknotCurve]
    have hx2 : (unknotCurve t) 2 = 0 := by simp [unknotCurve]
    have hgt : g (unknotCurve t) = (0, r • (Real.cos t + Real.sin t * Complex.I : ℂ)) := by
      show (OpenPartialHomeomorph.univBall (0 : ℝ) ε ((unknotCurve t) 2),
        OpenPartialHomeomorph.univBall (0 : ℂ) (r * √2)
          (Complex.equivRealProdCLM.symm ((unknotCurve t) 0, (unknotCurve t) 1))) = _
      rw [hx0, hx1, hx2, OpenPartialHomeomorph.univBall_apply_zero,
        Complex.equivRealProdCLM_symm_apply, univBall_zero_apply_of_norm_eq_one hr hu]
    have hmem : r • (Real.cos t + Real.sin t * Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      exact hr1.le
    have hmemN : r • (Real.cos t + Real.sin t * Complex.I : ℂ) ∈ N := by
      apply hball
      rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      linarith
    rw [hgt, hΘ _ hu, ← hval _ hmem hmemN]
    exact χ.left_inv ((hsrc _ hmem).2 hmemN)
  refine ⟨χ.symm ∘ g, Θ, isOpenEmbedding_symm_comp χ hg hrange, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq_cos_add_sin_mul_I (mem_sphere_zero_iff_norm.1 hu)
    exact ⟨unknotCurve t, mem_range_self t, key t⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨_, ⟨Real.cos t + Real.sin t * Complex.I, ?_, rfl⟩, (key t).symm⟩
    rw [mem_sphere_zero_iff_norm]
    exact norm_cos_add_sin_mul_I t

end Knot
