/-
Balls of the product of two spheres about a point of the sphere of square zero.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Dots.StraightCap
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Lasagna.SphereSquare.Position.ChartInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Balls about a point of `{north} × S²`

In the chart along `{north} × S²` a small ball about `(0, w)` is given coordinates in which the
sphere of the straight cap becomes two discs `w' = w ± ε / 2` near `ξ = 0`.

## Main results

* `Lasagna.SphereSquare.exists_tubeBall`: the ball, for one of the two signs of the last
  coordinate.
* `Lasagna.SphereSquare.tubeCoords_of_mem_twoSphere`: the sphere near the axis is flat in it.
* `Lasagna.SphereSquare.fderiv_tubeCoords_axis`,
  `Lasagna.SphereSquare.fderiv_tubeCoords_param`: the images of the field and of the frames.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Lasagna.SphereSquare

open CapDiagram

/-- The factor by which the first coordinate is stretched. -/
def stretch (X : Space) : ℝ := (2 * √(1 / 4 - axisSq X * axisCutoff (axisSq X)))⁻¹

/-- The term under the root stays above `1 / 5`. -/
theorem one_fifth_le_stretch_arg (X : Space) :
    1 / 5 ≤ 1 / 4 - axisSq X * axisCutoff (axisSq X) := by
  have h0 : 0 ≤ axisSq X := by unfold axisSq; positivity
  have hc0 : 0 ≤ axisCutoff (axisSq X) := Real.smoothTransition.nonneg _
  have hc1 : axisCutoff (axisSq X) ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt (1 / 50) (axisSq X) with h | h
  · rw [axisCutoff_eq_zero h, mul_zero]
    norm_num
  · nlinarith [mul_le_mul_of_nonneg_left hc1 h0]

/-- The stretch is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ stretch := by
  have harg : ∀ X : Space, (1 / 4 - axisSq X * axisCutoff (axisSq X)) ≠ 0 := fun X =>
    (lt_of_lt_of_le (by norm_num) (one_fifth_le_stretch_arg X)).ne'
  exact ((contDiff_const.mul ((contDiff_const.sub (contDiff_axisSq.mul
    (contDiff_axisCutoff.comp contDiff_axisSq))).sqrt harg))).inv fun X =>
      mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2
        (lt_of_lt_of_le (by norm_num) (one_fifth_le_stretch_arg X)))

/-- The stretch is positive. -/
theorem stretch_pos (X : Space) : 0 < stretch X :=
  inv_pos.2 (mul_pos two_pos
    (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (one_fifth_le_stretch_arg X))))

/-- The stretch is at most `2`. -/
theorem stretch_le_two (X : Space) : stretch X ≤ 2 := by
  rw [stretch, inv_le_iff_one_le_mul₀ (mul_pos two_pos
    (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (one_fifth_le_stretch_arg X))))]
  nlinarith [Real.le_sqrt_of_sq_le (show (1 / 4 : ℝ) ^ 2 ≤ 1 / 4 - axisSq X * axisCutoff (axisSq X)
    by linarith [one_fifth_le_stretch_arg X])]

/-- The stretch only depends on the coordinates `x₁` and `x₂`. -/
theorem stretch_congr {X Y : Space} (h1 : X 1 = Y 1) (h2 : X 2 = Y 2) : stretch X = stretch Y := by
  simp [stretch, axisSq, h1, h2]

/-- The coordinates `(ξ, w')` of the point `X` of the ball of radius `ε` about `(0, w)`, the sign
`σ` being that of the last coordinate. -/
def tubeCoords (w : ℂ) (ε σ : ℝ) (X : Space) : ℂ × ℂ :=
  (((ε * X 1 : ℝ) : ℂ) + ((ε * X 2 : ℝ) : ℂ) * Complex.I,
    w + (((ε * (X 0 * stretch X) : ℝ) : ℂ) + ((σ * ε * X 3 : ℝ) : ℂ) * Complex.I))

/-- The inverse of `tubeCoords`. -/
def tubeCoordsInv (w : ℂ) (ε σ : ℝ) (z : ℂ × ℂ) : Space :=
  !₂[(z.2 - w).re / (ε * stretch !₂[0, z.1.re / ε, z.1.im / ε, 0]),
    z.1.re / ε, z.1.im / ε, (z.2 - w).im / (σ * ε)]

variable {w : ℂ} {ε σ : ℝ}

/-- The coordinates are smooth. -/
theorem contDiff_tubeCoords : ContDiff ℝ ∞ (tubeCoords w ε σ) := by
  have := contDiff_stretch
  have hre : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := Complex.ofRealCLM.contDiff
  unfold tubeCoords
  fun_prop

/-- The inverse is differentiable. -/
theorem differentiable_tubeCoordsInv (hε : ε ≠ 0) :
    Differentiable ℝ (tubeCoordsInv w ε σ) := by
  intro z
  have hre : Differentiable ℝ fun x : ℂ => x.re := Complex.reCLM.differentiable
  have him : Differentiable ℝ fun x : ℂ => x.im := Complex.imCLM.differentiable
  have hv : Differentiable ℝ fun z : ℂ × ℂ => (!₂[0, z.1.re / ε, z.1.im / ε, 0] : Space) := by
    refine differentiable_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hs : DifferentiableAt ℝ
      (fun z : ℂ × ℂ => ε * stretch !₂[0, z.1.re / ε, z.1.im / ε, 0]) z :=
    (((contDiff_stretch.differentiable (by simp)) _).comp z (hv z)).const_mul _
  have hne : ε * stretch !₂[0, z.1.re / ε, z.1.im / ε, 0] ≠ 0 :=
    mul_ne_zero hε (stretch_pos _).ne'
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [tubeCoordsInv] <;> fun_prop (disch := assumption)

/-- The inverse inverts the coordinates. -/
theorem tubeCoordsInv_tubeCoords (hε : ε ≠ 0) (hσ : σ ≠ 0) (X : Space) :
    tubeCoordsInv w ε σ (tubeCoords w ε σ X) = X := by
  have e : stretch !₂[0, X 1, X 2, 0] = stretch X := stretch_congr (by simp) (by simp)
  have := (stretch_pos X).ne'
  ext i
  fin_cases i <;> simp [tubeCoordsInv, tubeCoords, hε, e] <;> field_simp

/-- The ball map in the manifold. -/
def tubeMap (w : ℂ) (ε σ : ℝ) (X : Space) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fibreEndChart (tubeCoords w ε σ X)

/-- The ball map is smooth. -/
theorem contMDiff_tubeMap : ContMDiff (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (tubeMap w ε σ) :=
  contMDiff_fibreEndChart.comp contDiff_tubeCoords.contMDiff

/-- The ball map is injective. -/
theorem tubeMap_injective (hε : ε ≠ 0) (hσ : σ ≠ 0) : Injective (tubeMap w ε σ) :=
  fibreEndChart_injective.comp (LeftInverse.injective (tubeCoordsInv_tubeCoords hε hσ))

/-- The differential of the ball map is bijective. -/
theorem bijective_mfderiv_tubeMap (hε : ε ≠ 0) (hσ : σ ≠ 0) (X : Space) :
    Bijective (mfderiv (𝓡 4) ((𝓡 2).prod (𝓡 2)) (tubeMap w ε σ) X) := by
  have hd := (contDiff_tubeCoords (w := w) (ε := ε) (σ := σ)).differentiable (by simp) X
  have h := fderiv_comp X (differentiable_tubeCoordsInv (w := w) (σ := σ) hε _) hd
  rw [show tubeCoordsInv w ε σ ∘ tubeCoords w ε σ = id from
    funext (tubeCoordsInv_tubeCoords hε hσ), fderiv_id] at h
  have hi : Injective (fderiv ℝ (tubeCoords w ε σ) X) := fun u v huv =>
    (DFunLike.congr_fun h u).trans (((congrArg _ huv :) : _ = _).trans (DFunLike.congr_fun h v).symm)
  have hb : Bijective (fderiv ℝ (tubeCoords w ε σ) X) := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (tubeCoords w ε σ) X).toLinearMap) (by simp)).1 hi⟩
  have hc := isLocalDiffeomorph_fibreEndChart (tubeCoords w ε σ X)
  have e : tubeMap w ε σ = fibreEndChart ∘ tubeCoords w ε σ := rfl
  rw [e, mfderiv_comp X ((contMDiff_fibreEndChart.mdifferentiable (by simp)) _)
    hd.mdifferentiableAt, mfderiv_eq_fderiv]
  exact ((hc.mfderivToContinuousLinearEquiv (by simp)).bijective).comp hb

/-- For one sign of the last coordinate the ball map is the parametrisation of a ball of the
product orientation. -/
theorem exists_tubeBall (w : ℂ) (hε : ε ≠ 0) :
    ∃ (σ : ℝ) (b : Ball productOrientation),
      (σ = 1 ∨ σ = -1) ∧ b.toFun = tubeMap w ε σ := by
  have key : ∀ {σ : ℝ}, σ ≠ 0 →
      (Manifold.Orientation.euclidean 4).PreservesAt productOrientation (tubeMap w ε σ) 0 →
      ∃ b : Ball productOrientation, b.toFun = tubeMap w ε σ := fun {σ} hσ h =>
    ⟨⟨tubeMap w ε σ, univ, isOpen_univ, subset_univ _, contMDiff_tubeMap.contMDiffOn,
      (tubeMap_injective hε hσ).injOn,
      fun p hp => h.of_isPreconnected isPreconnected_univ
        (fun x _ => (contMDiff_tubeMap x).of_le (by simp))
        (fun x _ => bijective_mfderiv_tubeMap hε hσ x) (mem_univ 0) hp,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩, rfl⟩
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    productOrientation (bijective_mfderiv_tubeMap (w := w) hε one_ne_zero 0) with h | h
  · obtain ⟨b, hb⟩ := key one_ne_zero h
    exact ⟨1, b, Or.inl rfl, hb⟩
  let R : Space ≃L[ℝ] Space :=
    (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection.toContinuousLinearEquiv
  have hR : ∀ X : Space, R X = !₂[X 0, X 1, X 2, -X 3] := fun X => by
    show (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection X = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    ext i
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
    ring
  have e : tubeMap w ε (-1) = tubeMap w ε 1 ∘ R := funext fun X => by
    have hs : stretch (R X) = stretch X := stretch_congr (by simp [hR]) (by simp [hR])
    simp [tubeMap, tubeCoords, hs]
    simp [hR]
  have hRr : (Manifold.Orientation.euclidean 4).PreservesAt (-Manifold.Orientation.euclidean 4)
      R 0 :=
    Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
      (by simp) 0
  have h1 : (-Manifold.Orientation.euclidean 4).PreservesAt productOrientation
      (tubeMap w ε 1) (R 0) := by
    rw [map_zero]
    exact h.of_neg_right
  obtain ⟨b, hb⟩ := key (σ := -1) (by norm_num) (by
    rw [e]
    exact h1.comp hRr ((contMDiff_tubeMap.mdifferentiable (by simp)) _)
      (R.differentiableAt.mdifferentiableAt))
  exact ⟨-1, b, Or.inr rfl, hb⟩

/-- The first coordinate has length `ε` times the distance from the axis. -/
theorem norm_tubeCoords_fst_sq (X : Space) :
    ‖(tubeCoords w ε σ X).1‖ ^ 2 = ε ^ 2 * axisSq X := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [tubeCoords, Complex.normSq_apply, axisSq]
  ring

/-- The ball of the coordinates is within `ε` in the first and `2 ε` in the second place. -/
theorem norm_tubeCoords_le (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) {X : Space} (hX : ‖X‖ ≤ 1) :
    ‖(tubeCoords w ε σ X).1‖ ≤ ε ∧ ‖(tubeCoords w ε σ X).2 - w‖ ≤ 2 * ε := by
  have hsum : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 ≤ 1 := by
    nlinarith [norm_sq_four X, norm_nonneg X]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) hε.le, norm_tubeCoords_fst_sq, axisSq]
    nlinarith [sq_nonneg (X 0), sq_nonneg (X 3), sq_nonneg ε]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq]
    have hs0 := (stretch_pos X).le
    have hs2 := stretch_le_two X
    have hm : stretch X ^ 2 ≤ 4 := by nlinarith
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have : (X 0 * stretch X) ^ 2 + X 3 ^ 2 ≤ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg (X 0)), sq_nonneg (X 1), sq_nonneg (X 2)]
    simp [tubeCoords, Complex.normSq_apply]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ε)]

/-- On the sphere near the axis the second coordinate is `w ± ε / 2`. -/
theorem tubeCoords_of_mem_twoSphere {X : Space} (hX : X ∈ twoSphere) (hs : axisSq X ≤ 1 / 64) :
    (0 < X 0 ∧ (tubeCoords w ε σ X).2 = w + ((ε / 2 : ℝ) : ℂ)) ∨
      (X 0 < 0 ∧ (tubeCoords w ε σ X).2 = w + ((-(ε / 2) : ℝ) : ℂ)) := by
  obtain ⟨hsum, h3⟩ := (mem_twoSphere_iff X).1 hX
  have harg : 1 / 4 - axisSq X * axisCutoff (axisSq X) = X 0 ^ 2 := by
    rw [axisCutoff_eq_one hs, axisSq]
    linarith
  have hne : X 0 ≠ 0 := fun h => by
    have := one_fifth_le_stretch_arg X
    rw [harg, h] at this
    norm_num at this
  have hst : stretch X = (2 * |X 0|)⁻¹ := by rw [stretch, harg, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hne with h | h
  · refine Or.inr ⟨h, ?_⟩
    have : X 0 * stretch X = -(1 / 2) := by
      rw [hst, abs_of_neg h]
      field_simp
    rw [tubeCoords, this, h3]
    simp
    ring
  · refine Or.inl ⟨h, ?_⟩
    have : X 0 * stretch X = 1 / 2 := by
      rw [hst, abs_of_pos h]
      field_simp
    rw [tubeCoords, this, h3]
    simp
    ring

/-- Over every small `ξ` there is a point of either half of the sphere. -/
theorem exists_mem_twoSphere (hε : 0 < ε) {ξ : ℂ} (hξ : ‖ξ‖ < ε / 8) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∃ X ∈ twoSphere, axisSq X < 1 / 64 ∧ 0 < s * X 0 ∧
      tubeCoords w ε σ X = (ξ, w + ((s * (ε / 2) : ℝ) : ℂ)) := by
  set a := ξ.re / ε
  set b := ξ.im / ε
  have hab : a ^ 2 + b ^ 2 < 1 / 64 := by
    have h2 : ‖ξ‖ ^ 2 < (ε / 8) ^ 2 := by nlinarith [norm_nonneg ξ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp only [a, b, div_pow]
    rw [← add_div, div_lt_iff₀ (pow_pos hε 2)]
    linarith
  have hpos : 0 < 1 / 4 - (a ^ 2 + b ^ 2) := by linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set X : Space := !₂[s * √(1 / 4 - (a ^ 2 + b ^ 2)), a, b, 0]
  have hmem : X ∈ twoSphere := (mem_twoSphere_iff X).2 ⟨by
    have := Real.sq_sqrt hpos.le
    simp [X, mul_pow, hs2] at this ⊢
    linarith, by simp [X]⟩
  have hax : axisSq X < 1 / 64 := by simpa [X, axisSq] using hab
  have h0 : 0 < s * X 0 := by
    have := Real.sqrt_pos.2 hpos
    simpa [X, ← mul_assoc, ← sq, hs2] using this
  refine ⟨X, hmem, hax, h0, Prod.ext ?_ ?_⟩
  · simp [tubeCoords, X, a, b]
    apply Complex.ext <;> simp <;> field_simp
  · rcases tubeCoords_of_mem_twoSphere (w := w) (ε := ε) (σ := σ) hmem hax.le with
      ⟨hp, he⟩ | ⟨hn, he⟩
    · rcases hs with rfl | rfl
      · rw [he, one_mul]
      · linarith
    · rcases hs with rfl | rfl
      · linarith
      · rw [he, neg_one_mul]

/-- The image of a vector along the axis. -/
theorem fderiv_tubeCoords_axis (X : Space) (c : ℝ) :
    fderiv ℝ (tubeCoords w ε σ) X (c • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      (0, ((ε * (c * stretch X) : ℝ) : ℂ)) := by
  have hd := (contDiff_tubeCoords (w := w) (ε := ε) (σ := σ)).differentiable (by simp) X
  have hl : HasDerivAt (fun t : ℝ => tubeCoords w ε σ
      (X + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))
      (0, ((ε * stretch X : ℝ) : ℂ)) 0 := by
    have e : (fun t : ℝ => tubeCoords w ε σ (X + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) =
        fun t : ℝ => tubeCoords w ε σ X + t • ((0 : ℂ), ((ε * stretch X : ℝ) : ℂ)) := by
      funext t
      have hs : stretch (X + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = stretch X :=
        stretch_congr (by simp) (by simp)
      refine Prod.ext ?_ ?_ <;> simp [tubeCoords, hs, Complex.real_smul]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0 : ℂ), ((ε * stretch X : ℝ) : ℂ))).const_add (tubeCoords w ε σ X)
  have h : HasDerivAt (fun t : ℝ => tubeCoords w ε σ
      (X + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))
      (fderiv ℝ (tubeCoords w ε σ) X (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) 0 :=
    hd.hasFDerivAt.hasLineDerivAt _
  have := h.unique hl
  rw [map_smul, this]
  refine Prod.ext (by simp) ?_
  simp [Complex.real_smul]
  ring

/-- The image of a tangent vector of the sphere near the axis. -/
theorem fderiv_tubeCoords_param {y : Plane} (hy : axisSq (param y) < 1 / 64) (u : Plane) :
    fderiv ℝ (tubeCoords w ε σ) (param y) (fderiv ℝ param y u) =
      (((ε * (fderiv ℝ param y u) 1 : ℝ) : ℂ) +
        ((ε * (fderiv ℝ param y u) 2 : ℝ) : ℂ) * Complex.I, 0) := by
  have hd := (contDiff_tubeCoords (w := w) (ε := ε) (σ := σ)).differentiable (by simp) (param y)
  have hp := differentiableAt_param y
  have hcomp := congrArg (fun D : Plane →L[ℝ] ℂ × ℂ => D u) (fderiv_comp y hd hp)
  simp only [ContinuousLinearMap.coe_comp, comp_apply] at hcomp
  rw [← hcomp]
  have hfd : HasFDerivAt (fun z => tubeCoords w ε σ (param z))
      (((ε • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) +
          ε • ((Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))))
        ∘L fderiv ℝ param y).prod 0) y := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact (((ε • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) +
          ε • ((Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) :
          Space →L[ℝ] ℂ)).hasFDerivAt.comp y hp.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => by simp [Complex.real_smul]; ring)
    · have hcont : Continuous fun z => (param z) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp contDiff_param.continuous
      have hax : ∀ᶠ z in 𝓝 y, axisSq (param z) ≤ 1 / 64 :=
        (((contDiff_axisSq.comp contDiff_param).continuous.tendsto y).eventually
          (eventually_lt_nhds hy)).mono fun z hz => hz.le
      refine (hasFDerivAt_const ((tubeCoords w ε σ (param y)).2) y).congr_of_eventuallyEq ?_
      rcases tubeCoords_of_mem_twoSphere (w := w) (ε := ε) (σ := σ) (param_mem_twoSphere y) hy.le
        with ⟨hp0, he⟩ | ⟨hn0, he⟩
      · filter_upwards [hax, (hcont.tendsto y).eventually (eventually_gt_nhds hp0)] with z hz hz0
        rcases tubeCoords_of_mem_twoSphere (w := w) (ε := ε) (σ := σ) (param_mem_twoSphere z) hz
          with ⟨-, he'⟩ | ⟨h', -⟩
        · exact he'.trans he.symm
        · linarith
      · filter_upwards [hax, (hcont.tendsto y).eventually (eventually_lt_nhds hn0)] with z hz hz0
        rcases tubeCoords_of_mem_twoSphere (w := w) (ε := ε) (σ := σ) (param_mem_twoSphere z) hz
          with ⟨h', -⟩ | ⟨-, he'⟩
        · linarith
        · exact he'.trans he.symm
  rw [show (tubeCoords w ε σ ∘ param) = fun z => tubeCoords w ε σ (param z) from rfl, hfd.fderiv]
  refine Prod.ext ?_ ?_ <;> simp [Complex.real_smul]
  ring

end Lasagna.SphereSquare

end
