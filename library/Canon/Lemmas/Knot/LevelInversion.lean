/-
The inversion of three-space in a unit sphere centred on a plane `x = c`.
-/
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Canon.Lemmas.Jordan.PlaneCurve
import Canon.Lemmas.Knot.LevelPlane

/-!
# The inversion in a unit sphere centred on a plane `x = c`

The inversion of `ℝ³` in the unit sphere about a point `q` is a smooth involution of the
complement of `q`.  When `q` lies on the plane `x = c`, it preserves the plane, acts on it as the
inversion of the plane in the unit circle about the complex coordinate of `q`, and carries a
surface transverse to the plane to a surface transverse to the plane.

## Main definitions

* `Knot.unitInversionChart q`: the inversion in the unit sphere about `q`, as a transformation of
  the complement of `q`.

## Main results

* `Knot.unitInversionChart_mem_maximalAtlas`: it is a chart of the smooth structure of `ℝ³`.
* `Knot.inversion_levelPoint`: on the plane `x = c` it is `PlaneCurve.inversion`.
* `Knot.IsVelocityIn.image`: a differentiable map carries velocities of a set to velocities of
  its image.
* `Knot.exists_inversion_chart`: the chart, with its action on the plane `x = c` and on the
  regular levels `c`.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- The image under a map differentiable at `p` of a velocity of a set at `p` is a velocity of
the image of the set at the image of `p`. -/
theorem IsVelocityIn.image {S : Set (EuclideanSpace ℝ (Fin 3))} {p w : EuclideanSpace ℝ (Fin 3)}
    (h : IsVelocityIn S p w) {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f p) : IsVelocityIn (f '' S) (f p) (fderiv ℝ f p w) := by
  obtain ⟨γ, h0, hγ, hd⟩ := h
  refine ⟨f ∘ γ, by simp [h0], fun s hs => mem_image_of_mem f (hγ s hs), ?_⟩
  have hfd : HasFDerivAt f (fderiv ℝ f p) (γ 0) := by
    rw [h0]
    exact hf.hasFDerivAt
  exact hfd.comp_hasDerivWithinAt (0 : ℝ) hd

/-- The inversion of `ℝ³` in the unit sphere about `q`, as a transformation of the complement of
`q`: it is its own inverse. -/
noncomputable def unitInversionChart (q : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun := EuclideanGeometry.inversion q 1
  invFun := EuclideanGeometry.inversion q 1
  source := {q}ᶜ
  target := {q}ᶜ
  map_source' x hx := by
    simpa [EuclideanGeometry.inversion_eq_center one_ne_zero] using hx
  map_target' x hx := by
    simpa [EuclideanGeometry.inversion_eq_center one_ne_zero] using hx
  left_inv' x _ := EuclideanGeometry.inversion_inversion q one_ne_zero x
  right_inv' x _ := EuclideanGeometry.inversion_inversion q one_ne_zero x
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun :=
    (contDiffOn_const.inversion contDiffOn_const contDiffOn_id
      (n := 0) fun a ha => ha).continuousOn
  continuousOn_invFun :=
    (contDiffOn_const.inversion contDiffOn_const contDiffOn_id
      (n := 0) fun a ha => ha).continuousOn

theorem unitInversionChart_apply (q p : EuclideanSpace ℝ (Fin 3)) :
    unitInversionChart q p = EuclideanGeometry.inversion q 1 p := rfl

theorem unitInversionChart_source (q : EuclideanSpace ℝ (Fin 3)) :
    (unitInversionChart q).source = {q}ᶜ := rfl

theorem unitInversionChart_target (q : EuclideanSpace ℝ (Fin 3)) :
    (unitInversionChart q).target = {q}ᶜ := rfl

/-- The inversion in a unit sphere is a chart of the smooth structure of `ℝ³`. -/
theorem unitInversionChart_mem_maximalAtlas (q : EuclideanSpace ℝ (Fin 3)) :
    unitInversionChart q ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := by
  have h : ContDiffOn ℝ ∞ (EuclideanGeometry.inversion q 1)
      ({q}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    contDiffOn_const.inversion contDiffOn_const contDiffOn_id fun a ha => ha
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn, contMDiffOn_iff_contDiffOn,
    contMDiffOn_iff_contDiffOn]
  exact ⟨h, h⟩

/-- The coordinates of the image of a point under the inversion in a unit sphere. -/
theorem inversion_one_apply (q p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    EuclideanGeometry.inversion q 1 p i = (1 / dist p q) ^ 2 * (p i - q i) + q i := by
  simp [EuclideanGeometry.inversion]

/-- The distance of two points of a plane `x = c` is the distance of their complex
coordinates. -/
theorem dist_levelPoint (c : ℝ) (z w : ℂ) : dist (levelPoint c z) (levelPoint c w) = ‖z - w‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [levelPoint, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- The inversion in the unit sphere about a point of the plane `x = c` acts on the plane as the
inversion in the unit circle about the complex coordinate of the centre.  Both inversions fix
their centre, so the formula holds there too. -/
theorem inversion_levelPoint (c : ℝ) (z₀ z : ℂ) :
    EuclideanGeometry.inversion (levelPoint c z₀) 1 (levelPoint c z) =
      levelPoint c (PlaneCurve.inversion z₀ z) := by
  have hn : Complex.normSq (z - z₀) = ‖z - z₀‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have key : PlaneCurve.inversion z₀ z = z₀ + ((‖z - z₀‖ ^ 2)⁻¹ : ℝ) • (z - z₀) := by
    unfold PlaneCurve.inversion
    rw [one_div, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, hn, Complex.real_smul,
      mul_comm]
  have hre : (PlaneCurve.inversion z₀ z).re = z₀.re + (‖z - z₀‖ ^ 2)⁻¹ * (z.re - z₀.re) := by
    rw [key, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
  have him : (PlaneCurve.inversion z₀ z).im = z₀.im + (‖z - z₀‖ ^ 2)⁻¹ * (z.im - z₀.im) := by
    rw [key, Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
  ext i
  rw [inversion_one_apply, dist_levelPoint]
  fin_cases i
  · simp [levelPoint]
  · simp [levelPoint, hre]
    ring
  · simp [levelPoint, him]
    ring

/-- The inversion in the unit sphere about `q` preserves the plane through `q` on which the first
coordinate is constant, and the complement of this plane. -/
theorem inversion_apply_zero_eq_iff {q p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ q) :
    EuclideanGeometry.inversion q 1 p 0 = q 0 ↔ p 0 = q 0 := by
  have hd : dist p q ≠ 0 := dist_ne_zero.2 hp
  rw [inversion_one_apply]
  constructor
  · intro h
    have h1 : (1 / dist p q) ^ 2 * (p 0 - q 0) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by positivity)
    · linarith
  · intro h
    rw [h]
    ring

/-- At a point `p` of the plane through the centre `q` on which the first coordinate is constant,
the derivative of the inversion in the unit sphere about `q` multiplies the first coordinate of
every vector by the positive number `1 / dist p q ^ 2`. -/
theorem fderiv_inversion_apply_zero {q p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ q)
    (hp0 : p 0 = q 0) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (EuclideanGeometry.inversion q 1) p w 0 = (1 / dist p q) ^ 2 * w 0 := by
  rw [(EuclideanGeometry.hasFDerivAt_inversion hp).fderiv]
  have h : ((ℝ ∙ (p - q))ᗮ.reflection w) 0 = w 0 := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [hp0]
  simpa using Or.inl h

/-- The inversion in the unit sphere about `q` carries a set that is transverse to the plane
through `q` on which the first coordinate is constant, at each of its points on the plane, to
such a set. -/
theorem exists_isVelocityIn_image_inversion {S : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3)} (hS : S ⊆ {q}ᶜ)
    (h : ∀ p ∈ S, p 0 = q 0 → ∃ w, IsVelocityIn S p w ∧ w 0 ≠ 0) :
    ∀ p ∈ EuclideanGeometry.inversion q 1 '' S, p 0 = q 0 →
      ∃ w, IsVelocityIn (EuclideanGeometry.inversion q 1 '' S) p w ∧ w 0 ≠ 0 := by
  rintro _ ⟨p, hp, rfl⟩ h0
  have hpq : p ≠ q := hS hp
  have hp0 : p 0 = q 0 := (inversion_apply_zero_eq_iff hpq).1 h0
  obtain ⟨w, hw, hw0⟩ := h p hp hp0
  refine ⟨fderiv ℝ (EuclideanGeometry.inversion q 1) p w,
    hw.image (EuclideanGeometry.hasFDerivAt_inversion hpq).differentiableAt, ?_⟩
  rw [fderiv_inversion_apply_zero hpq hp0]
  exact mul_ne_zero (pow_ne_zero 2 (one_div_ne_zero (dist_ne_zero.2 hpq))) hw0

/-- **The inversion chart.**  The inversion in the unit sphere centred at a point of the plane
`x = c` is a chart of `ℝ³` defined off its centre, an involution, which preserves the plane and
acts on it as the plane inversion, and preserves the regularity of the level `c`. -/
theorem exists_inversion_chart (c : ℝ) (z₀ : ℂ) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ∧
      φ.source = {levelPoint c z₀}ᶜ ∧ φ.target = {levelPoint c z₀}ᶜ ∧
      (∀ p ∈ φ.source, φ (φ p) = p) ∧
      (∀ p ∈ φ.source, (φ p 0 = c ↔ p 0 = c)) ∧
      (∀ z, z ≠ z₀ → φ (levelPoint c z) = levelPoint c (PlaneCurve.inversion z₀ z)) ∧
      ∀ C F : Set (EuclideanSpace ℝ (Fin 3)), F ⊆ φ.source → C ⊆ F → IsRegularLevel C F c →
        IsRegularLevel (φ '' C) (φ '' F) c := by
  refine ⟨unitInversionChart (levelPoint c z₀), unitInversionChart_mem_maximalAtlas _, rfl, rfl,
    fun p _ => EuclideanGeometry.inversion_inversion _ one_ne_zero p,
    fun p hp => inversion_apply_zero_eq_iff hp, fun z _ => inversion_levelPoint c z₀ z,
    fun C F hF hCF hreg => ⟨?_, ?_⟩⟩
  · exact exists_isVelocityIn_image_inversion hF hreg.1
  · exact exists_isVelocityIn_image_inversion (hCF.trans hF) hreg.2

end Knot
