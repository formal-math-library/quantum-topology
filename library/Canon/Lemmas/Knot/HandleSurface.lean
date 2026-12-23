/-
A torus with one hole spanned by the unit circle: a surface of genus one bounded by the unknot.
-/
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Surface.HoledTorus

/-!
# A surface of genus one bounded by the unknot

The unit circle of the plane `x₂ = 0` of `ℝ³`, the unknot, bounds the flat unit disc.  It also
bounds a torus with one hole.  The polynomial

`P(x, y, z) = y² (7 + x²) - (9 - s) (s - 1)`, with `s = 8 (1 + z)² + x²`,

cuts out a smooth torus in `ℝ³` that meets the plane `z = 0` exactly in the unit circle, since
`P(x, y, 0) = (7 + x²) (x² + y² - 1)`.  The part `z ≤ 0` of that torus is `Knot.handleSurface`.
The map `(x, y, z) ↦ (√8 (1 + z) / 3, x / 3, y √(7 + x²) / 9)` is a homeomorphism of `ℝ³` which
carries it onto the part `x ≤ √8 / 3` of the standard surface of genus one, so it has type
`(1, 1, 0)`.

## Main results

* `Knot.isOfType_handleSurface`: the surface has genus one, one boundary circle, no puncture.
* `Knot.exists_chart_handleSurface_of_neg`: near each of its points below the plane `z = 0` some
  chart of `ℝ³` flattens the surface onto a plane.
* `Knot.exists_chart_handleSurface_of_mem_unknot`: near each point of the unknot some chart of
  `ℝ³` flattens the surface onto a closed half-plane and the unknot onto its edge.

The chart statements are spelled out, and this file does not import the definition of a Seifert
surface.  It contains lemmas only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The polynomial `y² (7 + x²) - (9 - s) (s - 1)`, with `s = 8 (1 + z)² + x²`, whose zero set is
a torus of `ℝ³` through the unit circle of the plane `z = 0`. -/
def handleFun (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q 1 ^ 2 * (7 + q 0 ^ 2) -
    (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1)

/-- The part `z ≤ 0` of the torus `handleFun = 0`: a torus with one hole, whose boundary is the
unit circle of the plane `z = 0`. -/
def handleSurface : Set (EuclideanSpace ℝ (Fin 3)) := {q | handleFun q = 0 ∧ q 2 ≤ 0}

/-- The torus `handleFun = 0` meets the plane `z = 0` exactly in the unit circle. -/
theorem handleFun_eq_zero_and_iff {q : EuclideanSpace ℝ (Fin 3)} :
    handleFun q = 0 ∧ q 2 = 0 ↔ q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = 0 := by
  have h7 : (0 : ℝ) < 7 + q 0 ^ 2 := by positivity
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨?_, hz⟩
    unfold handleFun at h
    rw [hz] at h
    have h' : (7 + q 0 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' h7.ne'
    · linarith
  · rintro ⟨h, hz⟩
    refine ⟨?_, hz⟩
    unfold handleFun
    rw [hz]
    linear_combination (7 + q 0 ^ 2) * h

/-- The unknot is the part of the surface in the plane `z = 0`. -/
theorem mem_carrier_unknot_iff_handleFun {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ Knot.unknot.carrier ↔ handleFun q = 0 ∧ q 2 = 0 := by
  rw [mem_carrier_unknot_iff, handleFun_eq_zero_and_iff]

/-- The unknot lies on the surface. -/
theorem carrier_unknot_subset_handleSurface : Knot.unknot.carrier ⊆ handleSurface := by
  intro q hq
  obtain ⟨h1, h2⟩ := mem_carrier_unknot_iff_handleFun.1 hq
  exact ⟨h1, h2.le⟩

/-- The homeomorphism `(x, y, z) ↦ (√8 (1 + z) / 3, x / 3, y √(7 + x²) / 9)` of `ℝ³`, which
carries the torus `handleFun = 0` onto the standard surface of genus one. -/
def handleHomeomorph : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := Surface.point₃ (√8 / 3 * (1 + q 2)) (q 0 / 3) (q 1 * √(7 + q 0 ^ 2) / 9)
  invFun Q := Surface.point₃ (3 * Q 1) (9 * Q 2 / √(7 + 9 * Q 1 ^ 2)) (3 * Q 0 / √8 - 1)
  left_inv q := by
    have h8 : √8 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h7 : √(7 + q 0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have e1 : 7 + 9 * (q 0 / 3) ^ 2 = 7 + q 0 ^ 2 := by ring
    refine Eq.trans ?_ (Surface.point₃_eta q)
    simp only [Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
    rw [e1]
    congr 1
    · ring
    · field_simp
    · field_simp
      ring
  right_inv Q := by
    have h8 : √8 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h7 : √(7 + 9 * Q 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have e1 : 7 + (3 * Q 1) ^ 2 = 7 + 9 * Q 1 ^ 2 := by ring
    refine Eq.trans ?_ (Surface.point₃_eta Q)
    simp only [Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
    rw [e1]
    congr 1
    · field_simp
      ring
    · ring
    · field_simp
  continuous_toFun := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact Surface.continuous_point₃ (continuous_const.mul (continuous_const.add h2))
      (h0.div_const 3) ((h1.mul (continuous_const.add (h0.pow 2)).sqrt).div_const 9)
  continuous_invFun := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    refine Surface.continuous_point₃ (continuous_const.mul h1) ?_
      (((continuous_const.mul h0).div_const _).sub continuous_const)
    refine (continuous_const.mul h2).div
      (continuous_const.add (continuous_const.mul (h1.pow 2))).sqrt fun q => ?_
    exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- The homeomorphism carries the torus `handleFun = 0` onto the standard surface of genus
one. -/
theorem handleHomeomorph_mem_standard_iff (q : EuclideanSpace ℝ (Fin 3)) :
    handleHomeomorph q ∈ Surface.standard 1 ↔ handleFun q = 0 := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h7 : √(7 + q 0 ^ 2) ^ 2 = 7 + q 0 ^ 2 := Real.sq_sqrt (by positivity)
  have eX : (√8 / 3 * (1 + q 2)) ^ 2 = 8 / 9 * (1 + q 2) ^ 2 := by
    rw [mul_pow, div_pow, h8]
    norm_num
  have eZ : (q 1 * √(7 + q 0 ^ 2) / 9) ^ 2 = q 1 ^ 2 * (7 + q 0 ^ 2) / 81 := by
    rw [div_pow, mul_pow, h7]
    norm_num
  rw [Surface.mem_standard_one_iff]
  change (q 1 * √(7 + q 0 ^ 2) / 9) ^ 2 =
    (1 - (√8 / 3 * (1 + q 2)) ^ 2 - (q 0 / 3) ^ 2) *
      ((√8 / 3 * (1 + q 2)) ^ 2 + (q 0 / 3) ^ 2 - 1 / 9) ↔ handleFun q = 0
  rw [eX, eZ]
  unfold handleFun
  constructor
  · intro h
    linear_combination (81 : ℝ) * h
  · intro h
    linear_combination (1 / 81 : ℝ) * h

/-- The homeomorphism carries the half-space `z ≤ 0` onto the half-space `x ≤ √8 / 3`. -/
theorem handleHomeomorph_zero_le_iff (q : EuclideanSpace ℝ (Fin 3)) :
    handleHomeomorph q 0 ≤ √8 / 3 ↔ q 2 ≤ 0 := by
  have h8 : (0 : ℝ) < √8 / 3 := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  change √8 / 3 * (1 + q 2) ≤ √8 / 3 ↔ q 2 ≤ 0
  rw [mul_le_iff_le_one_right h8]
  constructor <;> intro h <;> linarith

/-- The surface is homeomorphic to the part `x ≤ √8 / 3` of the standard surface of genus
one. -/
def handleSurfaceHomeomorph :
    ↥handleSurface ≃ₜ
      ↥{Q : EuclideanSpace ℝ (Fin 3) | Q ∈ Surface.standard 1 ∧ Q 0 ≤ √8 / 3} :=
  handleHomeomorph.subtype fun q =>
    and_congr (handleHomeomorph_mem_standard_iff q).symm (handleHomeomorph_zero_le_iff q).symm

/-- **The surface is a torus with one hole**: it has genus one, one boundary circle and no
puncture. -/
theorem isOfType_handleSurface : Surface.IsOfType ↥handleSurface 1 1 0 :=
  Surface.isOfType_standard_one_cut.of_homeomorph handleSurfaceHomeomorph.symm

/-- The polynomial `handleFun` is smooth. -/
theorem contMDiff_handleFun : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ handleFun :=
  contMDiff_iff_contDiff.2 (by unfold handleFun; fun_prop)

/-- The value of a linear form of `ℝ³`, written in the basis of the coordinate forms. -/
theorem proj_combination_apply (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (a • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        b • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        c • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v =
      a * v 0 + b * v 1 + c * v 2 := rfl

/-- The derivative of the polynomial `handleFun`. -/
theorem hasFDerivAt_handleFun (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt handleFun
      ((2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)) •
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (2 * p 1 * (7 + p 0 ^ 2)) •
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)) •
          (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
  have h0 := hasFDerivAt_coord 0 p
  have h1 := hasFDerivAt_coord 1 p
  have h2 := hasFDerivAt_coord 2 p
  have hs := ((((hasFDerivAt_const (1 : ℝ) p).add h2).pow 2).const_mul 8).add (h0.pow 2)
  have key := ((h1.pow 2).mul ((hasFDerivAt_const (7 : ℝ) p).add (h0.pow 2))).sub
    (((hasFDerivAt_const (9 : ℝ) p).sub hs).mul (hs.sub_const 1))
  refine key.congr_fderiv ?_
  ext v
  simp
  ring

/-- The differential of `handleFun` vanishes nowhere on the torus `handleFun = 0`. -/
theorem fderiv_handleFun_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : handleFun p = 0) :
    fderiv ℝ handleFun p ≠ 0 := by
  rw [(hasFDerivAt_handleFun p).fderiv]
  intro h
  have hx : 2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10) = 0 := by
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.single 0 1)) h
  have hy : 2 * p 1 * (7 + p 0 ^ 2) = 0 := by
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.single 1 1)) h
  have hz : 32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2) = 0 := by
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.single 2 1)) h
  have h7 : (0 : ℝ) < 7 + p 0 ^ 2 := by positivity
  have hp1 : p 1 = 0 := by
    rcases mul_eq_zero.1 hy with h' | h'
    · linarith
    · exact absurd h' h7.ne'
  unfold handleFun at hp
  rw [hp1] at hp hx
  have hs : (9 - (8 * (1 + p 2) ^ 2 + p 0 ^ 2)) * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 1) = 0 := by
    linarith
  rcases mul_eq_zero.1 hs with h9 | h1
  · have hs9 : 8 * (1 + p 2) ^ 2 + p 0 ^ 2 = 9 := by linarith
    rw [hs9] at hx hz
    have hp0 : p 0 = 0 := by linarith
    have hp2 : 1 + p 2 = 0 := by linarith
    rw [hp0, hp2] at hs9
    norm_num at hs9
  · have hs1 : 8 * (1 + p 2) ^ 2 + p 0 ^ 2 = 1 := by linarith
    rw [hs1] at hx hz
    have hp0 : p 0 = 0 := by linarith
    have hp2 : 1 + p 2 = 0 := by linarith
    rw [hp0, hp2] at hs1
    norm_num at hs1

/-- **Below the plane `z = 0` the surface is flattened onto a plane.**  Near each point of the
torus `handleFun = 0` with `z < 0` some chart of the smooth structure of `ℝ³` carries the part of
`handleSurface` in its domain onto the part of the plane `y₀ = 0` in its range. -/
theorem exists_chart_handleSurface_of_neg {p : EuclideanSpace ℝ (Fin 3)} (hp : handleFun p = 0)
    (hz : p 2 < 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ handleSurface) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  refine Manifold.exists_chart_image_levelSet
    (U := {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0}) (isOpen_lt (by fun_prop) continuous_const)
    hz (f := handleFun) contMDiff_handleFun.contMDiffOn ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact fderiv_handleFun_ne_zero hp
  · ext q
    simp only [handleSurface, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- **Along the unknot the surface is flattened onto a half-plane.**  Near each point of the
unknot, the unit circle of the plane `z = 0`, some chart of the smooth structure of `ℝ³` carries
the part of `handleSurface` in its domain onto the part of the closed half-plane `y₀ = 0`,
`y₁ ≥ 0` in its range, and the part of the unknot onto the part of the edge `y₀ = y₁ = 0`. -/
theorem exists_chart_handleSurface_of_mem_unknot {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Knot.unknot.carrier) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ handleSurface) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ Knot.unknot.carrier) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  obtain ⟨h1, h2⟩ := mem_carrier_unknot_iff.1 hp
  have hh : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => -q 2)
      (-(EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    (hasFDerivAt_coord 2 p).neg
  have hhs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : EuclideanSpace ℝ (Fin 3) => -q 2 :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have ha : 2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10) =
      2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2) := by
    rw [h2]
    ring
  have hc : 32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2) = 32 * (3 + p 0 ^ 2) := by
    rw [h2]
    ring
  have hc0 : (0 : ℝ) < 32 * (3 + p 0 ^ 2) := by positivity
  have hab : (2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) ^ 2 + (2 * p 1 * (7 + p 0 ^ 2)) ^ 2 ≠ 0 := by
    intro h0
    have e1 : 2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2) = 0 := by
      nlinarith [sq_nonneg (2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)),
        sq_nonneg (2 * p 1 * (7 + p 0 ^ 2))]
    have e2 : 2 * p 1 * (7 + p 0 ^ 2) = 0 := by
      nlinarith [sq_nonneg (2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)),
        sq_nonneg (2 * p 1 * (7 + p 0 ^ 2))]
    have hp0 : p 0 = 0 := by
      rcases mul_eq_zero.1 e1 with h' | h'
      · linarith
      · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by
      rcases mul_eq_zero.1 e2 with h' | h'
      · linarith
      · nlinarith [sq_nonneg (p 0)]
    rw [hp0, hp1] at h1
    norm_num at h1
  have hv : ((2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) •
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (2 * p 1 * (7 + p 0 ^ 2)) •
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (32 * (3 + p 0 ^ 2)) •
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      (EuclideanSpace.single 2 1) ≠ 0 := by
    rw [proj_combination_apply]
    have e : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp
    rw [e.1, e.2.1, e.2.2, mul_zero, mul_zero, zero_add, zero_add, mul_one]
    exact hc0.ne'
  have hw : ((2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) •
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (2 * p 1 * (7 + p 0 ^ 2)) •
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (32 * (3 + p 0 ^ 2)) •
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      (Surface.point₃
        (2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2) * (32 * (3 + p 0 ^ 2)))
        (2 * p 1 * (7 + p 0 ^ 2) * (32 * (3 + p 0 ^ 2)))
        (-((2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) ^ 2 + (2 * p 1 * (7 + p 0 ^ 2)) ^ 2))) = 0 := by
    rw [proj_combination_apply, Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
    ring
  have hw' : (-(EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      (Surface.point₃
        (2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2) * (32 * (3 + p 0 ^ 2)))
        (2 * p 1 * (7 + p 0 ^ 2) * (32 * (3 + p 0 ^ 2)))
        (-((2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) ^ 2 + (2 * p 1 * (7 + p 0 ^ 2)) ^ 2))) ≠ 0 := by
    change -(-((2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) ^ 2 + (2 * p 1 * (7 + p 0 ^ 2)) ^ 2)) ≠ 0
    rw [neg_neg]
    exact hab
  refine Manifold.exists_chart_image_levelSet_edge (U := Set.univ) isOpen_univ (Set.mem_univ p)
    (f := handleFun) (h := fun q => -q 2) contMDiff_handleFun.contMDiffOn hhs.contMDiffOn
    (v := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
    (w := Surface.point₃
      (2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2) * (32 * (3 + p 0 ^ 2)))
      (2 * p 1 * (7 + p 0 ^ 2) * (32 * (3 + p 0 ^ 2)))
      (-((2 * p 0 * (p 1 ^ 2 + 6 + 2 * p 0 ^ 2)) ^ 2 + (2 * p 1 * (7 + p 0 ^ 2)) ^ 2)))
    ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_handleFun p).fderiv, ha, hc]
    exact hv
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_handleFun p).fderiv, ha, hc]
    exact hw
  · rw [mfderiv_eq_fderiv, hh.fderiv]
    exact hw'
  · ext q
    simp [handleSurface]
  · ext q
    simp [mem_carrier_unknot_iff_handleFun]

end Knot
