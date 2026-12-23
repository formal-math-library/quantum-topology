/-
The flat unit disc of Euclidean 3-space and the unit circle that bounds it.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Flattening
import Canon.Lemmas.Manifold.LevelSetChart
import Canon.Lemmas.Surface.DiscType

/-!
# The flat unit disc of Euclidean 3-space

The flat unit disc of `ℝ³` is the set `x₂ = 0`, `x₀² + x₁² ≤ 1`; its rim is the unit circle of
the plane `x₂ = 0`, the image of the unknot `Knot.unknot`.  This file contains lemmas only, none
of which names a notion defined above `Knot.unknot`:

* `Knot.mem_carrier_unknot_iff`: the image of the unknot is the unit circle of the plane `x₂ = 0`;
* `Knot.planeDiscHomeomorph`, `Knot.isOfType_planeDisc`: the flat unit disc is a closed disc, a
  surface of genus zero with one boundary circle;
* `Knot.exists_chart_image_of_eq_plane`, `Knot.exists_chart_image_of_eq_disc`: a set that agrees
  near a point with the plane `x₂ = 0`, or with the flat unit disc near a point of its rim, is
  carried by a chart onto a piece of a plane, or of a half-plane;
* `Knot.false_of_chart_image_eq_halfSpace`: no chart carries a piece of the flat unit disc onto a
  piece of a half-space.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The image of the unknot of `ℝ³` is the unit circle of the plane `x₂ = 0`. -/
theorem mem_carrier_unknot_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ Knot.unknot.carrier ↔ p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0 := by
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    change (unknotCurve t) 0 ^ 2 + (unknotCurve t) 1 ^ 2 = 1 ∧ (unknotCurve t) 2 = 0
    simp [unknotCurve]
  · rintro ⟨h1, h2⟩
    refine ⟨0, Complex.arg ⟨p 0, p 1⟩, ?_⟩
    change unknotCurve _ = p
    have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1, Real.sqrt_one]
    have hc := Complex.cos_arg (x := ⟨p 0, p 1⟩) (by
      intro h0; rw [h0] at hn; simp at hn)
    have hs := Complex.sin_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at hc hs
    ext i
    fin_cases i
    · simp [unknotCurve, hc]
    · simp [unknotCurve, hs]
    · simp [unknotCurve, h2]

/-- The flat unit disc of `ℝ³` is homeomorphic to the closed unit disc of the plane, by
forgetting the last coordinate. -/
def planeDiscHomeomorph :
    ↥{x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun x := ⟨!₂[(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1], by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two]
    simpa using x.2.2⟩
  invFun y := ⟨!₂[(y : EuclideanSpace ℝ (Fin 2)) 0, (y : EuclideanSpace ℝ (Fin 2)) 1, 0], by
    have hy := y.2
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two] at hy
    exact ⟨by simp, by simpa using hy⟩⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp
    · simp
    · simpa using x.2.1.symm
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    · exact continuous_const

/-- The flat unit disc of `ℝ³` is a surface of genus zero with one boundary circle and no
puncture. -/
theorem isOfType_planeDisc :
    Surface.IsOfType ↥{x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} 0 1 0 :=
  Surface.isOfType_closedBall_euclidean.of_homeomorph planeDiscHomeomorph.symm

/-- The flat unit disc of `ℝ³` is compact. -/
theorem compactSpace_planeDisc :
    CompactSpace ↥{x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  planeDiscHomeomorph.symm.compactSpace

/-! ### Flattening charts -/

/-- A coordinate of `ℝ³` is a smooth function. -/
theorem contMDiff_coord (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i :=
  contMDiff_iff_contDiff.2 (by fun_prop)

/-- The derivative of a coordinate of `ℝ³`. -/
theorem hasFDerivAt_coord (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
  ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)

/-- **A set that agrees with a coordinate plane near a point is flattened by a chart there.**  If
the set `F` of `ℝ³` agrees with the plane `x₂ = 0` on an open neighbourhood `U` of `p`, then some
chart of the smooth structure of `ℝ³`, defined at `p`, carries the part of `F` in its domain onto
the part of the plane `y₀ = 0` in its range. -/
theorem exists_chart_image_of_eq_plane {F U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ U) (hF : F ∩ U = {x | x 2 = 0} ∩ U) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  refine Manifold.exists_chart_image_levelSet hU hp (f := fun x => x 2)
    (contMDiff_coord 2).contMDiffOn ?_ hF
  rw [mfderiv_eq_fderiv, (hasFDerivAt_coord 2 p).fderiv]
  intro h0
  have h1 : (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (EuclideanSpace.single 2 1) = 0 := by rw [h0]; rfl
  simp at h1

/-- **A set that agrees with the flat unit disc near a point of its rim is flattened by a chart
onto a half-plane.**  If on an open neighbourhood `U` of a point `p` off the axis `x₀ = x₁ = 0`
the set `F` of `ℝ³` agrees with the flat disc `x₂ = 0`, `x₀² + x₁² ≤ 1` and the set `C` with the
unit circle of the plane `x₂ = 0`, then some chart of the smooth structure of `ℝ³`, defined at
`p`, carries the part of `F` in its domain onto the part of the half-plane `y₀ = 0`, `y₁ ≥ 0` in
its range and the part of `C` onto the part of the edge `y₀ = y₁ = 0`. -/
theorem exists_chart_image_of_eq_disc {F C U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ U) (hp0 : p 0 ^ 2 + p 1 ^ 2 ≠ 0)
    (hF : F ∩ U = {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∩ U)
    (hC : C ∩ U = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} ∩ U) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ F) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ C) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 0 ^ 2 - x 1 ^ 2 :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have h1 : (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (EuclideanSpace.single 2 1) ≠ 0 := by simp
  have h2 : (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      !₂[p 0, p 1, 0] = 0 := by simp
  have h3 : (-(2 * p 0) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      - (2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      !₂[p 0, p 1, 0] ≠ 0 := by
    intro h
    apply hp0
    have h' : -(2 * p 0) * p 0 - 2 * p 1 * p 1 = (0 : ℝ) := by simpa using h
    nlinarith
  refine Manifold.exists_chart_image_levelSet_edge hU hp (f := fun x => x 2)
    (h := fun x => 1 - x 0 ^ 2 - x 1 ^ 2) (contMDiff_coord 2).contMDiffOn hh.contMDiffOn
    (v := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
    (w := (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))) ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_coord 2 p).fderiv]
    exact h1
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_coord 2 p).fderiv]
    exact h2
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_one_sub_sq p).fderiv]
    exact h3
  · rw [hF]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, sub_nonneg]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · rw [hC]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h1⟩

/-! ### Charts that do not exist -/

/-- **A subset of a plane is not a solid region.**  No partial homeomorphism of `ℝ³` defined at a
point `p` of a subset `S` of the plane `x₂ = 0` carries the part of `S` in its domain onto the
part of the closed half-space `y₀ ≤ 0` in its range: the half-space has interior points near each
of its points, and the plane has none. -/
theorem false_of_chart_image_eq_halfSpace
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ x ∈ S, x 2 = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hpS : p ∈ S)
    (H : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 ≤ 0}) : False := by
  have hq : φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0} :=
    H ▸ Set.mem_image_of_mem φ ⟨hp, hpS⟩
  -- a point of the range with negative first coordinate
  obtain ⟨y₁, hy₁, hy₁0⟩ : ∃ y ∈ φ.target, y 0 < 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) hq.1
    refine ⟨φ p + (-(ε / 2)) • EuclideanSpace.single 0 1, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, PiLp.norm_single, norm_neg,
        Real.norm_eq_abs, abs_of_pos (by linarith), norm_one, mul_one]
      linarith
    · have h0 : φ p 0 ≤ 0 := hq.2
      simp
      linarith
  have hW : IsOpen (φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 < 0}) :=
    φ.open_target.inter (isOpen_lt (by fun_prop) continuous_const)
  have hV := φ.isOpen_inter_preimage hW
  have hVS : φ.source ∩ φ ⁻¹' (φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 < 0}) ⊆ S := by
    rintro x ⟨hx, hxt, hx0⟩
    have hx' : φ x ∈ φ '' (φ.source ∩ S) := by
      rw [H]
      exact ⟨hxt, (le_of_lt hx0 : φ x 0 ≤ 0)⟩
    obtain ⟨x', ⟨hx's, hx'S⟩, hxx'⟩ := hx'
    rwa [← φ.injOn hx's hx hxx']
  have hx₁ : φ.symm y₁ ∈ φ.source ∩ φ ⁻¹' (φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 < 0}) :=
    ⟨φ.map_target hy₁, by rw [Set.mem_preimage, φ.right_inv hy₁]; exact ⟨hy₁, hy₁0⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hx₁
  have hx₂ : φ.symm y₁ + (ε / 2) • EuclideanSpace.single 2 1 ∈ Metric.ball (φ.symm y₁) ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (by linarith), norm_one, mul_one]
    linarith
  have h1 := hS _ (hVS hx₁)
  have h2 := hS _ (hVS (hball hx₂))
  simp [h1] at h2
  linarith

end Knot
