/-
The similarities of the Euclidean plane and their extensions to hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Topology.MetricSpace.DilationEquiv

/-!
# Similarities of the plane

The similarities of the Euclidean plane `ℂ` form a group. Each of them multiplies all distances by
one positive number, its stretch factor, and extends to an isometry of the upper half-space, which
multiplies heights by the stretch factor.

## Main definitions

* `FurtherNotions.planeSimilarities`: the group of the similarities of `ℂ`.
* `FurtherNotions.planeSimilarities.stretch g`: the stretch factor of the similarity `g`.
* `FurtherNotions.planeSimilarities.extend`: the extension of similarities to isometries of the upper
  half-space.
-/

open Topology Filter Hyperbolic

noncomputable section

namespace FurtherNotions

/-- The group of the similarities of the Euclidean plane `ℂ`: the bijections of `ℂ` that multiply
all distances by one positive number. -/
abbrev planeSimilarities : Subgroup (Equiv.Perm ℂ) :=
  (DilationEquiv.toPerm : (ℂ ≃ᵈ ℂ) →* Equiv.Perm ℂ).range

namespace planeSimilarities

/-- The number by which a similarity of `ℂ` multiplies all distances. -/
def stretch (g : planeSimilarities) : ℝ :=
  ‖g • (1 : ℂ) - g • (0 : ℂ)‖

/-- A similarity of the plane multiplies all distances by its stretch factor. -/
theorem norm_smul_sub_smul (g : planeSimilarities) (z w : ℂ) :
    ‖g • z - g • w‖ = stretch g * ‖z - w‖ := by
  obtain ⟨_, e, rfl⟩ := g
  have h (x y : ℂ) : ‖e x - e y‖ = Dilation.ratio e * ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact Dilation.dist_eq e x y
  have h1 : stretch ⟨_, e, rfl⟩ = ‖e 1 - e 0‖ := rfl
  change ‖e z - e w‖ = _
  rw [h1, h, h, sub_zero, norm_one, mul_one]

/-- The stretch factor of a similarity is positive. -/
theorem stretch_pos (g : planeSimilarities) : 0 < stretch g := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun h => one_ne_zero (α := ℂ) ?_)
  exact MulAction.injective g h

/-- The stretch factor of a product of similarities is the product of their stretch factors. -/
theorem stretch_mul (g h : planeSimilarities) : stretch (g * h) = stretch g * stretch h := by
  rw [stretch, mul_smul, mul_smul, norm_smul_sub_smul]
  rfl

/-- The stretch factor of the identity is one. -/
theorem stretch_one : stretch 1 = 1 := by
  change ‖(1 : ℂ) - 0‖ = 1
  rw [sub_zero, norm_one]

/-- A similarity of the plane is continuous. -/
theorem continuous_smul (g : planeSimilarities) : Continuous fun z : ℂ => g • z := by
  obtain ⟨_, e, rfl⟩ := g
  exact e.toHomeomorph.continuous

/-- Two similarities of the plane that agree on a nonempty open set are equal. -/
theorem eq_of_forall_mem_smul_eq (g h : planeSimilarities) (U : Set ℂ) (hU : IsOpen U)
    (hne : U.Nonempty) (hgh : ∀ x ∈ U, g • x = h • x) : g = h := by
  obtain ⟨x, hx⟩ := hne
  -- near any point in any direction there is another point of `U`
  have hnear (u : ℂ) : ∃ ε : ℝ, 0 < ε ∧ x + ε * u ∈ U := by
    have h1 : Tendsto (fun ε : ℝ => x + ε * u) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun ε : ℝ => x + (ε : ℂ) * u := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((h1.eventually (hU.mem_nhds hx)).and self_mem_nhdsWithin).exists.imp fun _ h => h.symm
  have hr : stretch g = stretch h := by
    obtain ⟨ε, hε, hy⟩ := hnear 1
    have h1 := norm_smul_sub_smul g (x + ε * 1) x
    rw [hgh _ hy, hgh _ hx, norm_smul_sub_smul, add_sub_cancel_left, mul_one] at h1
    exact (mul_right_cancel₀ (norm_ne_zero_iff.2 (Complex.ofReal_ne_zero.2 hε.ne')) h1).symm
  refine Subtype.ext (Equiv.ext fun z => ?_)
  change g • z = h • z
  -- the points of `U` have equal distances from both values
  have hd (y : ℂ) (hy : y ∈ U) : ‖g • z - g • y‖ = ‖h • z - g • y‖ := by
    rw [norm_smul_sub_smul, hgh y hy, norm_smul_sub_smul, hr]
  have hg : Tendsto (fun ε : ℝ => g⁻¹ • (g • x + ε * (g • z - h • z))) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun ε : ℝ => g⁻¹ • (g • x + (ε : ℂ) * (g • z - h • z)) :=
      (continuous_smul g⁻¹).comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hy, hε⟩ := ((hg.eventually (hU.mem_nhds hx)).and self_mem_nhdsWithin).exists
  have h0 := hd x hx
  have h1 := hd _ hy
  rw [smul_inv_smul] at h1
  have hε' : (0 : ℝ) < ε := hε
  refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
  have h2 := congrArg (· ^ 2) h0
  have h3 := congrArg (· ^ 2) h1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im] at h2 h3 ⊢
  have h4 : ε * ((((g • z).re - (h • z).re) * ((g • z).re - (h • z).re)) +
      ((g • z).im - (h • z).im) * ((g • z).im - (h • z).im)) = 0 := by
    linear_combination (h2 - h3) / 2
  exact (mul_eq_zero.1 h4).resolve_left hε'.ne'

/-- A similarity `g` of the plane acts on the upper half-space: as `g` on the plane coordinate, and
on heights as multiplication by the stretch factor of `g`. -/
def extendFun (g : planeSimilarities) (p : Hyperbolic.UpperHalfSpace) : Hyperbolic.UpperHalfSpace :=
  .mk (g • p.z) (stretch g * p.t) (mul_pos (stretch_pos g) p.t_pos)

/-- Products of similarities act as composites on the upper half-space. -/
theorem extendFun_mul (g h : planeSimilarities) (p : Hyperbolic.UpperHalfSpace) :
    extendFun (g * h) p = extendFun g (extendFun h p) :=
  Hyperbolic.UpperHalfSpace.ext (mul_smul g h p.z) (by
    change stretch (g * h) * p.t = stretch g * (stretch h * p.t)
    rw [stretch_mul, mul_assoc])

/-- The identity of the plane acts as the identity on the upper half-space. -/
theorem extendFun_one (p : Hyperbolic.UpperHalfSpace) : extendFun 1 p = p :=
  Hyperbolic.UpperHalfSpace.ext rfl (by
    change stretch 1 * p.t = p.t
    rw [stretch_one, one_mul])

/-- Similarities of the plane act on the upper half-space by isometries of the hyperbolic metric. -/
theorem dist_extendFun (g : planeSimilarities) (p q : Hyperbolic.UpperHalfSpace) :
    dist (extendFun g p) (extendFun g q) = dist p q := by
  have hr := stretch_pos g
  have h1 : Complex.normSq (g • p.z - g • q.z) + (stretch g * p.t - stretch g * q.t) ^ 2 =
      stretch g ^ 2 * (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    rw [Complex.normSq_eq_norm_sq, norm_smul_sub_smul, Complex.normSq_eq_norm_sq]
    ring
  have h2 : stretch g * p.t * (stretch g * q.t) = stretch g ^ 2 * (p.t * q.t) := by ring
  rw [Hyperbolic.UpperHalfSpace.dist_eq, Hyperbolic.UpperHalfSpace.dist_eq]
  change 2 * Real.arsinh (√(Complex.normSq (g • p.z - g • q.z) +
    (stretch g * p.t - stretch g * q.t) ^ 2) / (2 * √(stretch g * p.t * (stretch g * q.t)))) = _
  rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
    mul_left_comm, mul_div_mul_left _ _ hr.ne']

/-- The extension of the similarities of the plane to isometries of the upper half-space. -/
def extend : planeSimilarities →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) where
  toFun g :=
    ⟨⟨extendFun g, extendFun g⁻¹, fun p => by rw [← extendFun_mul, inv_mul_cancel, extendFun_one],
      fun p => by rw [← extendFun_mul, mul_inv_cancel, extendFun_one]⟩,
      Isometry.of_dist_eq (dist_extendFun g)⟩
  map_one' := IsometryEquiv.ext extendFun_one
  map_mul' g h := IsometryEquiv.ext (extendFun_mul g h)

/-- The extension of a similarity `g` is `g` on the plane coordinate. -/
theorem extend_z (g : planeSimilarities) (p : Hyperbolic.UpperHalfSpace) :
    (extend g p).z = g • p.z := rfl

/-- The extension of a similarity multiplies heights by the stretch factor. -/
theorem extend_t (g : planeSimilarities) (p : Hyperbolic.UpperHalfSpace) :
    (extend g p).t = stretch g * p.t := rfl

/-- The affine bijection `z ↦ a z + b` of the plane. -/
def affinePerm (a b : ℂ) (ha : a ≠ 0) : Equiv.Perm ℂ where
  toFun z := a * z + b
  invFun z := a⁻¹ * (z - b)
  left_inv z := by
    change a⁻¹ * (a * z + b - b) = z
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  right_inv z := by
    change a * (a⁻¹ * (z - b)) + b = z
    rw [mul_inv_cancel_left₀ ha, sub_add_cancel]

/-- The similarity `z ↦ a z + b` of the plane. -/
def affine (a b : ℂ) (ha : a ≠ 0) : planeSimilarities :=
  ⟨affinePerm a b ha, ⟨affinePerm a b ha, ‖a‖₊, nnnorm_ne_zero_iff.2 ha, fun x y => by
    change edist (a * x + b) (a * y + b) = _
    rw [edist_add_right, edist_nndist, edist_nndist, nndist_eq_nnnorm, nndist_eq_nnnorm,
      ← mul_sub, nnnorm_mul, ENNReal.coe_mul]⟩, rfl⟩

/-- The similarity `z ↦ a z + b` takes `z` to `a z + b`. -/
theorem affine_smul (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affine a b ha • z = a * z + b := rfl

/-- The stretch factor of `z ↦ a z + b` is `|a|`. -/
theorem stretch_affine (a b : ℂ) (ha : a ≠ 0) :
    stretch (affine a b ha) = ‖a‖ := by
  rw [stretch, affine_smul, affine_smul, add_sub_add_right_eq_sub, mul_one,
    mul_zero, sub_zero]

/-- The similarity `z ↦ a z + b` takes convex hulls to convex hulls. -/
theorem affine_image_convexHull (a b : ℂ) (ha : a ≠ 0) (V : Set ℂ) :
    (fun z => affine a b ha • z) '' convexHull ℝ V =
      convexHull ℝ ((fun z => affine a b ha • z) '' V) := by
  let f : ℂ →ᵃ[ℝ] ℂ := (LinearMap.mulLeft ℝ a).toAffineMap + AffineMap.const ℝ ℂ b
  exact f.image_convexHull V

end planeSimilarities

end FurtherNotions
