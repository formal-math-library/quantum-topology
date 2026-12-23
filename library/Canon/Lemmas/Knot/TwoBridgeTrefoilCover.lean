/-
The lens space `L(3, 1)` is the double covering of the 3-sphere branched along a trefoil.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.StereographicLinking
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilMirror
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.Manifold3.LensSpace.TrefoilCover

/-!
# The double covering of the 3-sphere branched along a trefoil

The lens space `L(3, 1)` is a double covering of the 3-sphere branched along the torus knot
`T(-3, 2)`, the curve `t ↦ (e^{2it}, e^{-3it}) / √2` on the Clifford torus: the covering map is
`Manifold3.TrefoilCover.lensTrefoilMap`.  The left-handed trefoil is isotopic to this torus knot,
and following the covering map by a reflection of the sphere gives a covering branched along a
knot isotopic to the right-handed trefoil.  As the double covering branched along a knot is
unique, the covering space of every double covering of the 3-sphere branched along a trefoil is
`L(3, 1)`.

Nothing here uses the definition of two-bridge knots.

## Main results

* `Knot.TwoBridgeTrefoil.carrier_torusKnot_neg_three_two`: the image of the torus knot `T(-3, 2)`
  is the branch set of `lensTrefoilMap`.
* `Knot.TwoBridgeTrefoil.exists_isDoubleBranchedCover_leftTrefoil`,
  `Knot.TwoBridgeTrefoil.exists_isDoubleBranchedCover_rightTrefoil`: each trefoil is isotopic to
  a knot of bridge number two along which `L(3, 1)` is a double branched covering of the sphere.
* `Knot.TwoBridgeTrefoil.nonempty_homeomorph_lensSpace_of_isotopic_leftTrefoil`,
  `Knot.TwoBridgeTrefoil.nonempty_homeomorph_lensSpace_of_isotopic_rightTrefoil`: every double
  covering of the sphere branched along a knot isotopic to a trefoil has covering space `L(3, 1)`.
* `Knot.TwoBridgeTrefoil.eq_of_homeomorph_lensSpace`: homeomorphic lens spaces have the same
  order.
-/

open Metric Knot.OpenBook
open scoped Manifold ComplexConjugate

noncomputable section

namespace Manifold3.TrefoilCover

/-- **The lens space `L(3, 1)` is a double covering of the 3-sphere branched along a trefoil.**
The map `lensTrefoilMap` is a double covering of the unit sphere of `ℝ⁴ = ℂ²` branched along the
set of the points `(√2 a², 2 conj a³)` with `|a|² = 1/2`, which is the curve
`t ↦ (e^{2it}, e^{-3it}) / √2` on the Clifford torus. -/
theorem isDoubleBranchedCover_lensTrefoilMap :
    IsDoubleBranchedCover lensTrefoilMap
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ a : ℂ, ‖a‖ ^ 2 = 1 / 2 ∧
        z₁ (y : EuclideanSpace ℝ (Fin 4)) = (Real.sqrt 2 : ℂ) * a ^ 2 ∧
        z₂ (y : EuclideanSpace ℝ (Fin 4)) = 2 * conj a ^ 3} := by
  rw [← image_lensTrefoilMap_fixed]
  exact ⟨fun _ hx => isEvenlyCovered_lensTrefoilMap hx, fun b hb =>
    (BranchedCover.exists_charts_sq_iff_polarDouble _ _ b).1 (exists_charts_sq_lensTrefoilMap hb)⟩

/-- The map `lensTrefoilMap` followed by a homeomorphism `e` of the 3-sphere is a double covering
of the sphere branched along the image under `e` of the curve `t ↦ (e^{2it}, e^{-3it}) / √2`.
With a reflection for `e` the branch set is the mirror image of the trefoil. -/
theorem isDoubleBranchedCover_homeomorph_comp_lensTrefoilMap
    (e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsDoubleBranchedCover (e ∘ lensTrefoilMap)
      (e '' {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ a : ℂ, ‖a‖ ^ 2 = 1 / 2 ∧
        z₁ (y : EuclideanSpace ℝ (Fin 4)) = (Real.sqrt 2 : ℂ) * a ^ 2 ∧
        z₂ (y : EuclideanSpace ℝ (Fin 4)) = 2 * conj a ^ 3}) :=
  BranchedCover.isDoubleBranchedCover_homeomorph_comp isDoubleBranchedCover_lensTrefoilMap e

end Manifold3.TrefoilCover

namespace Knot

namespace TwoBridgeTrefoil

/-! ### The torus knot `T(-3, 2)` as a branch set -/

/-- The point `e^{it} / √2` of the circle of radius `1 / √2` in the complex plane. -/
def halfExp (t : ℝ) : ℂ := ((1 / √2 : ℝ) : ℂ) * Complex.exp (t * Complex.I)

/-- The point `e^{it} / √2` has squared norm `1 / 2`. -/
theorem norm_halfExp_sq (t : ℝ) : ‖halfExp t‖ ^ 2 = 1 / 2 := by
  unfold halfExp
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Every complex number of squared norm `1 / 2` is a point `e^{it} / √2`. -/
theorem exists_eq_halfExp {a : ℂ} (ha : ‖a‖ ^ 2 = 1 / 2) : ∃ t : ℝ, a = halfExp t := by
  refine ⟨Complex.arg a, ?_⟩
  have hn : ‖a‖ = 1 / √2 := by
    have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg a) (by positivity) two_ne_zero).1 (ha.trans h2.symm)
  unfold halfExp
  rw [← hn]
  exact (Complex.norm_mul_exp_arg_mul_I a).symm

/-- The square of `e^{it} / √2`, times `√2`, is `e^{2it} / √2`. -/
theorem sqrt_two_mul_halfExp_sq (t : ℝ) :
    (√2 : ℂ) * halfExp t ^ 2 = ((1 / √2 : ℝ) : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) ^ 2 = ((1 / √2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
  have he : Complex.exp ((2 * t : ℝ) * Complex.I) = Complex.exp (t * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  unfold halfExp
  rw [he, mul_pow, ← mul_assoc, h2]

/-- The cube of the conjugate of `e^{it} / √2`, times `2`, is `e^{-3it} / √2`. -/
theorem two_mul_conj_halfExp_cube (t : ℝ) :
    2 * conj (halfExp t) ^ 3 =
      ((1 / √2 : ℝ) : ℂ) * Complex.exp ((-(3 * t) : ℝ) * Complex.I) := by
  have h2 : (2 : ℂ) * ((1 / √2 : ℝ) : ℂ) ^ 3 = ((1 / √2 : ℝ) : ℂ) := by
    have h2' : ((2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) ^ 3 = ((1 / √2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs0 : (√2 : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith
    simpa using h2'
  have he : Complex.exp ((-(3 * t) : ℝ) * Complex.I) =
      conj (Complex.exp (t * Complex.I)) ^ 3 := by
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  unfold halfExp
  rw [he, map_mul, Complex.conj_ofReal, mul_pow, ← mul_assoc, h2]

/-- The first complex coordinate of the point of the torus knot `T(-3, 2)` at time `t` is
`e^{2it} / √2`. -/
theorem z₁_torusCurve (t : ℝ) :
    z₁ (torusCurve (-3) 2 0 t) = ((1 / √2 : ℝ) : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I) := by
  rw [← TrefoilTorus.family_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold z₁
  rw [TrefoilTorus.family_apply_zero, TrefoilTorus.family_apply_one]
  push_cast
  ring

/-- The second complex coordinate of the point of the torus knot `T(-3, 2)` at time `t` is
`e^{-3it} / √2`. -/
theorem z₂_torusCurve (t : ℝ) :
    z₂ (torusCurve (-3) 2 0 t) =
      ((1 / √2 : ℝ) : ℂ) * Complex.exp ((-(3 * t) : ℝ) * Complex.I) := by
  rw [← TrefoilTorus.family_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  unfold z₂
  rw [TrefoilTorus.family_apply_two, TrefoilTorus.family_apply_three, TrefoilTorus.kepC_one,
    TrefoilTorus.kepS_one]
  simp only [sub_self, zero_mul, Real.cos_zero, Real.sin_zero]
  push_cast
  ring

/-- **The image of the torus knot `T(-3, 2)`** is the set of the points `(√2 a², 2 conj a³)` of
the unit sphere of `ℝ⁴ = ℂ²` with `|a|² = 1/2`, the branch set of the map
`Manifold3.TrefoilCover.lensTrefoilMap`. -/
theorem carrier_torusKnot_neg_three_two (h : Int.gcd (-3) 2 = 1) :
    (torusKnot (-3) 2 h).carrier =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ a : ℂ, ‖a‖ ^ 2 = 1 / 2 ∧
        z₁ (y : EuclideanSpace ℝ (Fin 4)) = (√2 : ℂ) * a ^ 2 ∧
        z₂ (y : EuclideanSpace ℝ (Fin 4)) = 2 * conj a ^ 3} := by
  have hc : ∀ (i : Fin 1) (t : ℝ),
      ((torusKnot (-3) 2 h) i t : EuclideanSpace ℝ (Fin 4)) = torusCurve (-3) 2 0 t :=
    fun _ _ => rfl
  ext y
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨halfExp t, norm_halfExp_sq t, ?_, ?_⟩
    · rw [hc, z₁_torusCurve, sqrt_two_mul_halfExp_sq]
    · rw [hc, z₂_torusCurve, two_mul_conj_halfExp_cube]
  · rintro ⟨a, ha, h1, h2⟩
    obtain ⟨t, rfl⟩ := exists_eq_halfExp ha
    refine ⟨0, t, BranchedCover.sphere_ext ?_ ?_⟩
    · rw [hc, z₁_torusCurve, h1, sqrt_two_mul_halfExp_sq]
    · rw [hc, z₂_torusCurve, h2, two_mul_conj_halfExp_cube]

/-! ### A knot of `ℝ³` whose image is the torus knot -/

/-- The torus knot `T(-3, 2)` misses the pole of the 3-sphere. -/
theorem torusKnot_ne_spherePole (h : Int.gcd (-3) 2 = 1) (i : Fin 1) (t : ℝ) :
    (torusKnot (-3) 2 h) i t ≠ spherePole := by
  intro heq
  have h1 : z₁ ((torusKnot (-3) 2 h) i t : EuclideanSpace ℝ (Fin 4)) =
      z₁ (spherePole : EuclideanSpace ℝ (Fin 4)) := by rw [heq]
  have h2 : z₁ (spherePole : EuclideanSpace ℝ (Fin 4)) = 0 := by
    simp [z₁, spherePole]
  have h3 : ((torusKnot (-3) 2 h) i t : EuclideanSpace ℝ (Fin 4)) = torusCurve (-3) 2 0 t := rfl
  rw [h2, h3, z₁_torusCurve] at h1
  have h4 : ((1 / √2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  exact mul_ne_zero h4 (Complex.exp_ne_zero _) h1

/-- The torus knot `T(-3, 2)` is the image in the 3-sphere of a knot of `ℝ³`, which is isotopic
to the left-handed trefoil and has bridge number two. -/
theorem exists_toSphere_eq_torusKnot (h : Int.gcd (-3) 2 = 1) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K₀.toSphere = torusKnot (-3) 2 h ∧ leftTrefoil.IsotopicB K₀ ∧ bridgeNumber K₀ = 2 := by
  obtain ⟨K₀, hK₀, -⟩ := Link.exists_toSphere_eq (torusKnot (-3) 2 h) (torusKnot_ne_spherePole h)
  have hiso : leftTrefoil.IsotopicB K₀ := by
    apply Link.isotopic_toSphere_iff.1
    rw [hK₀]
    exact TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot h
  exact ⟨K₀, hK₀, hiso, (bridgeNumber_eq_of_isotopic hiso).symm.trans bridgeNumber_leftTrefoil⟩

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere maps the image of a link
of `ℝ³` onto the image of its mirror image. -/
theorem sphereReflect_image_carrier_toSphere {n : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    sphereReflect '' K.toSphere.carrier = K.mirror.toSphere.carrier := by
  simp only [Link.toSphere, Link.mirror, Link.carrier_map, Set.image_image]
  exact Set.image_congr fun p _ => sphereReflect_stereoInv p

/-! ### The lens space `L(3, 1)` over the trefoils -/

/-- The left-handed trefoil is isotopic to a knot of `ℝ³` of bridge number two along whose image
the lens space `L(3, 1)` is a double branched covering of the 3-sphere. -/
theorem exists_isDoubleBranchedCover_leftTrefoil :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, leftTrefoil.IsotopicB K₀ ∧
      bridgeNumber K₀ = 2 ∧ Manifold3.IsDoubleBranchedCover
        Manifold3.TrefoilCover.lensTrefoilMap K₀.toSphere.carrier := by
  have h : Int.gcd (-3) 2 = 1 := by decide
  obtain ⟨K₀, hK₀, hiso, hb⟩ := exists_toSphere_eq_torusKnot h
  refine ⟨K₀, hiso, hb, ?_⟩
  rw [hK₀, carrier_torusKnot_neg_three_two]
  exact Manifold3.TrefoilCover.isDoubleBranchedCover_lensTrefoilMap

/-- The right-handed trefoil is isotopic to a knot of `ℝ³` of bridge number two along whose
image the lens space `L(3, 1)` is a double branched covering of the 3-sphere: the covering map
of the left-handed trefoil followed by a reflection of the sphere. -/
theorem exists_isDoubleBranchedCover_rightTrefoil :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, rightTrefoil.IsotopicB K₀ ∧
      bridgeNumber K₀ = 2 ∧ Manifold3.IsDoubleBranchedCover
        (sphereReflect ∘ Manifold3.TrefoilCover.lensTrefoilMap) K₀.toSphere.carrier := by
  have h : Int.gcd (-3) 2 = 1 := by decide
  obtain ⟨K₀, hK₀, hiso, -⟩ := exists_toSphere_eq_torusKnot h
  have hiso' : rightTrefoil.IsotopicB K₀.mirror := hiso.map _ _ _ _
  refine ⟨K₀.mirror, hiso',
    (bridgeNumber_eq_of_isotopic hiso').symm.trans bridgeNumber_rightTrefoil, ?_⟩
  rw [← sphereReflect_image_carrier_toSphere, hK₀, carrier_torusKnot_neg_three_two]
  exact Manifold3.TrefoilCover.isDoubleBranchedCover_homeomorph_comp_lensTrefoilMap sphereReflect

/-- **The double branched covering of the left-handed trefoil is `L(3, 1)`.**  The covering
space of every double covering of the 3-sphere branched along a knot isotopic to the left-handed
trefoil is homeomorphic to the lens space `L(3, 1)`. -/
theorem nonempty_homeomorph_lensSpace_of_isotopic_leftTrefoil
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB leftTrefoil.toSphere) {M : Type*} [TopologicalSpace M]
    {π : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : Manifold3.IsDoubleBranchedCover π K.carrier) :
    Nonempty (M ≃ₜ Manifold3.LensSpace 3 1) := by
  obtain ⟨K₀, hiso, -, hπ₀⟩ := exists_isDoubleBranchedCover_leftTrefoil
  exact Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    (hK.trans (Link.isotopic_toSphere_iff.2 hiso)) hπ hπ₀

/-- **The double branched covering of the right-handed trefoil is `L(3, 1)`.**  The covering
space of every double covering of the 3-sphere branched along a knot isotopic to the
right-handed trefoil is homeomorphic to the lens space `L(3, 1)`. -/
theorem nonempty_homeomorph_lensSpace_of_isotopic_rightTrefoil
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB rightTrefoil.toSphere) {M : Type*} [TopologicalSpace M]
    {π : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : Manifold3.IsDoubleBranchedCover π K.carrier) :
    Nonempty (M ≃ₜ Manifold3.LensSpace 3 1) := by
  obtain ⟨K₀, hiso, -, hπ₀⟩ := exists_isDoubleBranchedCover_rightTrefoil
  exact Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    (hK.trans (Link.isotopic_toSphere_iff.2 hiso)) hπ hπ₀

/-- Homeomorphic lens spaces `L(p, m)` and `L(p', m')`, with `p, p' ≥ 1` and `m`, `m'` coprime
to `p`, `p'`, have `p = p'`: the order is the number of elements of the fundamental group. -/
theorem eq_of_homeomorph_lensSpace {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') {m m' : ℤ}
    (hpm : IsCoprime (p : ℤ) m) (hpm' : IsCoprime (p' : ℤ) m')
    (e : Nonempty (Manifold3.LensSpace p m ≃ₜ Manifold3.LensSpace p' m')) : p = p' := by
  by_contra hne
  obtain ⟨e⟩ := e
  exact (Manifold3.ComplexSphere.isEmpty_homeomorph_of_cyclic_of_ne
    (f := Manifold3.LensSpace.mk p m) (f' := Manifold3.LensSpace.mk p' m')
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hpm
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p m))
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p' hp'.ne') hp' hpm'
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p' m')) hne).false e

end TwoBridgeTrefoil

end Knot
