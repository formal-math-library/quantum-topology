/-
From homeomorphisms of Euclidean 3-space to homeomorphisms of the 3-sphere, and the resulting
criterion for a subset of 3-space not to be carried onto the round circle.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# From `ℝ³` to the 3-sphere

The inverse stereographic projection `Knot.stereoInv` exhibits the unit sphere of `ℝ⁴` as the
one-point compactification of `ℝ³`.  Hence every self-homeomorphism of `ℝ³` extends to a
self-homeomorphism of the 3-sphere, and a self-homeomorphism of `ℝ³` that carries a set `T` onto a
set `U` yields a homeomorphism between the complements of their images in the 3-sphere.

The image of the plane unit circle `Knot.unknotCurve` is a great circle, whose complement has an
infinite cyclic fundamental group.  So a subset `T` of `ℝ³` is not carried onto the plane unit
circle by any self-homeomorphism of `ℝ³` as soon as two loops in the complement of its image in the
3-sphere do not commute.

## Main definitions and results

* `Knot.stereoHomeomorph`: `ℝ³` is homeomorphic to the 3-sphere minus the pole.
* `Knot.isEmbedding_stereoInv`: the inverse stereographic projection is a topological embedding.
* `Knot.onePointHomeomorphSphere`: the one-point compactification of `ℝ³` is the 3-sphere.
* `Knot.exists_homeomorph_sphere_stereoInv`: extension of self-homeomorphisms of `ℝ³`.
* `Knot.nonempty_homeomorph_compl_stereoInv_image`: the homeomorphism of the complements.
* `FundamentalGroup.commute_of_homeomorph`: commutativity of all fundamental groups of a space is
  a topological invariant.
* `Knot.stereoInv_image_range_unknotCurve`: the image of the plane unit circle.
* `Knot.not_exists_homeomorph_image_eq_range_unknotCurve`: the criterion.
-/

open Metric Topology

namespace FundamentalGroup

/-- If the fundamental group of `Y` is commutative at every base point and `X` is homeomorphic to
`Y`, then the fundamental group of `X` is commutative at every base point. -/
theorem commute_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (hY : ∀ (y : Y) (a b : FundamentalGroup Y y), a * b = b * a) (x : X)
    (a b : FundamentalGroup X x) : a * b = b * a := by
  let e := mulEquivOfHomotopyEquiv h.toHomotopyEquiv x
  apply e.injective
  rw [map_mul, map_mul]
  exact hY _ _ _

end FundamentalGroup

namespace Knot

/-- The inverse stereographic projection, as a homeomorphism from `ℝ³` onto the 3-sphere minus the
pole `(0, 0, 0, 1)`; its inverse is the stereographic projection `Knot.stereoProj`. -/
noncomputable def stereoHomeomorph : EuclideanSpace ℝ (Fin 3) ≃ₜ
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} where
  toFun x := ⟨stereoInv x, stereoInv_apply_three_ne_one x⟩
  invFun y := stereoProj y.1.1
  left_inv x := stereoProj_stereoInv x
  right_inv y := Subtype.ext (Subtype.ext (stereoInv_stereoProj (by simp) y.2))
  continuous_toFun := continuous_stereoInv.subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun y : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 //
        (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} => (1 - y.1.1 3)⁻¹ := by
      refine Continuous.inv₀ (by fun_prop) ?_
      intro y
      exact sub_ne_zero.2 (Ne.symm y.2)
    have h2 : Continuous fun y : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 //
        (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} =>
        (!₂[y.1.1 0, y.1.1 1, y.1.1 2] : EuclideanSpace ℝ (Fin 3)) := by
      fun_prop
    exact h1.smul h2

/-- The inverse stereographic projection `ℝ³ → S³` is a topological embedding. -/
theorem isEmbedding_stereoInv : IsEmbedding stereoInv :=
  (IsEmbedding.subtypeVal.comp stereoHomeomorph.isEmbedding :)

/-- The pole `(0, 0, 0, 1)` of the 3-sphere, the one point that the inverse stereographic
projection misses. -/
noncomputable def spherePole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 3 1, by simp⟩

/-- The range of the inverse stereographic projection is the complement of the pole. -/
theorem range_stereoInv_eq_compl_pole : Set.range stereoInv = {spherePole}ᶜ := by
  rw [range_stereoInv]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · intro h hy
    apply h
    rw [hy]
    simp [spherePole]
  · intro h hy
    apply h
    apply Subtype.ext
    have hn : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [norm_sq_eq_sum_four, hy] at hn
    have h0 : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
    have h1 : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
    have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
    ext i
    fin_cases i <;> simp [spherePole, h0, h1, h2, hy]

/-- The 3-sphere is the one-point compactification of `ℝ³`: the homeomorphism that extends the
inverse stereographic projection by sending the point at infinity to the pole `(0, 0, 0, 1)`. -/
noncomputable def onePointHomeomorphSphere :
    OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq spherePole stereoInv isEmbedding_stereoInv
    range_stereoInv_eq_compl_pole

/-- On the points of `ℝ³` the homeomorphism `onePointHomeomorphSphere` is the inverse
stereographic projection. -/
theorem onePointHomeomorphSphere_coe (x : EuclideanSpace ℝ (Fin 3)) :
    onePointHomeomorphSphere (x : OnePoint (EuclideanSpace ℝ (Fin 3))) = stereoInv x := rfl

/-- The homeomorphism `onePointHomeomorphSphere` sends the point at infinity to the pole. -/
theorem onePointHomeomorphSphere_infty :
    onePointHomeomorphSphere (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin 3))) = spherePole :=
  rfl

/-- Every self-homeomorphism `φ` of `ℝ³` extends to a self-homeomorphism `ψ` of the 3-sphere
`ℝ³ ∪ {∞}`: on the image of the inverse stereographic projection, `ψ` acts as `φ`. -/
theorem exists_homeomorph_sphere_stereoInv
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x, ψ (stereoInv x) = stereoInv (φ x)) ∧ ψ spherePole = spherePole := by
  refine ⟨onePointHomeomorphSphere.symm.trans (φ.onePointCongr.trans onePointHomeomorphSphere),
    fun x => ?_, ?_⟩
  · have h : onePointHomeomorphSphere.symm (stereoInv x) =
        (x : OnePoint (EuclideanSpace ℝ (Fin 3))) := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp only [Homeomorph.trans_apply, h, Homeomorph.onePointCongr_apply, OnePoint.map_some]
    rfl
  · have h : onePointHomeomorphSphere.symm spherePole =
        (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin 3))) := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp only [Homeomorph.trans_apply, h, Homeomorph.onePointCongr_apply, OnePoint.map_infty]
    rfl

/-- A self-homeomorphism of `ℝ³` that carries the set `T` onto the set `U` extends to a
self-homeomorphism of the 3-sphere that carries the image of `T` under the inverse stereographic
projection onto the image of `U`. -/
theorem exists_homeomorph_sphere_image_stereoInv {T U : Set (EuclideanSpace ℝ (Fin 3))}
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (h : φ '' T = U) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' (stereoInv '' T) = stereoInv '' U := by
  obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_sphere_stereoInv φ
  refine ⟨ψ, ?_⟩
  rw [← h, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => hψ x

/-- A self-homeomorphism of a space that carries a set `A` onto a set `B` restricts to a
homeomorphism from the complement of `A` onto the complement of `B`. -/
theorem nonempty_homeomorph_compl_of_image_eq {X : Type*} [TopologicalSpace X] {A B : Set X}
    (ψ : X ≃ₜ X) (h : ψ '' A = B) : Nonempty (↥Aᶜ ≃ₜ ↥Bᶜ) := by
  have h' : ψ '' Aᶜ = Bᶜ := by
    rw [Set.image_compl_eq ψ.bijective, h]
  exact ⟨(ψ.image Aᶜ).trans (Homeomorph.setCongr h')⟩

/-- If a self-homeomorphism of `ℝ³` carries the set `T` onto the set `U`, then the complements in
the 3-sphere of the images of `T` and of `U` under the inverse stereographic projection are
homeomorphic. -/
theorem nonempty_homeomorph_compl_stereoInv_image {T U : Set (EuclideanSpace ℝ (Fin 3))}
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (h : φ '' T = U) :
    Nonempty (↥(stereoInv '' T)ᶜ ≃ₜ ↥(stereoInv '' U)ᶜ) := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_sphere_image_stereoInv φ h
  exact nonempty_homeomorph_compl_of_image_eq ψ hψ

/-- The inverse stereographic projection carries the plane unit circle onto the great circle of
the 3-sphere formed by the points whose last two coordinates vanish. -/
theorem stereoInv_image_range_unknotCurve :
    stereoInv '' Set.range unknotCurve = Sphere3.greatCircle := by
  ext y
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    have hn : ‖unknotCurve t‖ = 1 := by
      have h2 : ‖unknotCurve t‖ ^ 2 = 1 := by
        rw [norm_sq_eq_sum_three]
        simp [unknotCurve]
      nlinarith [norm_nonneg (unknotCurve t)]
    constructor
    · change (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) 2 = 0
      rw [stereoInv_of_norm_eq_one hn]
      simp [unknotCurve]
    · change (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) 3 = 0
      rw [stereoInv_of_norm_eq_one hn]
      simp
  · rintro ⟨h2, h3⟩
    have hn : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [norm_sq_eq_sum_four, h2, h3] at hn
    have hn' : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.cos t = y.1 0 ∧ Real.sin t = y.1 1 := by
      have hz : ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [hn']
      refine ⟨Complex.arg ⟨y.1 0, y.1 1⟩, ?_, ?_⟩
      · rw [Complex.cos_arg (by intro h0; rw [h0] at hz; simp at hz), hz]
        simp
      · rw [Complex.sin_arg, hz]
        simp
    refine ⟨unknotCurve t, ⟨t, rfl⟩, Subtype.ext ?_⟩
    have hn1 : ‖unknotCurve t‖ = 1 := by
      have h2 : ‖unknotCurve t‖ ^ 2 = 1 := by
        rw [norm_sq_eq_sum_three]
        simp [unknotCurve]
      nlinarith [norm_nonneg (unknotCurve t)]
    rw [stereoInv_of_norm_eq_one hn1]
    ext i
    fin_cases i <;> simp [unknotCurve, ht.1, ht.2, h2, h3]

/-- Any two loops with the same base point in the complement, in the 3-sphere, of the image of
the plane unit circle commute up to homotopy. -/
theorem fundamentalGroup_compl_stereoInv_unknotCurve_comm
    (x : ↥(stereoInv '' Set.range unknotCurve)ᶜ)
    (a b : FundamentalGroup ↥(stereoInv '' Set.range unknotCurve)ᶜ x) : a * b = b * a := by
  have key : ∀ (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), S = Sphere3.greatCircle →
      ∀ (x : ↥Sᶜ) (a b : FundamentalGroup ↥Sᶜ x), a * b = b * a := by
    rintro S rfl x a b
    apply (Sphere3.fundamentalGroupGreatCircleCompl x).injective
    rw [map_mul, map_mul, mul_comm]
  exact key _ stereoInv_image_range_unknotCurve x a b

/-- A criterion for a subset `T` of `ℝ³` not to be the image of the plane unit circle under any
self-homeomorphism of `ℝ³`: it suffices that, in the complement of the image of `T` in the
3-sphere `ℝ³ ∪ {∞}`, two loops with the same base point do not commute up to homotopy. -/
theorem not_exists_homeomorph_image_eq_range_unknotCurve {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : ∃ (x : ↥(stereoInv '' T)ᶜ) (a b : FundamentalGroup ↥(stereoInv '' T)ᶜ x),
      a * b ≠ b * a) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      φ '' T = Set.range unknotCurve := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, a, b, hab⟩ := hT
  obtain ⟨e⟩ := nonempty_homeomorph_compl_stereoInv_image φ hφ
  exact hab (FundamentalGroup.commute_of_homeomorph e
    fundamentalGroup_compl_stereoInv_unknotCurve_comm x a b)

end Knot
