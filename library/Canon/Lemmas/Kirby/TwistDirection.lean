/-
An unknot and a trefoil on the Clifford torus that no homeomorphism of the 3-sphere exchanges.
-/
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.SphereCable

/-!
# A twisted parallel of the great circle is not a trefoil

The parallel `t ↦ (e^{it}, e^{-2it}) / √2` of the great circle of the 3-sphere is unknotted: the
exchange of the two complex coordinates carries it to the torus knot `T(1, -2)`, which is
isotopic to the great circle.  The curve `t ↦ (e^{-3it}, e^{-2it}) / √2` is a trefoil: the
exchange of the coordinates carries it to the curve `s ↦ (s², s³) / √2`.  So no homeomorphism of
the sphere carries the first curve to the second one.  This is what decides the direction of the
full twist in a Fenn–Rourke move: twisted the wrong way, the parallel would become this trefoil.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric

namespace Kirby

/-- The image of the parametrized great circle `t ↦ (cos t, sin t, 0, 0)` is the set of the points
of the sphere whose last two coordinates vanish. -/
theorem range_greatCircle :
    Set.range (Knot.SphereTube.greatCircle 0) = Sphere3.greatCircle := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change ((Knot.SphereTube.greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      ((Knot.SphereTube.greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) 3 = 0
    rw [Knot.SphereTube.coe_greatCircle]
    simp
  · rintro ⟨h2, h3⟩
    obtain ⟨s, hs⟩ := exists_eq_cos_sin_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.2) h2 h3
    exact ⟨s, Subtype.ext ((Knot.SphereTube.coe_greatCircle 0 s).trans hs.symm)⟩

/-- The exchange of the two complex coordinates exchanges the radii and the angles of a point
`(r₁ e^{iθ}, r₂ e^{iψ})`. -/
theorem swapPairs_torusPoint (r₁ r₂ θ ψ : ℝ) :
    Manifold.swapPairs (Knot.torusPoint r₁ r₂ θ ψ) = Knot.torusPoint r₂ r₁ ψ θ := by
  rw [Manifold.swapPairs_apply, Knot.euclidean_four_ext_iff]
  simp

/-- No homeomorphism of the 3-sphere carries the parallel `t ↦ (e^{it}, e^{-2it}) / √2` of the
great circle, an unknot, to the curve `t ↦ (e^{-3it}, e^{-2it}) / √2`, a trefoil. -/
theorem not_exists_homeomorph_parallel_trefoil :
    ¬ ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ t : ℝ, (ψ ((Knot.SphereTube.tube (-2)).corePair 0 1 t) : EuclideanSpace ℝ (Fin 4)) =
        Knot.torusPoint (1 / √2) (1 / √2) (-3 * t) (-2 * t) := by
  rintro ⟨ψ, hψ⟩
  have h1 : Int.gcd 1 (-2) = 1 := by decide
  have h32 : Int.gcd 3 2 = 1 := by decide
  obtain ⟨φ, hφ⟩ :=
    (Knot.SphereTube.greatCircle_isotopic_torusKnot_one (-2) h1).exists_homeomorph_sphere
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ((φ.trans swapDiffeomorph.toHomeomorph).trans ψ).trans swapDiffeomorph.toHomeomorph
  have hg : ∀ t : ℝ, g (Knot.SphereTube.greatCircle 0 t) = Knot.torusKnot 3 2 h32 0 (-t) := by
    intro t
    have e1 : swapDiffeomorph (φ (Knot.SphereTube.greatCircle 0 t)) =
        (Knot.SphereTube.tube (-2)).corePair 0 1 t := by
      rw [hφ]
      apply Subtype.ext
      change Manifold.swapPairs ((Knot.torusKnot 1 (-2) h1 0 t :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [Knot.SphereTube.coe_torusKnot_apply, swapPairs_torusPoint, coe_corePair_tube_one]
      congr 1
      push_cast
      ring
    apply Subtype.ext
    change Manifold.swapPairs ((ψ (swapDiffeomorph (φ (Knot.SphereTube.greatCircle 0 t))) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
    rw [e1, hψ, swapPairs_torusPoint, Knot.SphereTube.coe_torusKnot_apply]
    congr 1 <;> push_cast <;> ring
  refine not_exists_homeomorph_image_range_torusKnot_three_two h32 ⟨g.symm, ?_⟩
  rw [← range_greatCircle]
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨-t, by rw [← g.symm_apply_eq.2 (hg (-t)).symm, neg_neg]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Knot.torusKnot 3 2 h32 0 (-t), ⟨-t, rfl⟩, g.symm_apply_eq.2 (hg t).symm⟩

end Kirby
