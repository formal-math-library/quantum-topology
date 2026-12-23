import Canon.GoldmanTuraev.PlanarSurface
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDisc

/-!
# Discs with round holes

The proofs build planar surfaces from `Canon.Manifold.HoledDisc n`: a disc of the complex plane
about the origin with `n` round holes of one radius, well apart and well inside.  The official
planar surface `GoldmanTuraev.PlanarSurface n` is a disc of the plane with `n` disjoint round holes
of any radii and a base point on its outer circle.  The first are those of the second with centre
the origin, holes of one radius and these distances, and the compact surfaces are then the same set
of points, as are their interiors.

## Main results

* `Published2.Links.HoledDisc.image_carrier`: the compact surfaces are equal.
* `Published2.Links.HoledDisc.image_interiorSet`: their interiors are equal.
* `Published2.Links.HoledDisc.exists_toPlanarSurface_eq_iff`: which official planar surfaces arise.
-/

open Set Metric

noncomputable section

namespace Published2.Links.HoledDisc

variable {n : ℕ}

/-- The complex line as the Euclidean plane: `x + i y` is the point `(x, y)`. -/
def plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The point `x + i y` has the coordinates `x` and `y`. -/
theorem plane_apply (z : ℂ) : plane z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [plane]

/-- A disc with round holes of the proofs as an official planar surface, the base point being at
the angle `a` on the outer circle. -/
def toPlanarSurface (D : Canon.Manifold.HoledDisc n) (a : ℝ) :
    GoldmanTuraev.PlanarSurface n where
  centre := 0
  radius := D.outer
  holeCentre i := plane (D.centre i)
  holeRadius _ := D.radius
  baseAngle := a
  radius_pos := D.outer_pos
  holeRadius_pos _ := D.radius_pos
  subset_ball i := by
    refine closedBall_subset_ball' ?_
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    linarith [D.inside i, D.radius_pos, norm_nonneg (D.centre i)]
  disjoint i j hij := by
    refine closedBall_disjoint_closedBall ?_
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
    linarith [D.separated i j hij, D.radius_pos]

/-- **Discs with round holes.** The compact surface of a disc with round holes of the proofs is
that of the official planar surface with the same circles. -/
theorem image_carrier (D : Canon.Manifold.HoledDisc n) (a : ℝ) :
    plane '' D.carrier = (toPlanarSurface D a).carrier := by
  ext x
  obtain ⟨z, rfl⟩ := plane.surjective x
  rw [plane.injective.mem_set_image]
  simp only [Canon.Manifold.HoledDisc.carrier, GoldmanTuraev.PlanarSurface.carrier, toPlanarSurface,
    mem_ofPred_eq, mem_sdiff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, mem_iUnion,
    mem_ball, LinearIsometryEquiv.dist_map, Complex.dist_eq, not_exists, not_lt]
  exact and_comm

/-- The interior of a disc with round holes of the proofs is that of the official planar surface
with the same circles. -/
theorem image_interiorSet (D : Canon.Manifold.HoledDisc n) (a : ℝ) :
    plane '' D.interiorSet = (toPlanarSurface D a).openPart := by
  ext x
  obtain ⟨z, rfl⟩ := plane.surjective x
  rw [plane.injective.mem_set_image]
  simp only [Canon.Manifold.HoledDisc.interiorSet, GoldmanTuraev.PlanarSurface.openPart,
    toPlanarSurface, mem_ofPred_eq, TopologicalSpace.Opens.coe_mk, mem_sdiff, mem_ball_zero_iff,
    LinearIsometryEquiv.norm_map, mem_iUnion, mem_closedBall, LinearIsometryEquiv.dist_map,
    Complex.dist_eq, not_exists, not_le]
  exact and_comm

/-- An official planar surface comes from a disc with round holes of the proofs exactly when its
outer circle is centred at the origin, its holes have one radius `r`, the centres of any two of
them are at a distance of at least `4 r`, and twice the disc of radius `2 r` about the centre of
each hole lies in the big disc. -/
theorem exists_toPlanarSurface_eq_iff (P : GoldmanTuraev.PlanarSurface n) :
    (∃ D a, toPlanarSurface D a = P) ↔
      P.centre = 0 ∧ ∃ r > 0, (∀ i, P.holeRadius i = r) ∧
        (∀ i j, i ≠ j → 4 * r ≤ dist (P.holeCentre i) (P.holeCentre j)) ∧
        ∀ i, 2 * (‖P.holeCentre i‖ + 2 * r) ≤ P.radius := by
  constructor
  · rintro ⟨D, a, rfl⟩
    refine ⟨rfl, D.radius, D.radius_pos, fun _ => rfl, fun i j hij => ?_, fun i => ?_⟩
    · simpa only [toPlanarSurface, LinearIsometryEquiv.dist_map, Complex.dist_eq]
        using D.separated i j hij
    · simpa only [toPlanarSurface, LinearIsometryEquiv.norm_map] using D.inside i
  · rintro ⟨h₀, r, hr, hrad, hsep, hins⟩
    refine ⟨{ centre := fun i => plane.symm (P.holeCentre i)
              radius := r
              outer := P.radius
              radius_pos := hr
              outer_pos := P.radius_pos
              separated := fun i j hij => ?_
              inside := fun i => ?_ }, P.baseAngle, ?_⟩
    · rw [← dist_eq_norm, LinearIsometryEquiv.dist_map]
      exact hsep i j hij
    · rw [LinearIsometryEquiv.norm_map]
      exact hins i
    · obtain ⟨c, R, hc, hR, b, _, _, _, _⟩ := P
      obtain rfl : c = 0 := h₀
      obtain rfl : hR = fun _ => r := funext hrad
      simp only [toPlanarSurface, LinearIsometryEquiv.apply_symm_apply]

end Published2.Links.HoledDisc

end
