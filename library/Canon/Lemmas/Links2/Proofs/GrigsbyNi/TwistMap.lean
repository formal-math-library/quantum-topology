import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TorusCover
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Published2.GreatCircle

/-!
# Turns of the complement of a great circle

The 3-sphere is the unit sphere of `ℂ²`, with coordinates `z` and `w`. On the complement of the
great circle `z = 0` the proofs use the `a` turns `(z, w) ↦ (z, w (z / |z|) ^ a)`, defined by the
covers of this complement by the plane times the height. The exchange of the two coordinates, which
keeps the orientation of the sphere, carries them to the Rolfsen twists
`Published2.GreatCircle.rolfsenTwist` of the complement of the great circle `w = 0`.

## Main statements

* `Published2.Links.GrigsbyNiTwist.swap_twistMap`
-/

open FloerLinks.GrigsbyNi Knot.SphereTube Manifold3.UnknotSurgery

namespace Published2.Links.GrigsbyNiTwist

/-- The exchange of the coordinates takes the complement of one great circle to that of the
other. -/
theorem coords_swap_ne_zero {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ offAxis) :
    (⟨(Kirby.swapDiffeomorph x).1 2, (Kirby.swapDiffeomorph x).1 3⟩ : ℂ) ≠ 0 := by
  change wCoord (Manifold.swapPairs x.1) ≠ 0
  rw [Kirby.wCoord_swapPairs]
  exact hx

/-- **Turns of the complement of a great circle.** For every integer `a` and every point `x` of the
complement of the great circle `z = 0`, the exchange of the two coordinates takes the image of `x`
under the `a` turns of the proofs to the image of the exchanged point under the official `a`-fold
Rolfsen twist about the great circle `w = 0`. -/
theorem swap_twistMap (a : ℤ) {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ offAxis) : Kirby.swapDiffeomorph (twistMap a x) =
      (GreatCircle.rolfsenTwist a ⟨Kirby.swapDiffeomorph x, coords_swap_ne_zero hx⟩).1 := by
  obtain ⟨p, rfl⟩ := (range_torusProj 0).ge hx
  refine Subtype.ext ?_
  rw [twistMap_torusProj, add_zero]
  refine Eq.trans ?_ (Kirby.fullTwist_eq_twistFun a (coords_swap_ne_zero hx)).symm
  change Manifold.swapPairs (tubeFun a (angleCoords p)) =
    twistFun (-a) (Manifold.swapPairs (tubeFun 0 (angleCoords p)))
  generalize angleCoords p = q
  refine Kirby.ext_zCoord_wCoord ?_ ?_
  · have h : phase (Complex.exp ((q.1 : ℂ) * Complex.I)) = Complex.exp ((q.1 : ℂ) * Complex.I) := by
      rw [phase, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
    rw [zCoord_twistFun, Kirby.zCoord_swapPairs, Kirby.zCoord_swapPairs, Kirby.wCoord_swapPairs,
      neg_neg, zCoord_tubeFun, wCoord_tubeFun, wCoord_tubeFun,
      phase_real_mul (inv_pos.2 (rho_pos q)), h, ← Complex.exp_int_mul]
    simp only [Knot.SphereTube.twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [mul_assoc, mul_assoc, mul_comm q.2]
  · rw [wCoord_twistFun, Kirby.wCoord_swapPairs, Kirby.wCoord_swapPairs, zCoord_tubeFun,
      zCoord_tubeFun]

end Published2.Links.GrigsbyNiTwist
