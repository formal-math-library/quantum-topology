import Canon.Lemmas.SharedLemmasB.Proofs.BoundarySlopes
import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.BoundaryInjective

/-!
# The two notions of the boundary slopes of a knot

The boundary slopes of a knot `K` in the 3-sphere are the slopes of the essential surfaces in its
exterior.  `Knot.boundarySlopes` reads them on the exterior of a smooth tube, where a surface is
essential if it is incompressible and every path of it that moves into the boundary torus moves
into the boundary of the surface.  `Canon.boundarySlopes` reads them on the exterior of a
topological solid torus, where an essential surface is injective on fundamental groups and only
simple arcs are asked to move into its boundary.

## Main results

* `isBoundaryPi1Injective_of_hasBoundarySlope`: an essential surface of the second kind satisfies
  the condition on all paths.
* `boundarySlopes_eq`: the two notions agree.
-/

open Set Topology OnePoint
open scoped Manifold

noncomputable section

namespace Published.Links.BoundarySlope

/-- Every slope is that of a coprime pair. -/
theorem exists_ofPair_eq (s : OnePoint ℚ) : ∃ p q : ℤ, IsCoprime p q ∧ Slope.ofPair p q = s := by
  induction s using OnePoint.rec with
  | infty => exact ⟨1, 0, isCoprime_one_left, if_pos rfl⟩
  | coe r =>
    refine ⟨r.num, r.den, Rat.isCoprime_num_den r, ?_⟩
    rw [Slope.ofPair, if_neg (by exact_mod_cast r.den_ne_zero), Int.cast_natCast, Rat.num_div_den]

/-- In the exterior of a solid torus of the 3-sphere, a surface with a boundary slope satisfies the
boundary condition for all paths. -/
theorem isBoundaryPi1Injective_of_hasBoundarySlope {τ : Canon.SolidTorus → Canon.SphereThree}
    {hτ : Canon.IsTube τ} {S : Set (Canon.knotExterior τ)} {p q : ℤ} {hpq : IsCoprime p q}
    (h : Canon.HasBoundarySlope hτ S (Canon.Slope.ofCoprime p q hpq)) :
    Canon.IsBoundaryPi1Injective S := by
  have := hτ.compactSpace_knotExterior
  have hT := Canon.StateSurface.isEmbedding_boundaryTorus hτ
  refine isBoundaryPi1Injective_of_arcs (T := ⟨_, hT.continuous⟩) hT
    hτ.isOrientableManifold_knotExterior
    (hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree).symm
    h.isEssentialSurface.properlyEmbedded.isClosed (fun x hx => ?_)
    h.isEssentialSurface.isPi1Injective h.isEssentialSurface.isBoundaryIncompressible
    h.isRepresentedBy
  obtain ⟨e, hxe, he⟩ := h.isLocallyFlat x hx
  exact ⟨e, he, hxe⟩

/-- **The two notions of the boundary slopes of a knot agree.**  The boundary slopes of a knot in
the 3-sphere in the sense of `Knot.boundarySlopes` are those of its image in the sense of
`Canon.boundarySlopes`. -/
theorem boundarySlopes_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    Knot.boundarySlopes K = Canon.boundarySlopes K.carrier := by
  refine SharedLemmasB.boundarySlopes_subset_boundarySlopes.antisymm ?_
  rintro s ⟨τ, hτ, ho, hF, hK, S, h⟩
  obtain ⟨p, q, hpq, rfl⟩ := exists_ofPair_eq s
  rw [SharedLemmasB.ofRat_ofPair hpq] at h
  exact ⟨p, q, hpq, rfl, Knot.isBoundarySlope_of_hasBoundarySlope ho hF hK h
    (isBoundaryPi1Injective_of_hasBoundarySlope h) (mul_comm p q) hpq.ne_zero_or_ne_zero⟩

end Published.Links.BoundarySlope
