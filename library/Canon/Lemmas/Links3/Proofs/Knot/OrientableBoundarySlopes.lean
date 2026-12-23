import Canon.Lemmas.SharedLemmasB.Proofs.BoundarySlopes
import Canon.Published3.Slope.OrientableBoundarySlopes

/-!
# The boundary slopes of connected orientable surfaces

`Canon.orientableBoundarySlopes` reads the slopes on the exteriors of topological solid tubes and
officially they are read on the exteriors of smooth tubes. Both sets are those of the slopes of
connected, two-sided, incompressible and boundary-incompressible surfaces, and they are equal.

## Main results

* `Published3.Links.orientableBoundarySlopes_eq`
-/

open Set OnePoint
open scoped Manifold

namespace Published3.Links

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The boundary slopes of connected orientable surfaces agree**, for every smooth knot of the
3-sphere. -/
theorem orientableBoundarySlopes_eq :
    Canon.orientableBoundarySlopes K.carrier = orientableBoundarySlopes K := by
  refine Subset.antisymm ?_ ?_
  · rintro r ⟨τ, hτ, ho, hF, hK, S, hS, h⟩
    obtain ⟨p, q, hpq, rfl⟩ : ∃ p q : ℤ, IsCoprime p q ∧ Slope.ofPair p q = r := by
      induction r using OnePoint.rec with
      | infty => exact ⟨1, 0, isCoprime_one_left, if_pos rfl⟩
      | coe r =>
        refine ⟨r.num, r.den, Rat.isCoprime_num_den r, ?_⟩
        rw [Slope.ofPair, if_neg (by exact_mod_cast r.den_ne_zero), Int.cast_natCast,
          Rat.num_div_den]
    rw [SharedLemmasB.ofRat_ofPair hpq] at h
    obtain ⟨T, hT0, hT, s, e, hs, he⟩ := Knot.Tube.exists_exteriorHomeomorph_preferred hτ ho hF hK
    have hM : TopManifold.IsTopologicalManifold 3 ↥T.exterior := T.isTopologicalManifold_exterior
    have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
    have : CompactSpace (Canon.knotExterior τ) := e.symm.compactSpace
    have hess : Manifold3.IsEssentialSurface S :=
      Manifold3.IsEssentialSurface.of_other (hM.of_homeomorph e.symm) h.isEssentialSurface hS.2.2
        h.isLocallyFlat
    exact ⟨p, q, T, e '' S, hS.1.image _ e.continuous.continuousOn,
      hS.2.1.toManifold3.image_homeomorph e, ⟨hess.image e, hT0, hT, (hess.image e).1,
        T.hasSlopeCurves_image hτ hs e he h.meets_torus h.isRepresentedBy⟩, rfl⟩
  · rintro _ ⟨p, q, T, F, -, -, h, rfl⟩
    obtain ⟨x, hx⟩ := h.2.2.2.2.1
    have hpq := (h.2.2.2.2.2 x hx).1
    rw [← SharedLemmasB.boundarySlopes_eq_orientableBoundarySlopes]
    exact ⟨p, q, hpq, rfl, (Knot.isBoundarySlope_iff_of_isCoprime hpq).2 ⟨T, F, h⟩⟩

end Published3.Links
