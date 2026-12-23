/-
A knot of Euclidean 3-space of genus zero is unknotted.
-/
import Canon.Lemmas.Bordism.PlanarDisc
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Knot.DiscBordism
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertTwoSided
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Surface.TypeGenus

/-!
# Knots of genus zero

A knot of `ℝ³` which has a Seifert surface of genus zero is isotopic to the unknot, so the knots
of genus zero are the trivial knots.

A Seifert surface `F` of genus zero of a knot `K` is two-sided, hence the carrier of a bordism
`W` from the empty manifold to the circle (`Knot.IsOrientedSpan.exists_bordism_of_isSmoothDomain`),
which is connected of genus zero because `F` is
(`Knot.IsSeifertSurface.exists_bordism_of_isOfType_zero`).  Such a bordism is equivalent to the
standard disc (`BordismB.equiv_disc_of_genus_eq_zero`): its class in the bordism category is
computed by peeling the critical points of a Morse function one at a time.  The equivalence is a
diffeomorphism which respects the collars, so the knot bounds a smoothly embedded round disc,
and it is shrunk along the disc to a small circle (`Knot.isotopic_unknot_of_equiv_disc`).

## Main statements

* `Knot.IsSeifertSurface.isotopic_unknot_of_isOfType_zero`: a knot with a Seifert surface of
  genus zero is isotopic to the unknot.
* `Knot.genus_eq_zero_iff_isotopic_unknot`: a knot of `ℝ³` has genus zero if and only if it is
  isotopic to the unknot.
-/

open scoped Manifold ContDiff

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A Seifert surface of genus zero of a knot of `ℝ³` is the image of a connected bordism of genus
zero from the empty manifold to the circle under a smooth injective map with injective
differential, and the bottom of the collar of the bordism is the knot with its own
parametrisation. -/
theorem IsSeifertSurface.exists_bordism_of_isOfType_zero (h : IsSeifertSurface K F)
    (h0 : Surface.IsOfType F 0 1 0) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (e : W.carrier → EuclideanSpace ℝ (Fin 3)),
      ConnectedSpace W.carrier ∧ (∀ c, BordismB.genus W c = 0) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e ∧ Function.Injective e ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e x)) ∧
      ∀ t : ℝ, e (W.outCollar (Manifold.halfLineMk 0, Circle.exp t)) = K 0 t := by
  obtain ⟨ν, hν⟩ := h.exists_isOrientedSpan
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ :=
    exists_chartedSpace_of_isSurfaceAt hν.isSurfaceAt hν.isSurfaceWithEdgeAt
  obtain ⟨W, e, he, hei, hK⟩ :=
    @IsOrientedSpan.exists_bordism_of_isSmoothDomain K F ν hν cs hm hsd hinj hbd
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 h.isConnected
  have hW : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨W, fun x => (e x : EuclideanSpace ℝ (Fin 3)), hW, fun c => ?_, he.contMDiff,
    he.injective, hei, hK⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ((BordismB.isOfType_carrier W x).of_homeomorph e).genus_unique h0

/-- **A knot which bounds a disc is trivial.**  A knot of `ℝ³` with a Seifert surface of genus
zero is isotopic to the unknot. -/
theorem IsSeifertSurface.isotopic_unknot_of_isOfType_zero (h : IsSeifertSurface K F)
    (h0 : Surface.IsOfType F 0 1 0) : K.IsotopicB unknot := by
  obtain ⟨W, e, hconn, hg, he, hinj, himm, hK⟩ := h.exists_bordism_of_isOfType_zero h0
  exact isotopic_unknot_of_equiv_disc he hinj himm hK (BordismB.equiv_disc_of_genus_eq_zero W hg)

/-- **The knots of genus zero are the trivial knots.**  A knot of `ℝ³` has genus zero if and
only if it is isotopic to the unknot. -/
theorem genus_eq_zero_iff_isotopic_unknot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    genus K = 0 ↔ K.IsotopicB unknot := by
  constructor
  · intro h0
    obtain ⟨F, hF⟩ := exists_isSeifertSurface K
    obtain ⟨F', hF', hg'⟩ := exists_isSeifertSurface_genus hF
    exact hF'.isotopic_unknot_of_isOfType_zero (h0 ▸ hg')
  · intro h
    rw [genus_eq_of_isotopic h, ← genus_toSphere]
    exact OpenBook.genus_unknot_toSphere

end Knot
