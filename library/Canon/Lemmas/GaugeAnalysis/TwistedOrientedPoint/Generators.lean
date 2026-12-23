/-
The two orientations of a critical point as elements of the twisted chain group.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.TwistedIsoOne
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Orientations
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# The orientations of a critical point in the chain group

The identity of the frames is an isomorphism in every enlarged gauge group, with obstruction `0`.
So two framings of one critical connection give elements of the chain group that agree up to
their relative sign: framings of sign `1` give one element, and on a bifold with a point each
element has its negative among those of the framings of the same connection.

## Main results

* `GaugeAnalysis.TwistedOrientation.point_eq_relSign_zsmul`: the elements differ by the relative sign.
* `GaugeAnalysis.TwistedOrientation.exists_point_eq_neg`: the opposite orientation gives the negative.
-/

open scoped Manifold
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection
open SingularInstanton (IsLinearOn relSign)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}

variable {a : TwistedFloerData X φ}

/-- **Two framings of one critical connection give elements that differ by their relative
sign.** -/
theorem point_eq_relSign_zsmul (p q : a.OrientedPoint) (h : p.point = q.point)
    (hD : IsLinearOn (endOperator a.field a.perturbation q.connection.spin q.connection.form)
      (orientingSections q.connection.bundle) (orientingSections q.connection.bundle)) :
    SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p =
      relSign (endOperator a.field a.perturbation q.connection.spin q.connection.form)
          (orientingSections q.connection.bundle) (orientingSections q.connection.bundle)
          (pointEvaluations a.atlas) p.framing q.framing •
        SignedQuotient.point _ q := by
  obtain ⟨c, f, hf⟩ := p
  obtain ⟨c', g, hg⟩ := q
  obtain rfl : c = c' := h
  refine SignedQuotient.point_eq_zsmul ⟨fun _ _ => 1, isTwistedIso_one _, ?_⟩
    (isUnit_relSign_orienting hD hf hg)
  dsimp only
  rw [transport_conjugateBy_one]

/-- **On a bifold with a point the other orientation of a critical connection gives the negative
element.** -/
theorem exists_point_eq_neg (hA : ∃ i, (a.atlas.domain i).Nonempty) (p : a.OrientedPoint)
    (hD : IsLinearOn (endOperator a.field a.perturbation p.connection.spin p.connection.form)
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)) :
    ∃ q : a.OrientedPoint, q.point = p.point ∧
      SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) q =
        -SignedQuotient.point _ p := by
  obtain ⟨g, hg, hgf, -⟩ := exists_opposite_framing hA hD p.isFraming
  refine ⟨⟨p.point, g, hg⟩, rfl, ?_⟩
  rw [point_eq_relSign_zsmul ⟨p.point, g, hg⟩ p rfl hD]
  dsimp only
  rw [hgf, neg_one_zsmul]

end GaugeAnalysis.TwistedOrientation

end
