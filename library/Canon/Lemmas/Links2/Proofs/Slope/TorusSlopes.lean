import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.NormalSurface.SpanningDisc
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Other.Proofs.Manifold.Slope
import Canon.Published2.Slope

/-!
# Slopes on the torus

The proofs take the slopes of the torus `S¹ × S¹` as classes of simple closed curves that are not
null-homotopic, with the meridian in the second factor.  The official slopes are the classes of the
curves that bound no disc, with the meridian in the first factor.  The exchange of the factors
carries one set of slopes onto the other, and it respects their fractions.

## Main results

* `Published2.Links.TorusSlopes.slopeSetoid_iff`: the two equivalence relations agree.
* `Published2.Links.TorusSlopes.slopeEquiv`, `slopeEquiv_mk`: the bijection between the two sets
  of slopes.
* `Published2.Links.TorusSlopes.slopeEquiv_ofCoprime`, `slopeEquiv_ofRat`, `slopeEquiv_meridian`: it
  carries the slope of `p` meridians and `q` longitudes, the slope `r ∈ ℚ ∪ {∞}` and that of the
  meridian to the official ones.
-/

open Set Topology OnePoint

noncomputable section

namespace Published2.Links.TorusSlopes

/-- On the torus the simple closed curves that are not null-homotopic are the essential ones. -/
theorem isNontrivialSimpleClosedCurve_iff {C : Set Canon.Torus} :
    Canon.IsNontrivialSimpleClosedCurve C ↔ Surface.IsEssentialCurve C := by
  refine ⟨fun h => ⟨?_, h.not_boundsDisk, Surface.not_isPeripheralLoop_of_compactSpace C⟩,
    fun ⟨⟨c, hc, hC⟩, h, _⟩ => ⟨⟨c, hc.continuous⟩, hc, hC, fun hn => h ?_⟩⟩
  · obtain ⟨c, hc, hC, -⟩ := h
    exact ⟨c, hc, hC⟩
  · exact Surface.IsContractibleCurve.boundsDisk_torus ⟨⟨c, hc.continuous⟩, hc, hC, hn⟩

/-- **Isotopy of curves.**  Two curves of the torus are equivalent for the proofs' relation exactly
when they are for the official one. -/
theorem slopeSetoid_iff (C D : {C : Set Canon.Torus // Canon.IsNontrivialSimpleClosedCurve C}) :
    Canon.slopeSetoid C D ↔ Slope.isotopySetoid Canon.Torus
      ⟨C, isNontrivialSimpleClosedCurve_iff.1 C.2⟩ ⟨D, isNontrivialSimpleClosedCurve_iff.1 D.2⟩ :=
  Canon.areAmbientIsotopic_iff_of_compactSpace

/-- The exchange of the factors of the torus keeps essential curves. -/
theorem isEssentialCurve_swap {C : Set (Circle × Circle)} :
    Surface.IsEssentialCurve (Prod.swap '' C) ↔ Surface.IsEssentialCurve C := by
  refine ⟨fun h => ?_, fun h => h.image (Homeomorph.prodComm Circle Circle)⟩
  have := h.image (Homeomorph.prodComm Circle Circle)
  rwa [Homeomorph.coe_prodComm, ← image_comp, Prod.swap_swap_eq, image_id] at this

/-- The exchange of the factors of the torus keeps ambient isotopy. -/
theorem ambientIsotopic_swap {C D : Set (Circle × Circle)} :
    Knot.AmbientIsotopic (Prod.swap '' C) (Prod.swap '' D) ↔ Knot.AmbientIsotopic C D := by
  refine ⟨fun h => ?_, fun h => h.image (Homeomorph.prodComm Circle Circle)⟩
  have := h.image (Homeomorph.prodComm Circle Circle)
  rwa [Homeomorph.coe_prodComm, ← image_comp, ← image_comp, Prod.swap_swap_eq, image_id,
    image_id] at this

/-- **Slopes.**  The exchange of the factors of the torus carries the proofs' slopes onto the
official slopes. -/
def slopeEquiv : Canon.Slope ≃ Slope (Circle × Circle) :=
  Quotient.congr ((Equiv.Set.congr (Equiv.prodComm Circle Circle)).subtypeEquiv fun _ =>
      isNontrivialSimpleClosedCurve_iff.trans isEssentialCurve_swap.symm) fun C D =>
    (slopeSetoid_iff C D).trans ambientIsotopic_swap.symm

/-- The class of a curve goes to the slope of its image under the exchange of the factors. -/
theorem slopeEquiv_mk (C : {C : Set Canon.Torus // Canon.IsNontrivialSimpleClosedCurve C}) :
    slopeEquiv (Quotient.mk _ C) = Slope.ofCurve (Prod.swap '' C.1)
      (isEssentialCurve_swap.2 (isNontrivialSimpleClosedCurve_iff.1 C.2)) :=
  rfl

/-- The slope of `p` meridians and `q` longitudes goes to the official one. -/
theorem slopeEquiv_ofCoprime {p q : ℤ} (h : IsCoprime p q) :
    slopeEquiv (Canon.Slope.ofCoprime p q h) = Slope.ofCoprime p q h :=
  congrArg (Quotient.mk _) (Subtype.ext (range_comp _ _).symm)

/-- The slope `r ∈ ℚ ∪ {∞}` goes to the official one. -/
theorem slopeEquiv_ofRat (r : OnePoint ℚ) :
    slopeEquiv (Canon.Slope.ofRat r) = Slope.ofRat r := by
  induction r using OnePoint.rec with
  | infty => exact slopeEquiv_ofCoprime isCoprime_one_left
  | coe r => exact slopeEquiv_ofCoprime (Rat.isCoprime_num_den r)

/-- The slope of the meridian goes to the official one. -/
theorem slopeEquiv_meridian : slopeEquiv Canon.Slope.meridian = Slope.meridian := by
  refine (slopeEquiv_ofCoprime isCoprime_one_left).trans
    (congrArg (Quotient.mk _) (Subtype.ext (congrArg range (funext fun z => ?_))))
  exact Prod.ext (zpow_one z) (zpow_zero z)

end Published2.Links.TorusSlopes
