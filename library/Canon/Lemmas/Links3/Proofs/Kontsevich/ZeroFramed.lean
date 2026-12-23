import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Kontsevich.FinalFramedKnot
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.Links3.Proofs.Kontsevich.KnotIntegral
import Canon.Other.Proofs.FiniteType.Kontsevich.ZeroFramed

/-!
# The final framed Kontsevich integral of a knot with framing zero

The proofs take the final framed Kontsevich integral of a knot of period one with framing zero, as
a relation between a knot and a series of chord diagrams. It is the official integral
`Kontsevich.finalFramedKnotIntegral` with self-linking number zero.

## Main results

* `Published3.Links.KontsevichIntegral.isZeroFramedFinalKontsevichIntegral_iff`
-/

noncomputable section

open scoped Manifold
open ChordDiagram
open Canon.FiniteType (CircleChordSeries UnframedCircleSeries)

namespace Published3.Links.KontsevichIntegral

/-- Different series of chord diagrams on a circle of the one library are different in the other. -/
theorem ofCircleSeries_injective {R : Type*} [CommRing R] :
    Function.Injective (Space.Completed.ofCircleSeries (R := R)) := fun x y h =>
  CircleChordSeries.ext fun m => by
    have hm := congrArg Subtype.val (congrFun h m)
    exact (Space.toFramed_ofFramed 1 m R _).symm.trans
      ((congrArg (Space.toFramed 1 m R) hm).trans (Space.toFramed_ofFramed 1 m R _))

/-- **The final framed integral with framing zero.** A series of chord diagrams is the final framed
Kontsevich integral of a knot of period one with framing zero exactly when the knot is a Morse knot
and the series is the official final framed integral of the knot with self-linking number zero. -/
theorem isZeroFramedFinalKontsevichIntegral_iff
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (J : CircleChordSeries ℂ) :
    K.toPeriodOneKnot.IsZeroFramedFinalKontsevichIntegral J ↔
      K.IsMorse ∧ Space.Completed.ofCircleSeries J = Kontsevich.finalFramedKnotIntegral K 0 := by
  have hunit := (Kontsevich.isUnit_framedIntegral Kontsevich.hump 0).pow
    (Kontsevich.numCritical K 0 / 2)
  have key : ∀ Z H, K.toPeriodOneKnot.IsKontsevichIntegral Z →
      Canon.Kontsevich.hump.IsKontsevichIntegral H →
      (J * (UnframedCircleSeries.mk H).deframe ^ (K.toPeriodOneKnot.numCriticalPoints / 2) =
        (UnframedCircleSeries.mk Z).deframe ↔
      Space.Completed.ofCircleSeries J = Kontsevich.finalFramedKnotIntegral K 0) := by
    intro Z H hZ hH
    rw [← ofCircleSeries_injective.eq_iff, Space.Completed.ofCircleSeries_mul,
      Space.Completed.ofCircleSeries_pow, Kontsevich.framedIntegral.toFramed_ofCircleSeries,
      Kontsevich.framedIntegral.toFramed_ofCircleSeries, Completed.ofCircleSeries_mk,
      Completed.ofCircleSeries_mk, Kontsevich.ofUnframedTerms_eq_integral_hump hH,
      ((isKontsevichIntegral_iff K Z).1 hZ).2, ← Kontsevich.framedIntegral_zero,
      ← Kontsevich.framedIntegral_zero, numCriticalPoints_agreement,
      Kontsevich.finalFramedKnotIntegral, Ring.inverse_pow,
      ← Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit]
    rfl
  constructor
  · rintro ⟨Z, H, hZ, hH, h⟩
    exact ⟨((isKontsevichIntegral_iff K Z).1 hZ).1, (key Z H hZ hH).1 h⟩
  · rintro ⟨hK, h⟩
    obtain ⟨Z, hZ⟩ := Canon.Knot.exists_isKontsevichIntegral
      (K := K.toPeriodOneKnot) ((Knot.Link.isMorse_toPeriodOne_iff K).2 hK)
    obtain ⟨H, -, hH, -⟩ := Canon.SpatialFramedLink.exists_nu
    exact ⟨Z, H, hZ, hH, (key Z H hZ hH).2 h⟩

end Published3.Links.KontsevichIntegral
