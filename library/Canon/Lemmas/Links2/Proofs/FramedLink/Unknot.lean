import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.WRT.AlgebraicallySplitting
import Canon.Lemmas.Links2.Proofs.FramedLink.UnknotTube

/-!
# The framed unknots

The proofs choose, for each integer `k`, a framed unknot `Canon.SpatialFramedLink.framedUnknot k`:
the round circle of period one with some vector field of framing number `k`.  With period `2π` and
its framing number it is the official `Knot.unknot` with the integer `k`.  The official
`FramedLink.positiveUnknot` is a closed tube; it is cut out by a tubular neighbourhood of the curve
of `framedUnknot k` that follows the framing exactly when `k = 1`.

## Main results

* `Published2.Links.FramedUnknot.ofPeriodOne_framedUnknot`
* `Published2.Links.FramedUnknot.exists_tube_eq_positiveUnknot_iff`
-/

open scoped Manifold

noncomputable section

namespace Published2.Links.FramedUnknot

open Canon.SpatialFramedLink (framedUnknot)

/-- The one component of a framed unknot of the proofs. -/
def component (k : ℤ) : Fin 1 ≃ Fin (framedUnknot k).numComponents :=
  finCongr (Canon.SpatialFramedLink.numComponents_framedUnknot k).symm

/-- The round circle of period one is the official unknot after the change to period `2π`. -/
theorem ofPeriodOne_eq_unknot {M : Canon.Link} (hM : M = Canon.Link.unlink 1)
    (e : Fin 1 ≃ Fin M.numComponents) : Knot.Link.ofPeriodOne M e = Knot.unknot := by
  subst hM
  refine Knot.Link.ext fun i t => ?_
  have h0 : ((e i : Fin 1) : ℕ) = 0 := Nat.lt_one_iff.1 (e i).isLt
  change Canon.Link.unitCircleAt ((e i : Fin 1) : ℕ) ((2 * Real.pi)⁻¹ * t) = Knot.unknotCurve t
  rw [Canon.Link.unitCircleAt, mul_inv_cancel_left₀ (by positivity), h0, Knot.unknotCurve]
  simp

/-- **The framed unknot of the proofs with framing `k` is the official unknot with the integer
`k`**, for every `k`, after the change of parameter from period one to period `2π`. -/
theorem ofPeriodOne_framedUnknot (k : ℤ) :
    Knot.IntFramedLink.ofPeriodOne (framedUnknot k) (component k) = ⟨Knot.unknot, fun _ => k⟩ :=
  congrArg₂ Knot.IntFramedLink.mk
    (ofPeriodOne_eq_unknot (Canon.SpatialFramedLink.framedUnknot_toLink k) _)
    (funext fun _ => (Canon.SpatialFramedLink.exists_toLink_eq_framingNumber (Canon.Link.unlink 1)
      k).choose_spec.2 _)

/-- **The framed unknot of the proofs with framing `k` is the official positive unknot exactly when
`k = 1`**: only then is there a tubular neighbourhood of its curve whose parallel has the framing as
linking number and which cuts out the closed tube of the official positive unknot. -/
theorem exists_tube_eq_positiveUnknot_iff (k : ℤ) :
    (∃ T : Knot.Tube (Knot.IntFramedLink.ofPeriodOne (framedUnknot k) (component k)).toLink,
      (T.corePair 0).linkingNumber 0 1 =
        (Knot.IntFramedLink.ofPeriodOne (framedUnknot k) (component k)).framing 0 ∧
      (SharedLemmasB.tubeFramedLink T).toFun (0 : Fin 1) =
        FramedLink.positiveUnknot.toFun ()) ↔ k = 1 := by
  rw [ofPeriodOne_framedUnknot]
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨b, hb, hr⟩ := isFramingNumber_positiveUnknot ()
    refine hT.symm.trans (SharedLemmasB.eq_linkingNumber_of_isFramingNumber T (k := 0)
      ⟨b, hb, ?_⟩).symm
    rw [hr]
    exact congrArg Set.range (funext fun p => DFunLike.congr_fun h.symm _)
  · rintro rfl
    exact ⟨positiveTube, linkingNumber_positiveTube,
      ContinuousMap.ext tubeFramedLink_positiveTube⟩

end Published2.Links.FramedUnknot
