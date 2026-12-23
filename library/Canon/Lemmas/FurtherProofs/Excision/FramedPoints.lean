/-
Framings of the critical points of a twisted instanton complex over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.CarriedPoints
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowFramings

/-!
# Framed critical points over an orbifold

A critical connection over the orbifold has a framing, and each of its framings has a sign.  The
relative sign of two framings is the product of their signs.

## Main results

* `FarTopology.Excision.TwistedFloerData.exists_point_eq`,
  `FarTopology.Excision.TwistedFloerData.exists_isFramed`: critical connections have framings.
* `FarTopology.Excision.TwistedFloerData.OrientedPoint.exists_isFramed`: framed critical points are
  carried to such.
* `FarTopology.Excision.TwistedFloerData.IsFramed.relSign_eq`: **relative signs.**
-/

open scoped Manifold Topology
open Filter Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (relSign)

noncomputable section

namespace FarTopology.Excision.TwistedFloerData

variable {X : TwistedLink} [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}
  {a : TwistedFloerData X φ} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}
  {O : Set (a.bundleSlice hA c).Slice} {ι : Type} {D : BifoldSlice.Division a.field S O ι}
  {hS : IsTerm S} {B : {B // S.IsCritical B}} {p q : a.OrientedPoint} {s s' : ℤ}

/-- The framings are those of the operators over the orbifold. -/
theorem OrientedPoint.isFraming_endOperator (hp : p.point = ofCritical (a := a.webData) hS B) :
    p.framing.IsFraming ((BifoldSlice.slowOperators a.field hS).endOperator B.1)
      (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations a.atlas) := by
  obtain ⟨x, f, hf⟩ := p
  subst hp
  exact (BifoldSlice.endOperator_ofForm a.field hS B.2.1).symm ▸ hf

/-- The signs of the ends with small weights. -/
theorem _root_.FurtherProofs.Orbifold.Official.BifoldSlice.Division.areEndSigns
    (D : BifoldSlice.Division a.field S O ι) : SliceDatum.AreEndSigns
      (BifoldSlice.unitForm a.field S) (Ioc 0 D.weight) D.weightedSigns :=
  D.unitForm_eq ▸ D.areContinuedSigns.areEndSigns

/-- **Framings have signs.** -/
theorem exists_isUnit_isFramed (D : BifoldSlice.Division a.field S O ι)
    (hp : p.point = ofCritical (a := a.webData) hS B) : ∃ s, IsUnit s ∧ IsFramed D hS p B s := by
  obtain ⟨s, hs, h⟩ := SlowOperators.exists_hasSign (Ultrafilter.of_le (𝓝[>] (0 : ℝ)))
    D.areContinuedSigns.pos D.areEndSigns (OrientedPoint.isFraming_endOperator hp)
  exact ⟨s, hs, hp, h⟩

/-- **Critical points have framings.** -/
theorem exists_point_eq (h : ∀ i, Convex ℝ (a.atlas.domain i)) (x : a.CriticalPoint) :
    ∃ p : a.OrientedPoint, p.point = x := by
  let N := a.bundleSlice h x.1
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm N.metric N.isOriented N.convex_domain a.perturbation
    x.1.spin N.isConnection
  obtain ⟨b, hb⟩ := SlowOperators.exists_isFraming (𝒮 := BifoldSlice.slowOperators a.field hS)
    (A := ⟨_, (isCritical_toForm_iff _ _ _ _ hS x.1.isConnection).2 x.2⟩)
  exact ⟨⟨x, b, BifoldSlice.endOperator_eq a.field hS x.1.isConnection ▸ hb⟩, rfl⟩

/-- **Critical connections have framings** with signs. -/
theorem exists_isFramed (D : BifoldSlice.Division a.field S O ι) (hS : IsTerm S)
    (B : {B // S.IsCritical B}) : ∃ p s, IsFramed D hS p B s := by
  obtain ⟨p, hp⟩ := exists_point_eq hA (ofCritical (a := a.webData) hS B)
  obtain ⟨s, -, h⟩ := exists_isUnit_isFramed D hp
  exact ⟨p, s, h⟩

/-- **Framed critical points** which are carried to the given bundle. -/
theorem OrientedPoint.exists_isFramed (D : BifoldSlice.Division a.field S O ι) (hS : IsTerm S)
    {τ : FrameZeroForm a.atlas}
    (h : IsTwistedIso φ p.connection (ofCritical (a := a.webData) hS B).1 τ) :
    ∃ p' s, p.IsCarried p' τ ∧ IsFramed D hS p' B s := by
  obtain ⟨p', h1, h2⟩ := p.exists_isCarried (c := ofCritical (a := a.webData) hS B) h
  obtain ⟨s, -, h3⟩ := exists_isUnit_isFramed D h1
  exact ⟨p', s, h2, h3⟩

/-- **The relative sign of two framings** of a critical connection. -/
theorem IsFramed.relSign_eq (hp : IsFramed D hS p B s) (hq : IsFramed D hS q B s') :
    relSign (endOperator a.field a.perturbation q.connection.spin q.connection.form)
      (orientingSections q.connection.bundle) (orientingSections q.connection.bundle)
      (pointEvaluations a.atlas) p.framing q.framing = s * s' := by
  have h1 := SlowOperators.relSign_eq (Ultrafilter.of_le (𝓝[>] (0 : ℝ))) D.areContinuedSigns.pos
    D.areEndSigns (OrientedPoint.isFraming_endOperator hp.1)
      (OrientedPoint.isFraming_endOperator hq.1) hp.2 hq.2
  obtain ⟨x, f, hf⟩ := q
  obtain ⟨h2, h3⟩ := hq
  dsimp only at h2
  subst h2
  exact BifoldSlice.endOperator_ofForm a.field hS B.2.1 ▸ h1

/-- The sign of a framing is unique. -/
theorem IsFramed.unique (h : IsFramed D hS p B s) (h' : IsFramed D hS p B s') : s = s' := by
  obtain ⟨r, hr, h1⟩ := exists_isUnit_isFramed D h.1
  exact mul_left_cancel₀ hr.ne_zero ((h1.relSign_eq h).symm.trans (h1.relSign_eq h'))

end FarTopology.Excision.TwistedFloerData
