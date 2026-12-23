/-
Orbits and framings of critical connections under isomorphisms twisted by the duals of tori.
-/
import Canon.Lemmas.FurtherProofs.Excision.CarriedPoints
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Excision.TwistedTori
import Canon.Lemmas.FurtherProofs.Orbifold.Components.KeptPartSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedFramings
import Canon.Lemmas.FurtherProofs.Orbifold.Official.InnerTurns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SlightLocus

/-!
# Orbits and isomorphisms twisted by the duals of the tori

The automorphisms of a marked bundle which are twisted by the duals of the tori of an excision are
gauge transformations off the tori.  So the framed critical points which are carried to each other
are in the same orbit, and their framings have the same sign.

## Main results

* `FarTopology.Excision.TwistedFloerData.IsTerm.isSymmetryGroup`: they are symmetries of the slice.
* `FarTopology.Excision.TwistedFloerData.orbit_eq_iff`: critical connections have the same orbit if
  they are isomorphic by an isomorphism which is twisted by the duals of the tori.
* `FarTopology.Excision.TwistedFloerData.IsFramed.of_isCarried`: **the signs of framings.**
* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.eq_of_orbit_eq`: the signs
  of the limits.
-/

open scoped Manifold
open Function Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

namespace FurtherProofs.Orbifold.Official.BifoldSlice.Division

open FarTopology.Excision (OrbifoldField)

variable {N : BifoldSlice} {ξ : OrbifoldField N.metric} {S : SliceTerm N.quaternions}
  {O w : Set N.Space} {ι : Type} (D : N.Division ξ S (O : Set (Bifold N.atlas)) ι)
  {π : InstantonWeb.Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}
  {G : Set (FrameZeroForm N.atlas)}

include D in
/-- The critical connections are non-degenerate. -/
theorem isRegular : S.IsRegular :=
  D.hasParts.areRestrictions.isRegular fun i => (D.slice i).isRegular

/-- **The orbits** of critical connections are their classes modulo the group of automorphisms. -/
theorem orbit_eq_iff (h : IsSymmetryGroup N.metric π L G)
    (hG : turnGroup G = N.quaternions.innerOver (O : Set (Bifold N.atlas)))
    (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
    {B B' : {B // S.IsCritical B}} : D.orbit B = D.orbit B' ↔
      ∃ τ ∈ G, Carries τ (N.form + ofForm N.metric N.convex_domain N.bundle B.1)
        (N.form + ofForm N.metric N.convex_domain N.bundle B'.1) := by
  have h1 := h.isSymmetryGroup_turnGroup hS
  have h2 := h.orbit_eq_iff (X := B) (Y := B')
  rw [hG] at h1 h2
  exact funext_iff.trans ((D.hasParts.orbit_eq_iff h1 D.group_eq fun i =>
    (D.symmetry i).isSymmetryGroup).symm.trans h2)

end FurtherProofs.Orbifold.Official.BifoldSlice.Division

namespace FarTopology.Excision.TwistedFloerData

open GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

variable {X X' : TwistedLink} {E : TorusExcision X X'} {a : TwistedFloerData X (dualClasses E.tori)}

section Group

variable (c : MarkedConnection a.atlas univ X.curve)

private theorem isTwistedIso_iff {c c' : MarkedConnection a.atlas univ X.curve}
    {τ : FrameZeroForm a.atlas} : IsTwistedIso (dualClasses E.tori) c c' τ ↔
      c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
        c.spin.IsCompatible c'.spin (E.toriᶜ ∩ (univ \ (X.link ∪ X.curve))) τ := by
  rw [isTwistedIso_tori_iff, sdiff_eq _ E.tori, inter_comm]

/-- **The automorphisms of a marked bundle** which lift to determinant one off the tori. -/
theorem isSymmetryGroup_compl_tori : IsSymmetryGroup a.metric a.perturbation c.spin
    {τ | c.bundle.IsBundleIso c.bundle τ ∧
      c.spin.IsCompatible c.spin (E.toriᶜ ∩ (univ \ (X.link ∪ X.curve))) τ} where
  isBundleIso h := h.1
  mul_mem h h' := ⟨isBundleIso_trans h'.1 h.1,
    isCompatible_trans h.1 inter_subset_right h'.2 h.2⟩
  star_mem h := ⟨isBundleIso_star h.1, isCompatible_symm h.1 h.2⟩
  mem_of_isCompatible h h' := ⟨h, h' _ _ _⟩
  keeps {τ} h := keeps_of_isTwistedIso (c := c) (c' := ⟨c.bundle, carriedForm τ c.form,
    isConnection_carriedForm h.1 c.isConnection, c.spin, c.isMarking⟩)
      (isTwistedIso_iff.2 ⟨h.1, carries_carriedForm h.1, h.2⟩)
  eq_one {τ B} h hB hτ := a.actsFreely ⟨c.bundle, B, hB.1, c.spin, c.isMarking⟩ τ hB
    (isTwistedIso_iff.2 ⟨h.1, hτ, h.2⟩)

end Group

variable [Nonempty X.Y] {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas univ X.curve}
  {S : SliceTerm (a.bundleSlice hA c).quaternions} {ι : Type}
  {D : BifoldSlice.Division a.field S (E.toriᶜ : Set X.Y) ι} {hS : IsTerm S}
  {B B' : {B // S.IsCritical B}}

/-- The turns of these automorphisms are the gauge transformations off the tori. -/
theorem turnGroup_compl_tori : turnGroup {τ | (a.bundleSlice hA c).bundle.IsBundleIso
      (a.bundleSlice hA c).bundle τ ∧
      SpinLift.IsCompatible c.spin c.spin (E.toriᶜ ∩ (univ \ (X.link ∪ X.curve))) τ} =
    (a.bundleSlice hA c).quaternions.innerOver (E.toriᶜ : Set X.Y) :=
  turnGroup_eq_innerOver (N := a.bundleSlice hA c) c.spin (isClosed_tori E).isOpen_compl (by
    rw [← compl_eq_univ_sdiff]
    exact isSlight_of_isLinkLocus a.atlas X.isLinkLocus)

/-- **The gauge transformations off the tori** are symmetries of the slice. -/
theorem IsTerm.isSymmetryGroup (hS : IsTerm S) : ((a.bundleSlice hA c).datum S).IsSymmetryGroup
    ((a.bundleSlice hA c).quaternions.innerOver (E.toriᶜ : Set X.Y)) := by
  rw [← turnGroup_compl_tori]
  exact (isSymmetryGroup_compl_tori c).isSymmetryGroup_turnGroup (N := a.bundleSlice hA c) hS

/-- **The orbits** are the classes of critical connections modulo isomorphisms twisted by the duals
of the tori. -/
theorem orbit_eq_iff : D.orbit B = D.orbit B' ↔ ∃ τ, IsTwistedIso (dualClasses E.tori)
    (ofCritical (a := a.webData) hS B).1 (ofCritical (a := a.webData) hS B').1 τ :=
  (D.orbit_eq_iff (isSymmetryGroup_compl_tori c) turnGroup_compl_tori hS).trans
    (exists_congr fun _ => ⟨fun h => isTwistedIso_iff.2 ⟨h.1.1, h.2, h.1.2⟩, fun h =>
      have h1 := isTwistedIso_iff.1 h
      ⟨⟨h1.1, h1.2.2⟩, h1.2.1⟩⟩)

/-- **The signs of framings** are kept by isomorphisms. -/
theorem IsFramed.of_isCarried {p p' : a.OrientedPoint} {s : ℤ} {τ} (hp : IsFramed D hS p B s)
    (h : p.IsCarried p' τ) (hp' : p'.point = ofCritical (a := a.webData) hS B') :
    IsFramed D hS p' B' s := by
  have h1 : IsTwistedIso (dualClasses E.tori) (ofCritical (a := a.webData) hS B).1
      (ofCritical (a := a.webData) hS B').1 τ := by
    rw [← hp.1, ← hp']
    exact h.isTwistedIso
  have h2 := isTwistedIso_iff.1 h1
  refine ⟨hp', h.framing_eq ▸ ?_⟩
  exact BifoldSlice.hasSign_transport (isSymmetryGroup_compl_tori c) D.unitForm_eq
    D.areContinuedSigns D.isRegular (fun u hu => D.isKeptBy (turnGroup_compl_tori.le hu))
    ⟨h2.1, h2.2.2⟩ h2.2.1 (Ultrafilter.of_le _) hp.2

/-- **The signs of the limits** are the same for all critical connections in an orbit. -/
theorem _root_.FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.eq_of_orbit_eq
    [Fintype ι] [DecidableEq ι] {r : ι → ℕ} (hr : Injective r)
    {e : ((a.bundleSlice hA c).datum S).CriticalClass → ℤˣ} (he : D.hasParts.ArePartSigns r e)
    (h : D.orbit B = D.orbit B') : e ⟦B⟧ = e ⟦B'⟧ :=
  he.eq_of_forall_orbit_eq hr D.isRegular (fun i => (D.slice i).isRegular)
    (fun _ hu => D.isKeptBy hu) D.group_eq (fun i => (D.symmetry i).isSymmetryGroup)
    (fun i _ hu => (D.symmetry i).isKeptBy hu) (congrFun h)

end FarTopology.Excision.TwistedFloerData
