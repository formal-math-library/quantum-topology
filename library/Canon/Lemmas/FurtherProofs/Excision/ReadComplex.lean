/-
The complex of twisted singular instanton homology over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Excision.EmptyComplex
import Canon.Lemmas.FurtherProofs.Excision.RegularSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UniqueMarked

/-!
# The complex of twisted singular instanton homology over an orbifold

The orbifold of data of twisted singular instanton homology is a disjoint union of slices.  The
framed critical points are the orbits of their generators, with signs.

## Main results

* `FarTopology.Excision.TwistedFloerData.exists_isReadBy`: **the complex over the orbifold.**
-/

open scoped Manifold
open Function Set InstantonWeb
open GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (relSign)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {E : TorusExcision X X'}

/-- Isomorphisms twisted by the duals of the tori can be divided. -/
theorem isTwistedIso_tori_div {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    {c c' c'' : MarkedConnection A univ X.curve} {τ σ : FrameZeroForm A}
    (h : IsTwistedIso (dualClasses E.tori) c c' τ)
    (h' : IsTwistedIso (dualClasses E.tori) c c'' σ) :
    IsTwistedIso (dualClasses E.tori) c' c'' fun i x => σ i x * star (τ i x) := by
  rw [isTwistedIso_tori_iff] at *
  have h1 := isBundleIso_star h.1
  exact ⟨isBundleIso_trans h1 h'.1, carries_trans h1.1 h'.1.1 (carries_symm h.1.1 h.1.2.1 h.2.1)
    h'.2.1, isCompatible_trans h'.1 sdiff_subset (isCompatible_symm h.1 h.2.2) h'.2.2⟩

namespace TwistedFloerData

/-- Critical marked connections on the bundle of `c` are critical connections over the orbifold. -/
theorem exists_eq_ofCritical [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}
    (hS : IsTerm S) {x : a.CriticalPoint} {F : FrameOneForm a.atlas}
    (hF : c.bundle.IsConnection F) (h : x.1 = ⟨c.bundle, F, hF, c.spin, c.isMarking⟩) :
    ∃ B : {B // S.IsCritical B}, x = ofCritical (a := a.webData) hS B ∧
      B.1 = BifoldSlice.read (N := a.bundleSlice hA c) F := by
  obtain ⟨x, hx⟩ := x
  subst h
  have h1 : c.form + ofForm a.metric hA c.bundle (toForm a.metric hA (F - c.form)) = F := by
    rw [ofForm_toForm _ _ (isOneForm_sub hF c.isConnection), add_sub_cancel]
  refine ⟨⟨_, (mem_criticalSet_iff (a := a.webData) hS (isConnection_toForm _ _ _ c.isConnection
    (isOneForm_sub hF c.isConnection))).1 (h1.symm ▸ hx)⟩, Subtype.ext ?_, rfl⟩
  have h2 {F' : FrameOneForm a.atlas} (hF' : c.bundle.IsConnection F') (h : F' = F) :
      (⟨c.bundle, F, hF, c.spin, c.isMarking⟩ : MarkedConnection a.atlas univ X.curve) =
        ⟨c.bundle, F', hF', c.spin, c.isMarking⟩ := by
    subst h
    rfl
  exact h2 _ h1

variable [Nonempty X.Y] {a : TwistedFloerData X (dualClasses E.tori)}
  {hA : ∀ i, Convex ℝ (a.atlas.domain i)} {c : MarkedConnection a.atlas univ X.curve}
  {S : SliceTerm (a.bundleSlice hA c).quaternions} {hS : IsTerm S} {B B' : {B // S.IsCritical B}}
  {p q : a.OrientedPoint} {s s' : ℤ} {ι : Type}
  {D : BifoldSlice.Division a.field S (E.toriᶜ : Set X.Y) ι}

private theorem isTwistedIso_iff (hp : p.point = ofCritical (a := a.webData) hS B)
    (hq : q.point = ofCritical (a := a.webData) hS B') {τ : FrameZeroForm a.atlas} :
    IsTwistedIso (dualClasses E.tori) p.connection q.connection τ ↔
      IsTwistedIso (dualClasses E.tori) (ofCritical (a := a.webData) hS B).1
        (ofCritical (a := a.webData) hS B').1 τ := by
  rw [OrientedPoint.connection, OrientedPoint.connection, hp, hq]
  rfl

/-- **Framed critical points on one bundle** are the same if they have one orbit. -/
theorem IsFramed.samePoint_iff (hp : IsFramed D hS p B s) (hq : IsFramed D hS q B' s') {ε : ℤ} :
    SamePoint p q ε ↔ D.orbit B = D.orbit B' ∧ ε = s * s' := by
  have h2 {τ : FrameZeroForm a.atlas}
      (h : IsTwistedIso (dualClasses E.tori) p.connection q.connection τ) :
      relSign (endOperator a.field a.perturbation q.connection.spin q.connection.form)
        (orientingSections q.connection.bundle) (orientingSections q.connection.bundle)
        (pointEvaluations a.atlas)
        (p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) q.framing =
      s * s' := by
    obtain ⟨p', hp', h3⟩ := p.exists_isCarried (c := q.point) h
    exact h3.framing_eq ▸ (hp.of_isCarried h3 (hp'.trans hq.1)).relSign_eq hq
  rw [orbit_eq_iff (hS := hS)]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, (isTwistedIso_iff hp.1 hq.1).1 hτ⟩, h2 hτ⟩
  · rintro ⟨⟨τ, hτ⟩, rfl⟩
    have h1 := (isTwistedIso_iff hp.1 hq.1).2 hτ
    exact ⟨τ, h1, (h2 h1).symm⟩

/-- **Framed critical points** may be carried to the bundle of one marked connection. -/
theorem exists_isCarried_ofCritical (hS : IsTerm S) (q : a.OrientedPoint) :
    ∃ (p : a.OrientedPoint) (τ : FrameZeroForm a.atlas) (B : {B // S.IsCritical B}),
      q.IsCarried p τ ∧ p.point = ofCritical (a := a.webData) hS B := by
  obtain ⟨σ, hσ, hc⟩ := exists_isBundleIso_isCompatible a.metric a.bifold.isOriented hA
    a.field.isLocallyDouble X.isClosed_link X.isLinkLocus q.connection c
  let c' : MarkedConnection a.atlas univ X.curve :=
    ⟨c.bundle, carriedForm σ q.connection.form, isConnection_carriedForm hσ
      q.connection.isConnection, c.spin, c.isMarking⟩
  have h1 : IsTwistedIso (dualClasses E.tori) q.connection c' σ := isTwistedIso_tori_iff E |>.2
    ⟨hσ, carries_carriedForm hσ, isCompatible_mono sdiff_subset hc⟩
  have h2 : c'.form ∈ criticalForms a.metric a.perturbation c.spin :=
    (keeps_of_isTwistedIso h1).mem_criticalSet hσ c'.isConnection (carries_carriedForm hσ) q.point.2
  obtain ⟨p, hp, h3⟩ := q.exists_isCarried (c := ⟨c', h2⟩) h1
  obtain ⟨B, hB, -⟩ := exists_eq_ofCritical hS (x := ⟨c', h2⟩) c'.isConnection rfl
  exact ⟨p, σ, B, h3, hp.trans hB⟩

/-- **The framed critical points are the orbits**, with signs. -/
private theorem exists_isReadBy_of_isTerm [Fintype ι] [DecidableEq ι] (hS : IsTerm S)
    {r : ι → ℕ} (hi : Injective r) : ∃ cls σ, IsReadBy D r cls σ := by
  obtain ⟨e, he⟩ := D.hasParts.exists_arePartSigns (N := (a.bundleSlice hA c).datum S)
    D.isRegular (fun i => (D.slice i).isRegular) hi
  choose p τ B hp h1 using exists_isCarried_ofCritical (c := c) hS
  choose s hs h2 using fun q => exists_isUnit_isFramed D (h1 q)
  have key (q B' s') (h : IsFramed D hS q B' s') :
      D.orbit (B q) = D.orbit B' ∧ (e ⟦B q⟧ * s q : ℤ) = e ⟦B'⟧ * s' := by
    have h3 := h.of_isCarried (hp q) (h1 q)
    have h4 : D.orbit B' = D.orbit (B q) :=
      (orbit_eq_iff (hS := hS)).2 ⟨_, (isTwistedIso_iff h.1 (h1 q)).1 (hp q).isTwistedIso⟩
    rw [he.eq_of_orbit_eq hi h4, h3.unique (h2 q)]
    exact ⟨h4.symm, rfl⟩
  refine ⟨fun q => D.orbit (B q), fun q => e ⟦B q⟧ * s q, ⟨fun o => ?_, fun q =>
    (e ⟦B q⟧).isUnit.mul (hs q), fun {q q' ε} hε => ?_⟩, fun _ => ⟨hS, e, he, key⟩⟩
  · choose x hx using fun i => Quot.exists_rep (o i)
    choose C hC using fun i => (x i).exists_rep
    obtain ⟨A, hA⟩ := D.hasParts.exists_restrict_eq C
    obtain ⟨q, t, hq⟩ := exists_isFramed D hS A
    refine ⟨q, (key q A t hq).1.trans (funext fun i => ?_)⟩
    rw [← hx, ← hC, ← hA]
    rfl
  · rw [samePoint_iff_of_isCarried isTwistedIso_tori_div (hp q) (hp q'),
      (h2 q).samePoint_iff (h2 q')]
    refine and_congr_right fun h => ?_
    rw [he.eq_of_orbit_eq hi h, mul_mul_mul_comm, Int.units_coe_mul_self, one_mul]

/-- **The slices of the orbifold** for good data with framed critical points. -/
private theorem exists_division (p : a.OrientedPoint) :
    ∃ S : SliceTerm (a.bundleSlice hA c).quaternions, IsTerm S ∧
      Nonempty (BifoldSlice.Division a.field S (E.toriᶜ : Set X.Y)
        (ConnectedComponents (a.bundleSlice hA c).Slice)) := by
  obtain ⟨S, hS, hs, hl, hr, h⟩ := a.exists_isTerm hA c
  have hc : Nonempty ((a.bundleSlice hA c).datum S).CriticalClass :=
    have ⟨_, _, B, _⟩ := exists_isCarried_ofCritical (c := c) hS p
    ⟨⟦B⟧⟩
  exact ⟨S, hS, BifoldSlice.exists_division a.field (isSlight_compl_regular a.atlas)
    (SliceDatum.areLocalParts_inclusion (N := (a.bundleSlice hA c).datum S) hl)
      (SliceDatum.isSmoothTerm_component hs) (SliceDatum.isRegular_component hl hr) (h hc)
        fun k => hS.isSymmetryGroup.component hl fun _ => hc⟩

/-- **The complex of twisted singular instanton homology** over the orbifold: the framed critical
points are the orbits of the generators of the slices, with signs. -/
theorem exists_isReadBy (hE : E.IsNonIntegralAway) (a : TwistedFloerData X (dualClasses E.tori))
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (c : MarkedConnection a.atlas univ X.curve) :
    ∃ (S : SliceTerm (a.bundleSlice hA c).quaternions) (ι : Type) (_ : Fintype ι)
      (_ : DecidableEq ι) (D : BifoldSlice.Division a.field S (E.toriᶜ : Set X.Y) ι),
        ∀ r : ι → ℕ, Injective r → ∃ cls σ, IsReadBy D r cls σ := by
  have : Finite (ConnectedComponents (a.bundleSlice hA c).Slice) :=
    inferInstanceAs (Finite (ConnectedComponents ((a.bundleSlice hA c).datum 0).Slice))
  let := Fintype.ofFinite (ConnectedComponents (a.bundleSlice hA c).Slice)
  let := Classical.decEq (ConnectedComponents (a.bundleSlice hA c).Slice)
  rcases isEmpty_or_nonempty a.OrientedPoint with h | ⟨⟨p⟩⟩
  · obtain ⟨S, D, hD⟩ := exists_division_of_isEmpty hE a hA c
    exact ⟨S, _, _, _, D, fun r _ => ⟨isEmptyElim, isEmptyElim,
      ⟨isEmptyElim, isEmptyElim, fun {p} => isEmptyElim p⟩, fun ⟨p⟩ => isEmptyElim p⟩⟩
  · obtain ⟨S, hS, ⟨D⟩⟩ := exists_division (c := c) p
    exact ⟨S, _, _, _, D, fun r hi => exists_isReadBy_of_isTerm hS hi⟩

end TwistedFloerData

end FarTopology.Excision
