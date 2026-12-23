import Canon.Khovanov.Spectrum
import Canon.Lemmas.Links3.Proofs.LinkHomology.CubeRealizations
import Canon.Lemmas.Links3.Proofs.LinkHomology.KhovanovFunctors
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.LeftPair
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovSpectrum

/-!
# Khovanov spectra

Some proofs build the Khovanov spectrum of a diagram `Canon.LinkDiagram` from a functor on the cube,
given by span data, and a spatial refinement of it (`Canon.LinkHomology.khovanovSpectrum`).
Officially the Khovanov spectra of an oriented code form a class (`KhovanovB.IsSpectrum`). For a
planar diagram these are the same based spaces with the same numbers of desuspensions, up to based
homeomorphism: with the ladybug matching of the right pair for the code of the diagram, and with
that of the left pair for the code of the diagram turned over.

## Main results

* `Published3.Links.KhovanovSpectra.exists_isSpectrum`: every Khovanov spectrum of the proofs is an
  official one.
* `Published3.Links.KhovanovSpectra.exists_khovanovSpectrum`: every official one arises.
* `Published3.Links.KhovanovSpectra.exists_isSpectrum_left`: the left pair.
-/

open CategoryTheory Burnside Diagram Diagram.PD Canon.LinkHomology
open Published3.Links.CubeFunctors Published3.Links.CubeRealizations
open Published3.Links.KhovanovFunctors

namespace Published3.Links.KhovanovSpectra

/-- A functor on the cube isomorphic to a Khovanov functor is a Khovanov functor. -/
theorem isKhovanovFunctor_of_iso {D : Canon.LinkDiagram} {J : Set ℤ}
    {F F' : BurnsideCubeFunctor D.numCrossings} {left : Bool} (e : BurnsideCubeFunctor.Iso F F')
    (hF : IsKhovanovFunctor D J F left) : IsKhovanovFunctor D J F' left := by
  obtain ⟨gen, hedge, hface⟩ := hF
  refine ⟨fun v => (e.symm.obj v).trans (gen v), fun u v h hc x y => ?_,
    fun u v v' w huv hvw huv' hv'w i i' hv hv' hu hlady p q hpq s hs => ?_⟩
  · refine (Nat.card_congr ((e.symm.hom h).subtypeEquiv fun a => ?_)).trans
      (hedge u v h hc (e.symm.obj u x) (e.symm.obj v y))
    rw [e.symm.src_hom, e.symm.tgt_hom, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  · have hp := e.symm.comp_hom huv hvw p.1.2 p.1.1 p.2
    have hq := e.symm.comp_hom huv' hv'w q.1.2 q.1.1 q.2
    have key := hface u v v' w huv hvw huv' hv'w i i' hv hv' hu hlady _ _
      (hp.symm.trans ((congrArg (e.symm.hom (hvw.trans huv)) hpq).trans hq)) s hs
    have hlabel : ∀ (v : CubeVertex D.numCrossings) {x y : F.obj v}, x = y →
        (gen v x).1.label (D.circleThrough (gen v x).1.state s) =
          (gen v y).1.label (D.circleThrough (gen v y).1.state s) := by
      rintro v x _ rfl
      rfl
    exact (hlabel v (e.symm.tgt_hom huv p.1.2)).symm.trans
      (key.trans (hlabel v' (e.symm.tgt_hom huv' q.1.2)))

variable {D : Canon.LinkDiagram} (h : D.IsPlanar) {J : Set ℤ}

/-- The desuspensions of a realisation by the negative crossings of the code are those by the
negative crossings of the diagram. -/
theorem degree_suspend {X : Topology.FormalSuspension.{0}} {m : ℤ} (hX : X.degree = -m) :
    (X.suspend (-((Finset.univ.filter fun c =>
      (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = -1).card :
        ℤ))).degree = -(m + D.numNegative) := by
  have hn := card_sign_eq_neg_one_ofLinkOrientation D h
  show X.degree + -_ = _
  rw [hX, neg_add]
  exact congrArg (fun n : ℕ => -m + -(n : ℤ)) hn

/-- **Khovanov spectra.** Every Khovanov spectrum that the proofs build for a planar diagram with
the matching of the right pair is an official Khovanov spectrum of the code of the diagram, up to a
based homeomorphism, with the same number of desuspensions. -/
theorem exists_isSpectrum {F : BurnsideCubeFunctor D.numCrossings} (hF : IsKhovanovFunctor D J F)
    {k : ℕ} (r : Canon.LinkHomology.SpatialRefinement F k) :
    ∃ X, KhovanovB.IsSpectrum (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) J X ∧
      X.degree = -(khovanovSpectrum hF r).shift ∧
      ∃ e : (khovanovSpectrum hF r).space ≃ₜ X.space.right,
        e (khovanovSpectrum hF r).base = X.space.pt := by
  obtain ⟨R, -, he, hd⟩ := exists_refinement_homeomorph F r
  refine ⟨_, ⟨laxOfCube F, (isKhovanovFunctor_toCubeFunctor_iff h J).1
    (isKhovanovFunctor_of_iso (toCubeFunctorIso F).symm hF), k, R, rfl⟩, degree_suspend h hd, he⟩

/-- Every official Khovanov spectrum of the code of a planar diagram is, up to a based homeomorphism
and with the same number of desuspensions, one that the proofs build with the matching of the right
pair. -/
theorem exists_khovanovSpectrum {X : Topology.FormalSuspension.{0}}
    (hX : KhovanovB.IsSpectrum (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) J X) :
    ∃ (F : BurnsideCubeFunctor D.numCrossings) (hF : IsKhovanovFunctor D J F) (k : ℕ)
      (r : Canon.LinkHomology.SpatialRefinement F k),
      X.degree = -(khovanovSpectrum hF r).shift ∧
      ∃ e : (khovanovSpectrum hF r).space ≃ₜ X.space.right,
        e (khovanovSpectrum hF r).base = X.space.pt := by
  obtain ⟨L, hL, k, R, rfl⟩ := hX
  exact ⟨toCubeFunctor L, (isKhovanovFunctor_toCubeFunctor_iff h J).2 hL, k, R.toCubeRefinement,
    degree_suspend h rfl, R.exists_homeomorph_toCubeRefinement⟩

/-- Every Khovanov spectrum that the proofs build for a planar diagram with the matching of the left
pair is an official Khovanov spectrum of the code of the diagram turned over, up to a based
homeomorphism, with the same number of desuspensions. -/
theorem exists_isSpectrum_left {F : BurnsideCubeFunctor D.numCrossings}
    (hF : IsKhovanovFunctor D J F true) {k : ℕ} (r : Canon.LinkHomology.SpatialRefinement F k) :
    ∃ X, KhovanovB.IsSpectrum
        (ofUnoriented D.turnedOver.toUnorientedDiagram
          (h.turnedOver D.toUnorientedDiagram D.isPositive))
        (ofLinkOrientation D.turnedOver (h.turnedOver D.toUnorientedDiagram D.isPositive)) J X ∧
      X.degree = -(khovanovSpectrum hF r).shift ∧
      ∃ e : (khovanovSpectrum hF r).space ≃ₜ X.space.right,
        e (khovanovSpectrum hF r).base = X.space.pt :=
  exists_isSpectrum (D := D.turnedOver) (h.turnedOver D.toUnorientedDiagram D.isPositive)
    ((isKhovanovFunctor_turnedOver_iff h).2 hF) r

end Published3.Links.KhovanovSpectra
