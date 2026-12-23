import Canon.Lemmas.Links2.LocalCoefficients.ChangeOfRing
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.PairHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Localization

/-!
# Change of the coefficient ring in the twisted homology of pairs

For a system of units of a ring `R` on the singular edges of a space and a ring homomorphism
`φ : R → S`, the map from the twisted homology of a pair over `R` to that over `S` is the official
change of coefficients in relative homology, for the map of systems of rank one that is `φ` on every
fibre.
-/

noncomputable section

open CategoryTheory Canon AlgebraicTopology

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The official change of coefficients carries the class of a relative cycle to the class of its
image. -/
theorem homologyChangeOfRing_cycleClass {L : Published2.LocalCoefficients.LocalSystem.{0, 0, 0} R X}
    {M : Published2.LocalCoefficients.LocalSystem.{0, 0, 0} S X}
    (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ) (B : Set X) {k : ℕ}
    {x : (relativeChainComplex L B).X k} (hx : IsCycle R (relativeChainComplex L B) k x) :
    (homologyChangeOfRing φ f B k).hom (cycleClass R (relativeChainComplex L B) k x) =
      cycleClass S (relativeChainComplex M B) k ((relativeChangeOfRing φ f B).f k x) := by
  obtain ⟨z, hz, h⟩ := exists_homologyChangeOfRing_eq (φ := φ) (f := f)
    (((relativeChainComplex L B).sc k).moduleCatCyclesIso.inv.hom ⟨x, hx⟩)
  rw [cycleClass_of_isCycle R k x hx]
  refine h.trans ?_
  rw [iCycles_moduleCatCyclesIso_inv R k x hx] at hz
  have hy : IsCycle S (relativeChainComplex M B) k ((relativeChainComplex M B).iCycles k z) := by
    have h0 := (relativeChainComplex M B).iCycles_d k ((ComplexShape.down ℕ).next k)
    exact congrArg (fun g => g.hom z) h0
  refine .trans ?_ (congrArg (cycleClass S (relativeChainComplex M B) k) hz)
  rw [cycleClass_of_isCycle S k _ hy]
  refine congrArg _ ((ModuleCat.mono_iff_injective ((relativeChainComplex M B).iCycles k)).1
    inferInstance ?_)
  exact (iCycles_moduleCatCyclesIso_inv S k _ hy).symm

/-- The map of systems of rank one that is `φ` on every fibre. -/
def changeOfUnits (θ : EdgeTwist X R) : ofUnits (edgeTwistEquiv θ) ⟶
    ofUnits (edgeTwistEquiv (θ.mapRing φ)) ⋙ ModuleCat.restrictScalars φ :=
  ofUnitsMap φ fun γ => by
    induction γ using _root_.Quotient.inductionOn with | _ p => rfl

/-- The changes of coefficients agree on chains. -/
theorem changeOfRing_chainEquiv (θ : EdgeTwist X R) {k : ℕ} (c : TwistedChains X R k) :
    changeOfRing φ (changeOfUnits φ θ) k (chainEquiv θ k c) =
      chainEquiv (θ.mapRing φ) k (mapCoeffs φ k c) :=
  DFinsupp.ext fun _ => rfl

/-- The changes of coefficients agree on relative chains. -/
theorem relativeChangeOfRing_toRelative (θ : EdgeTwist X R) (B : Set X) {k : ℕ}
    (c : TwistedChains X R k) :
    (relativeChangeOfRing φ (changeOfUnits φ θ) B).f k (toRelative θ B k c) =
      toRelative (θ.mapRing φ) B k (mapCoeffs φ k c) :=
  congrArg (chainsIn (ofUnits (edgeTwistEquiv (θ.mapRing φ))) B k).mkQ
    (changeOfRing_chainEquiv φ θ c)

/-- The change of coefficients commutes with the map of chains that a continuous map induces. -/
theorem mapCoeffs_pushTwisted {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {k : ℕ}
    (c : TwistedChains X R k) :
    mapCoeffs φ k (pushTwisted R f k c) = pushTwisted S f k (mapCoeffs φ k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a => rw [pushTwisted_single, mapCoeffs_single, mapCoeffs_single, pushTwisted_single]

/-- **Change of coefficients.**  The map `EdgeTwist.changeRing` from the twisted homology of `A`
modulo `B` over `R` to that over `S` is the official change of coefficients in relative homology,
for all subsets `A` and `B` and every ring homomorphism. -/
theorem pairHomologyEquiv_changeRing (θ : EdgeTwist X R) (A B : Set X) (k : ℕ)
    (z : θ.PairHomology A B k) :
    pairHomologyEquiv (θ.mapRing φ) A B k (θ.changeRing φ A B k z) =
      (homologyChangeOfRing φ (changeOfUnits φ (θ.comap (subtypeInclusion A)))
        (Subtype.val ⁻¹' B) k).hom (pairHomologyEquiv θ A B k z) := by
  obtain ⟨w, rfl⟩ := (subspaceMap_bijective θ A (fun _ => rfl) k).2 z
  obtain ⟨c, rfl⟩ := relClass_surjective w
  have hc : mapCoeffs φ k c.1 ∈ relCycles ((θ.mapRing φ).comap (subtypeInclusion A)).boundary
      (twistedWithin S Set.univ) (twistedWithin S (Subtype.val ⁻¹' B)) k :=
    mapsTo_relCycles (mapCoeffs φ) (fun _ _ h => mapCoeffs_mem_within φ h)
      (fun _ _ h => mapCoeffs_mem_within φ h)
      (boundary_mapCoeffs (θ.comap (subtypeInclusion A)) φ) c.2
  have h : θ.changeRing φ A B k (subspaceMap θ A (fun _ => rfl) k (Canon.relClass _ _ _ k c)) =
      subspaceMap (θ.mapRing φ) A (fun _ => rfl) k (Canon.relClass _ _ _ k ⟨_, hc⟩) :=
    congrArg (Canon.relClass _ _ _ k) (Subtype.ext (mapCoeffs_pushTwisted φ _ c.1))
  have hz : IsCycle R (relativeChainComplex (ofUnits (edgeTwistEquiv
      (θ.comap (subtypeInclusion A)))) (Subtype.val ⁻¹' B)) k (toRelative _ _ k c.1) :=
    (mem_relCycles_iff (fun _ _ => by rw [twistedWithin_univ]; trivial)
      (toRelative_eq_zero_iff _ _) (toRelative_boundary _ _)).1 c.2
  have e := homologyChangeOfRing_cycleClass φ (changeOfUnits φ (θ.comap (subtypeInclusion A)))
    (Subtype.val ⁻¹' B) hz
  rw [h, pairHomologyEquiv_relClass, pairHomologyEquiv_relClass, e,
    relativeChangeOfRing_toRelative]
  rfl

end Published2.Links.LocalCoefficients
