/-
Good data of twisted singular instanton homology on a marked bundle.
-/
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Orbifold.Components.OfficialTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Components.RegularTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses

/-!
# Good data on a marked bundle

The perturbation of data of twisted singular instanton homology is a term on each marked bundle.  It
is smooth, does not mix the components, and is regular over each of them if there are critical
connections.

## Main result

* `FarTopology.Excision.TwistedFloerData.exists_isTerm`
-/

open Set InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.TwistedFloerData

/-- **The term of the perturbation** is regular over the components if there are critical
connections. -/
theorem exists_isTerm {X : TwistedLink} [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (c : MarkedConnection a.atlas univ X.curve) :
    ∃ S : SliceTerm (a.bundleSlice hA c).quaternions, IsTerm S ∧ S.IsSmoothTerm ∧ S.IsLocal ∧
      S.IsRegular ∧ (Nonempty S.CriticalClass →
        ∀ k x, (((a.bundleSlice hA c).datum S).component k).perturbation.problem.IsRegularTo
          {z | z.2 ∈ (((a.bundleSlice hA c).datum S).component k).cylinder.withLimits x} 2) := by
  let N := a.bundleSlice hA c
  let : MeasurableSpace X.Y := N.instMeasurableSpaceSpace
  have : @BorelSpace X.Y _ N.instMeasurableSpaceSpace := ⟨rfl⟩
  have : Nonempty (Bifold a.atlas) := ‹Nonempty X.Y›
  have : SecondCountableTopology (Bifold a.atlas) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.Y
  obtain ⟨S, ⟨hs, -⟩, hS⟩ := exists_isSmoothTerm N.metric N.isOriented N.convex_domain
    a.perturbation c.spin N.isConnection
  have hr : S.IsRegular := isRegular (c := c) hS a.isGood
  exact ⟨S, hS, hs, hS.isLocal, hr, fun (_ : Nonempty (N.datum S).CriticalClass) =>
    SliceDatum.isRegularTo_component (N := N.datum S) hS.isLocal hr fun h hb hb' _ hC hk =>
      surjective_sliceDeriv (c := c) hS a.isGood h hb hb' hC hk⟩

end FarTopology.Excision.TwistedFloerData
