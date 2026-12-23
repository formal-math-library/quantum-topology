/-
The slices of marked connections for good official data.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.RegularCylinder

/-!
# Slices of marked connections

Official data of instanton homology give data of instanton homology modulo two over the orbifold, on
the bundle of each marked connection.

## Main result

* `FurtherProofs.Orbifold.Official.isRegularModTwo_markedSlice`,
  `FurtherProofs.Orbifold.Official.exists_isRegularModTwo`
-/

open scoped Manifold ContDiff
open InstantonWeb

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {K U w : Set M}

local instance : BorelSpace M := ⟨rfl⟩

/-- **Official data** are regular on the slice of each marked connection. -/
theorem isRegularModTwo_markedSlice {a : FloerData (𝓡 3) K U w}
    {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    (ha : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (Bifold a.atlas)))ᶜ)
    {c : MarkedConnection a.atlas U w}
    {S : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions}
    (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)
    (hS' : S.IsSmoothTerm) :
    let N := (markedSlice a.metric a.isOriented hA c).datum S
    N.IsRegularModTwo ∧ N.cylinder.IsRegularUpTo N.perturbation 2 := by
  let N := (markedSlice a.metric a.isOriented hA c).datum S
  have hM : ConnectedSpace (Bifold a.atlas) := inferInstanceAs (ConnectedSpace M)
  have : ConnectedSpace N.Slice := hM
  have : SecondCountableTopology (Bifold a.atlas) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hr : S.IsRegular := isRegular (M := M) (c := c) hS a.isGood
  exact ⟨isRegularModTwo hS hS'
    ((N.exists_keeps_detectsAt ha (Γ := Empty) (u := fun g => g.elim) (c := fun g => g.elim)
      (fun g => g.elim) fun g => g.elim).imp fun _ h => ⟨h.1, fun S hS => (h.2.1 S hS).1,
        fun b hb h0 => h.2.2 b hb h0 fun g => g.elim⟩) (SliceDatum.exists_isClock (N := N) ha hr),
    SliceDatum.isRegularUpTo hr zero_le_two (SliceDatum.isRegularTo (by simp) hr
      fun h hb hb' _ hC hk => surjective_sliceDeriv (M := M) (c := c) hS a.isGood h hb hb' hC hk)⟩

/-- **Official data** make the slice of each marked connection regular. -/
theorem exists_isRegularModTwo (a : FloerData (𝓡 3) K U w)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (ha : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (Bifold a.atlas)))ᶜ)
    (c : MarkedConnection a.atlas U w) :
    ∃ S : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions,
      IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S ∧
      let N := (markedSlice a.metric a.isOriented hA c).datum S
      N.IsRegularModTwo ∧ N.cylinder.IsRegularUpTo N.perturbation 2 := by
  obtain ⟨S, ⟨hS, -⟩, hS'⟩ := exists_isSmoothTerm a.metric a.isOriented hA a.perturbation c.spin
    c.isConnection
  exact ⟨S, hS', isRegularModTwo_markedSlice ha hS' hS⟩

end FurtherProofs.Orbifold.Official
