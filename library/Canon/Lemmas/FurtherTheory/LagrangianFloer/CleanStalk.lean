/-
Stalks of the perverse sheaf at clean points of the intersection.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.ChartMorse
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Comparison
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PerverseStalk

/-!
# Stalks of the perverse sheaf at clean points

At a point where two Lagrangians meet cleanly in dimension `l` the functions of the charts are sums
of squares in suitable coordinates.  So the stalk of the perverse sheaf has rank one, in degree
`-l`.

## Main results

* `FurtherTheory.LagrangianFloer.IsEmbeddedPair.homology_stalk`
-/

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (PairData IsCleanAt)

variable {k : Type} [CommRing k] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {L : PairData V} {A : LagrangianPair L.halfDim} {ι : A.ambient → V}
  {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
  (H : IsEmbeddedPair (L := L) ι s₀ s₁) {X : TopCat.{0}} {j : X → A.ambient}
  {hj : IsIntersection A j} {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
  (hK : IsPerverseSheafOfPair k hj K) {x : X} {l : ℕ} (hx : IsCleanAt L l (ι (j x)))
include H hK hx

/-- **The stalk of the perverse sheaf at a point where the Lagrangians meet cleanly in dimension
`l`** has rank one, in degree `-l`. -/
theorem IsEmbeddedPair.homology_stalk :
    Nonempty (((stalkFunctor k x).obj K.obj).homology (-(l : ℤ)) ≃ₗ[k] k) ∧
      ∀ i ≠ -(l : ℤ), IsZero (((stalkFunctor k x).obj K.obj).homology i) := by
  obtain ⟨c, hc⟩ := hK.1 x
  obtain ⟨z, rfl⟩ := c.exists_toIntersection_eq hj hc
  let F := c.toFamily
  have hz : ι (j (F.toIntersection hj z)) = (F.toChartFamily H).map (z.1.1.1, z.1.1.2, 0) :=
    congrArg ι (F.apply_toIntersection hj z)
  obtain ⟨m, e, hm, h0, h0z, ht, -, -, he, -⟩ := (F.toChartFamily H).exists_morseSubmersion hx
    (z := z.1.1) z.1.2 ((F.coordGradient_eq z.1.2).trans z.2) hz.symm
  let b := F.base.openPartialHomeomorphSubtypeCoe ⟨z.1⟩
  have hb (u) (hu : u ∈ b.target) : (b.symm u).1 = u := b.right_inv hu
  have ht' : ∀ p ∈ e.source, e p ∈ b.target := fun p hp => by
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact ht (e.map_source hp)
  have := hK.homology_stalk F z (e := e.trans b.symm) (x₀ := 0) ⟨h0, ht' _ h0⟩
    (fun p hp => (congrArg F.potential (hb _ hp.2)).trans (he p hp.1).1)
    (Subtype.ext ((hb _ (ht' _ h0)).trans h0z))
  rwa [show (m : ℤ) - L.halfDim = -l by rw [← hm]; push_cast; ring] at this

end FurtherTheory.LagrangianFloer

end
