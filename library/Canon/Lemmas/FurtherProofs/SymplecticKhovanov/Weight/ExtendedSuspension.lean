/-
The total space of the discs with poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedShear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HolomorphicPlanes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TamedPlanes

/-!
# The total space of the discs with poles

The discs with poles live in the product of three factors: a manifold `X` that extends the fibre
`M`, some planes, in which a submanifold is resolved, and a pair of planes over which the structures
change.  The structures that come from the product with `M` are tamed, and their discs have the same
bounds in the planes as those in `M`, whatever poles they have.

## Main results

* `SeidelSmith.IsSheared.isTamedPath_extendPath`: the structures are tamed.
* `SymplecticKhovanov.CoversPlanes.extendPath`: the planes stay holomorphic.
-/

open FloerAnalysis HeegaardFloer Metric SeidelSmith Set
open FloerAnalysis.Orientation (IsTamedPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} [Nonempty M]

/-- **The structures are tamed** if those on the fibres of the product with `M` are. -/
theorem IsSheared.isTamedPath_extendPath (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (X × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {L V : Set M}
    (hA : IsSheared (fun ζ => hj.extendPath (J ζ)) O A) (hJ : ∀ ζ, IsTamedPath L V (J ζ)) :
    IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A :=
  hA.isTamedPath_planes fun ζ => hj.isTamedPath_image (hA.isAlmostComplexPath_fibre ζ) (hJ ζ)
    (fun _ _ x => hj.extendPath_apply x) fun _ _ _ hq => hj.extendPath_of_notMem hq

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  [Nonempty M]

/-- Where the coordinates of the planes are holomorphic for a structure, they are so for its
extension. -/
theorem CoversPlanes.extendPath {S : Set ℂ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} (hA : CoversPlanes S A) :
    CoversPlanes S ((isChartExtension_prodMap (B := Fin N → ℂ) hj).extendPath A) := by
  intro t ht q k hk v
  by_cases hq : q ∈ range (Prod.map j (id : (Fin N → ℂ) → Fin N → ℂ))
  · obtain ⟨p, rfl⟩ := hq
    rw [Manifold.IsChartExtension.extendPath_apply]
    exact hA t ht p k hk v
  · rw [Manifold.IsChartExtension.extendPath_of_notMem _ hq]
    exact congrFun (congrArg Prod.snd (joinEquiv_symm_smul Complex.I v)) k

end SymplecticKhovanov
