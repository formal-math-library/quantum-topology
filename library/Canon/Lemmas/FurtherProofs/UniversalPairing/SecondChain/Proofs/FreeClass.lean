/-
The stabilisers of the classes of a part that do not meet its boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Types
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel

/-!
# Free classes

Let a closed three-manifold be the union of two manifolds along an incompressible surface, and let a
class of the fundamental group of one part have no member in that of the surface.  Then its
stabiliser in the group of the union is its stabiliser in the group of the part.

## Main results

* `UniversalPairing.PowerClass.Meets.stabilizer_le`: classes that belong to one vertex of a tree.
* `UniversalPairing.stabilizer_map_unionLeft`: the union.
-/

open scoped Manifold
open Set Function MulAction BordismB FieldTheoryResults.UniversalPairing Canon.TreeSplitting
open Canon (Piece)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

section Tree

variable {G Γ E V : Type*} [Group G] [Group Γ] [MulAction G E] [MulAction Γ V] {T : SimpleGraph V}
  {v : V}

/-- **A class that meets the stabiliser of one vertex only** belongs to this vertex. -/
theorem PowerClass.Meets.stabilizer_le (hT : T.IsTree) (hadj : PreservesAdj Γ T)
    {c : PowerClass Γ} (hv : c.Meets (stabilizer Γ v))
    (h : ∀ a, T.Adj v a → ¬ c.Meets (stabilizer Γ a)) : stabilizer Γ c ≤ stabilizer Γ v := by
  intro g hg
  by_contra hgv
  have h1 := (PowerClass.meets_stabilizer_smul g).2 hv
  rw [mem_stabilizer_iff.1 hg] at h1
  obtain ⟨a, ha, ha'⟩ := exists_adj_between hT (p := v) (q := g • v) fun e => hgv e.symm
  exact h a ha (hv.of_between hT hadj h1 ha')

/-- The stabiliser of a class of the group of a vertex that meets no edge. -/
theorem IsVertexModel.stabilizer_map {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε)
    (hT : T.IsTree) (hadj : PreservesAdj Γ T) {c : PowerClass G}
    (hc : ∀ e : E, ¬ c.Meets (stabilizer G e)) :
    stabilizer Γ (c.map f) = (stabilizer G c).map f := by
  refine PowerClass.stabilizer_map h.injective (h.range_eq ▸
    (h.exists_map_eq.2 ⟨c, rfl⟩).stabilizer_le hT hadj fun a ha => ?_)
  obtain ⟨e, rfl⟩ := h.adj_iff.1 ha
  exact fun h' => hc e (h.meets_iff.1 h')

end Tree

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} [ConnectedSpace X.carrier]

/-- **The stabiliser of a class that does not meet the surface** in a union. -/
theorem stabilizer_map_unionLeft (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {p : A.carrier}
    {x₀ : X.carrier} (γ : Path x₀ (unionLeft h p)) {c : PowerClass (FundamentalGroup A.carrier p)}
    (hc : ∀ e : Piece p (range (boundaryInclusion A)),
      ¬ c.Meets (stabilizer (FundamentalGroup A.carrier p) e)) :
    stabilizer (FundamentalGroup X.carrier x₀) (c.map (peripheral (unionLeft h) γ)) =
      (stabilizer (FundamentalGroup A.carrier p) c).map (peripheral (unionLeft h) γ) :=
  (isVertexModel_left h hSA hSB γ).stabilizer_map (isTree_union h x₀)
    (preservesAdj_seamGraph _ _ x₀) hc

end UniversalPairing
