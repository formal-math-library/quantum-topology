/-
Graph HQFTs with the values of the surgery formula.
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Theory

/-!
# The values of the surgery graph HQFT

## Main definitions

* `FurtherTheorems.GraphHQFT.HasSurgeryValues`: a graph HQFT has the values of the surgery formula.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory
open FurtherTheory.GraphHQFT (SurgeryPresentation)

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The graph HQFT `Z` over the anomaly free `G`-modular category `S` has the **values of the
surgery formula**: for a coloured graph `Ω` in a closed connected manifold `M` the number `Z(M, Ω)`
is the one that the formula gives for every surgery presentation of the graph and every
representative set of simple objects. -/
def HasSurgeryValues (Z : FurtherTheorems.GraphHQFT S φ) (hS : IsAnomalyFree S) : Prop :=
  ∀ {M N : LabelledSurface S φ} (hM : IsEmpty M.M) (hN : IsEmpty N.M) (W : GraphCobordism M N),
    W.graph.IsUpright → ConnectedSpace W.space.W → ∀ (Q : SurgeryPresentation W.toXGraph)
      (D : Q.Drawing φ) (n : G → ℕ) (J : ∀ a, Fin (n a) → C)
      (hJ : S.grading.IsRepresentativeSet k n J),
      Z.value hM hN W = Q.value D hS hJ

end FurtherTheorems.GraphHQFT
