import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SpanDiagram.Partition

/-!
# Extension from the parts of a partition

In a family of symmetric monoidal infinity-categories marked maps extend stably from the leaves
of a star over one point of the base whose rays are an inert partition of the positions at the
centre.

## Main definitions and results

* `LanglandsSpectral.HasPartitionExtensions`
* `LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily`
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  InfinityCat

namespace LanglandsSpectral

variable {B E : SSet.{w}}

/-- Marked maps extend stably from the leaves of the stars of inert partitions over each point. -/
def HasPartitionExtensions (p : E ⟶ B ⊗ NFin.{w}) : Prop :=
  ∀ (b : B _⦋0⦌) {m j : ℕ} (k : Fin j → ℕ) (α : ∀ i, FinPtd.of.{w} m ⟶ FinPtd.of (k i))
    (w : Star.{w} j ⟶ NFin.{w}), (∀ i, FinPtd.IsInert (α i)) →
    (∀ a : Fin m, ∃! i, α i a ≠ none) → w.app _ (Star.centre j) = NFin.pt m →
    (∀ i, w.app _ (Star.leaf i) = NFin.pt (k i)) →
    (∀ i, ((Star.rayEdge i).map w).edge = ComposableArrows.mk₁ (α i)) →
    IsStablyExtendable p (Star.points Star.leaf) Set.univ (lift (SSet.const b) w)

/-- A family of symmetric monoidal infinity-categories extends from the parts of partitions. -/
theorem hasPartitionExtensions_of_isCoCartesianFamily [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}}
    (hp : IsCoCartesianFamily p) : HasPartitionExtensions p := by
  intro b m j k α w hα hpart hv hc he
  have := quasicategory_tensor_NFin B
  obtain ⟨F, hF, hE⟩ := (hp.2 b).exists_partition hα hpart (fun i => (Star.rayEdge i).map w)
    hv hc he
  have h := Star.isStablyExtendable_leaves_of_isPullback (isPullback_familyFibre p b) hp.1 w F hF hE
  rwa [comp_lift, comp_const, Category.comp_id] at h

end LanglandsSpectral
