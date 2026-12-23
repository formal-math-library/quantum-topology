/-
The standard Y-graph in space.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Manifold3.FiniteType
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star

/-!
# The standard Y-graph in space

`Canon.ClasperModels.threeLeaves` is a graph clasper in `ℝ³` in the sense of `Canon.GraphClasper`:
a node joined to three leaves by straight edges.  It gives a graph clasper in the official sense,
inside its region, which is a Y-graph, and an orientation-preserving diffeomorphism of `ℝ³`, the
identity off the region, carries the framed link of the one onto the framed link of the other.

## Main results

* `Published2.Links.Clasper.exists_isYGraph`: every connected clasper with one node, three edges and
  no disk-leaf, in any 3-manifold, gives an official Y-graph.
* `Published2.Links.Clasper.exists_isYGraph_threeLeaves`: the standard Y-graph.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Clasper

open _root_.Clasper

section

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A connected clasper with one node, three edges and no disk-leaf, in the sense of
`Canon.GraphClasper`, gives an official Y-graph in its region.  An orientation-preserving
diffeomorphism that is the identity off the region carries the framed link of the Y-graph onto that
of the clasper. -/
theorem exists_isYGraph (P : Canon.GraphClasper o.toOther) (hc : P.IsConnected)
    (ha : P.IsAllowable) (hn : P.numNodes = 1) (he : P.numEdges = 3) :
    ∃ (G : GraphClasper o (∅ : Set M)) (U : Set M)
      (τ : Fin G.numEdges × Bool → Circle × ℂ → M) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      G.IsYGraph ∧ U ⊆ P.region ∧ G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
        (∀ i, range (τ i) ⊆ U) ∧ (∀ x ∉ P.region, D x = x) ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧ P.IsCarriedLink D e τ := by
  obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  obtain ⟨G, U, τ, D, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    ModelBridge.backModel.exists_starClasper hψ P hc ha
  have hd : G.numDiskLeaves = 0 := ((GraphClasper.isAllowable_iff_of_isConnected h1).1 h2).1
  refine ⟨G, U, τ, D, e, ⟨h3.trans hn, ?_, hd, h1⟩, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨ends, -⟩ := G.exists_atlas'
  have h := Fintype.card_congr (ends.trans e)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hd, h3, hn,
    he] at h
  omega

end

open Canon.ClasperModels in
/-- **The standard Y-graph.** The clasper `Canon.ClasperModels.threeLeaves` of `ℝ³` gives an
official Y-graph in its region, with a framed link that an orientation-preserving diffeomorphism of
`ℝ³`, the identity off the region, carries onto the framed link of `threeLeaves`. -/
theorem exists_isYGraph_threeLeaves :
    ∃ (G : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))))
      (U : Set (EuclideanSpace ℝ (Fin 3)))
      (τ : Fin G.numEdges × Bool → Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (D : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (e : Fin G.numEdges × Bool ≃ Fin threeLeaves.numEdges × Bool),
      G.IsYGraph ∧ U ⊆ threeLeaves.region ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ (∀ i, range (τ i) ⊆ U) ∧
        (∀ x ∉ threeLeaves.region, D x = x) ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) D ∧
        threeLeaves.IsCarriedLink D e τ := by
  have ho : Manifold.Orientation.ofOther (Canon.standardOrientation 3) =
      Manifold.Orientation.euclidean 3 := by
    rw [← Manifold.Orientation.toOther_euclidean]
    rfl
  have hk : ∀ v : Fin 4, threeLeaves.kind v = .node ↔ v = 0 := fun v => by
    change starKind (fun _ => .leaf) v = .node ↔ v = 0
    refine Fin.cases ?_ (fun j => ?_) v <;> simp [starKind]
  have hd : ∀ v : Fin 4, threeLeaves.kind v ≠ .diskLeaf := fun v => by
    change starKind (fun _ => .leaf) v ≠ .diskLeaf
    refine Fin.cases ?_ (fun j => ?_) v <;> simp [starKind]
  have ha : threeLeaves.IsAllowable :=
    ⟨hd, fun v => ⟨(0 : Fin 4), star_component _ _ _ _, (hk 0).2 rfl⟩⟩
  have hn : threeLeaves.numNodes = 1 :=
    (Nat.card_congr (Equiv.subtypeEquivRight hk)).trans Nat.card_unique
  rw [← ho]
  obtain ⟨G, U, τ, D, e, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_isYGraph (o := Manifold.Orientation.ofOther (Canon.standardOrientation 3)) threeLeaves
      ⟨by decide, star_component _ _⟩ ha hn rfl
  exact ⟨G, U, τ, D, e, h1, h2, h3, h4, h5,
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 h6, h7⟩

end Published2.Links.Clasper
