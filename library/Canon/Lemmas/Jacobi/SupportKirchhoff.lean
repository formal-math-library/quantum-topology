import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# The generalised link relation for chord diagrams with support a 1-manifold

In the space of chord diagrams with support a 1-manifold, the sum of the diagrams in which a
univalent vertex `ℓ` is merged into the other univalent vertices of a union of connected
components of the dashed graph vanishes. This is the Kirchhoff law for the edge of `ℓ`, carried
from the space of graphs modulo AS and IHX by the linear map that replaces the dashed graph of a
given chord diagram.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X : Type}

/-- The chord diagram with the univalent vertices of `D`, at their places, and another dashed
graph on them. -/
def withGraph (D : ListedDiagram X) {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V D.L) :
    ListedDiagram X :=
  .mk (V := V) (L := D.L) (graph := G) (legs := D.legs) (legs_nodup := D.legs_nodup)
    (legs_disjoint := D.legs_disjoint) (legs_cover := D.legs_cover)

/-- Renaming the trivalent vertices of the new dashed graph gives an identified diagram. -/
theorem Iso.withGraph_relabel (closed : X → Bool) (D : ListedDiagram X) {V W : Type} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (G : Diagram V D.L) (e : V ≃ W) :
    Iso closed (D.withGraph G) (D.withGraph (G.relabel e)) := by
  refine ⟨e, Equiv.refl _, rfl, fun x => ?_⟩
  have hm : (D.legs x).map (Equiv.refl D.L) = D.legs x := by simp
  change if closed x then (D.legs x).IsRotated ((D.legs x).map (Equiv.refl D.L))
    else D.legs x = (D.legs x).map (Equiv.refl D.L)
  rw [hm]
  split_ifs
  exacts [List.IsRotated.refl _, rfl]

end ListedDiagram

namespace SupportSpace

open ListedDiagram Diagram

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool}

/-- The linear map from the space of graphs on the univalent vertices of a chord diagram `D`,
modulo AS and IHX, to the space of chord diagrams with the support of `D`: a graph goes to the
class of the chord diagram with this dashed graph and the univalent vertices of `D`. -/
def ofGraph (D : ListedDiagram X) : Space k D.L →ₗ[k] SupportSpace k closed :=
  Space.lift (fun _ G => of k closed (D.withGraph G))
    (fun _ G e => of_iso (Iso.withGraph_relabel closed D G e))
    (fun _ G v _ _ hij => by exact of_swapSlots (D.withGraph G) v hij)
    (fun _ G _ _ hvw hD => by exact of_ihx_add (D.withGraph G) hvw hD)

/-- The value of `ofGraph` on the class of a graph on any finite set of vertices. -/
theorem ofGraph_cls (D : ListedDiagram X) {V : Type} [Fintype V] [DecidableEq V]
    (G : Diagram V D.L) :
    ofGraph (closed := closed) D (G.cls k) = of k closed (D.withGraph G) := by
  rw [Diagram.cls, ofGraph]
  exact (Space.lift_of _ _ _ _ _ _).trans (of_iso (Iso.withGraph_relabel closed D G _))

/-- The generalised link relation: the sum of the chord diagrams in which the univalent vertex
`ℓ` is merged into the other univalent vertices of a union `P` of connected components of the
dashed graph vanishes. -/
theorem sum_fuse_eq_zero [Invertible (2 : k)] (F : ListedDiagram X) (ℓ : F.L)
    (P : Set (F.V ⊕ F.L)) [DecidablePred (· ∈ P)]
    (hP : ∀ a b, F.graph.Adj a b → a ∈ P → b ∈ P) :
    ∑ v : {v : F.L // v ≠ ℓ},
      (if Sum.inr v.1 ∈ P then of k closed (F.fuse v.1 ℓ v.2) else 0) = 0 := by
  rcases isEmpty_or_nonempty {v : F.L // v ≠ ℓ} with hE | ⟨⟨v₀⟩⟩
  · exact Finset.sum_of_isEmpty _
  · have hgraph : ∀ v : {v : F.L // v ≠ ℓ}, (F.fuse v.1 ℓ v.2).graph =
        ((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))) := by
      intro v
      rw [cutLeg, ofPerm_conj, ofPerm_conj, ← fuseEquiv_eq_cutEquiv]
      rfl
    let Φ : Space k {l : F.L // l ≠ ℓ} →ₗ[k] SupportSpace k closed :=
      ofGraph (F.fuse v₀.1 ℓ v₀.2)
    have key : ∀ v : {v : F.L // v ≠ ℓ}, of k closed (F.fuse v.1 ℓ v.2)
        = - Φ (((F.graph.cutLeg ℓ).conj
          (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).cls k) := by
      intro v
      have h1 : Φ (((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).cls k)
          = of k closed ((F.fuse v₀.1 ℓ v₀.2).withGraph
            ((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2))))) :=
        ofGraph_cls _ _
      have h2 := of_swapSlots (k := k) (closed := closed)
        ((F.fuse v₀.1 ℓ v₀.2).withGraph
          ((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2))))) none
        (i := 0) (j := 1) (by decide)
      have h3 : F.fuse v.1 ℓ v.2
          = (F.fuse v₀.1 ℓ v₀.2).withGraph (F.fuse v.1 ℓ v.2).graph := rfl
      rw [h1, ← h2, h3, hgraph v]
      rfl
    have hsum := congrArg Φ (sum_cls_cutLeg_conj (R := k) F.graph ℓ P hP)
    rw [map_sum, map_zero] at hsum
    have e : ∀ v : {v : F.L // v ≠ ℓ},
        (if Sum.inr v.1 ∈ P then of k closed (F.fuse v.1 ℓ v.2) else 0)
        = - Φ (if Sum.inr v.1 ∈ P then
          ((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).cls k
          else 0) := by
      intro v
      split_ifs
      · exact key v
      · rw [map_zero, neg_zero]
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_neg_distrib, hsum, neg_zero]

end SupportSpace

end Jacobi

end
