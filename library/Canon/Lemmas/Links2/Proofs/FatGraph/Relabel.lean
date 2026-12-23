/-
The homeomorphisms of isomorphic fat graphs of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.Thickening
import Canon.Lemmas.Surface.FatGraph.Relabel
import Canon.Published2.GraphRealization.Homeomorph

/-!
# The homeomorphisms of isomorphic fat graphs

In the proofs on mapping classes a bijection of the darts of two fat graphs that commutes with the
rotation and the reversal gives homeomorphisms of their spaces and of their surfaces.  Such
bijections are the official isomorphisms of fat graphs, and the homeomorphisms are the official
ones.

## Main results

* `Published2.Links.FatGraph.isoEquiv`: the isomorphisms agree.
* `Published2.Links.FatGraph.spineHomeomorph_relabelSpace`: the homeomorphisms of the graphs agree.
* `Published2.Links.FatGraph.thickeningHomeomorph_relabelThickening`: the homeomorphisms of the
  surfaces agree.
-/

open Equiv.Perm unitInterval

noncomputable section

namespace Published2.Links.FatGraph

open SurfaceFatGraph (toFatGraph)

variable {G H : Surface.FatGraph}

/-- A bijection of the darts that commutes with the rotation preserves the vertices. -/
theorem sameCycle_relabel_iff (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d))
    {a b : G.Dart} : SameCycle G.σ a b ↔ SameCycle H.σ (e a) (e b) := by
  have h : H.σ = e.permCongrHom G.σ := Equiv.ext fun d => by
    obtain ⟨d, rfl⟩ := e.surjective d
    exact (hσ d).symm.trans (congrArg (fun d => e (G.σ d)) (e.symm_apply_apply d).symm)
  refine exists_congr fun n => ?_
  rw [h, ← map_zpow, ← e.apply_eq_iff_eq]
  exact iff_of_eq (congrArg (fun c => e ((G.σ ^ n) c) = e b) (e.symm_apply_apply a).symm)

/-- **Isomorphisms agree**: the official isomorphisms of fat graphs are the bijections of the darts
that commute with the rotation and the reversal. -/
def isoEquiv : {e : G.Dart ≃ H.Dart //
      (∀ d, e (G.σ d) = H.σ (e d)) ∧ ∀ d, e (G.τ d) = H.τ (e d)} ≃
    Published2.FatGraph.Iso (toFatGraph G) (toFatGraph H) where
  toFun e :=
    { onVertex := Quotient.congr e.1 fun _ _ => sameCycle_relabel_iff e.1 e.2.1
      onEdge := e.1
      onEdge_reverse := e.2.2
      target_onEdge := fun _ => rfl
      onEdge_next := e.2.1 }
  invFun φ := ⟨φ.onEdge, φ.onEdge_next, φ.onEdge_reverse⟩
  left_inv _ := rfl
  right_inv φ := by
    obtain ⟨⟨ν, ε, hr, ht⟩, hn⟩ := φ
    have hσ : ∀ d, ε (G.σ d) = H.σ (ε d) := hn
    obtain rfl : Quotient.congr ε (fun _ _ => sameCycle_relabel_iff ε hσ) = ν :=
      Equiv.ext (Quotient.ind ht)
    rfl

variable (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d)) (hτ : ∀ d, e (G.τ d) = H.τ (e d))

/-- **The homeomorphisms of the graphs agree**: an isomorphism of fat graphs induces the same
homeomorphism of their spaces in the proofs and officially. -/
theorem spineHomeomorph_relabelSpace (x : G.Space) :
    spineHomeomorph H (Surface.FatGraph.relabelSpace e hσ hτ x) =
      (isoEquiv ⟨e, hσ, hτ⟩).homeomorph (spineHomeomorph G x) := by
  obtain ⟨⟨d, t⟩, rfl⟩ := Quot.exists_rep x
  exact congrArg (Graph.Realization.edgePoint (toFatGraph H).toLinkGraph · t) (hτ d).symm

/-- **The homeomorphisms of the surfaces agree**: an isomorphism of fat graphs induces the same
homeomorphism of their open surfaces in the proofs and officially. -/
theorem thickeningHomeomorph_relabelThickening (x : G.Thickening) :
    thickeningHomeomorph H (Surface.FatGraph.relabelThickening e hσ hτ x) =
      (isoEquiv ⟨e, hσ, hτ⟩).thickeningHomeomorph (thickeningHomeomorph G x) := by
  obtain ⟨⟨d, t, y⟩, rfl⟩ := Quot.exists_rep x
  exact congrArg (Published2.FatGraph.Thickening.strip (toFatGraph H) · t y) (hτ d).symm

end Published2.Links.FatGraph
