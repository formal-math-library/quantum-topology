/-
The states of the layers of a mirror diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.ReflectedDiagram

/-!
# The states of the mirror diagram

A layer and the one with the other strand in front have the same states, in opposite degrees.  So
the tuples of states of a sequence of layers are those of the mirrored sequence, with the degree
negated.

* `FoamCat.mirrorStateEquiv`: the bijection of tuples of states.
* `FoamCat.pathDegree_mirrorStateEquiv`: **the degree is negated**.
-/

namespace FoamCat

open Diagram.Layered
open ColouredKR (signOf)

variable {n : ℕ}

/-- A state of a layer as a state of the mirrored layer. -/
def layerMirrorEquiv : ∀ l : LinkLayer n, LayerState l ≃ LayerState (mirrorLayer l)
  | (_, .inl _, _) => Equiv.refl _
  | (_, .inr (.inl _), _) => Equiv.refl _
  | (_, .inr (.inr (.inl _)), _) => Equiv.refl _
  | (_, .inr (.inr (.inr (_, _, _))), _) => Equiv.refl _

/-- The degree of a mirrored state is the opposite one. -/
theorem layerDegree_layerMirrorEquiv : ∀ (l : LinkLayer n) (t : LayerState l),
    layerDegree (mirrorLayer l) (layerMirrorEquiv l t) = -layerDegree l t
  | (_, .inl _, _), _ => rfl
  | (_, .inr (.inl _), _), _ => rfl
  | (_, .inr (.inr (.inl _)), _), _ => rfl
  | (_, .inr (.inr (.inr (_, _, over))), _), _ => by
    cases over <;> simp [layerMirrorEquiv, mirrorLayer, layerDegree, signOf] <;> rfl

/-- The tuples of states of mirrored layers are those of the layers. -/
def mirrorStateEquiv :
    ∀ ls : List (LinkLayer n), PathState ls ≃ PathState (ls.map mirrorLayer)
  | [] => ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun _ => funext fun i => i.elim0,
      fun _ => funext fun i => i.elim0⟩
  | l :: ls => (pathStateEquiv l ls).symm.trans
      (((layerMirrorEquiv l).prodCongr (mirrorStateEquiv ls)).trans
        (pathStateEquiv (mirrorLayer l) (ls.map mirrorLayer)))

/-- **The degree of a mirrored tuple is the opposite one.** -/
theorem pathDegree_mirrorStateEquiv : ∀ (ls : List (LinkLayer n)) (τ : PathState ls),
    pathDegree (mirrorStateEquiv ls τ) = -pathDegree τ
  | [], _ => Finset.sum_empty.trans (neg_zero.symm.trans (congrArg Neg.neg Finset.sum_empty.symm))
  | l :: ls, τ => by
    rw [show pathDegree τ = layerDegree l (τ ⟨0, Nat.succ_pos _⟩) + pathDegree fun i => τ i.succ
      from Fin.sum_univ_succ fun i : Fin (ls.length + 1) => layerDegree _ (τ i),
      show pathDegree (mirrorStateEquiv (l :: ls) τ) =
          layerDegree (mirrorLayer l) (layerMirrorEquiv l (τ ⟨0, Nat.succ_pos _⟩)) +
            pathDegree (mirrorStateEquiv ls fun i => τ i.succ) from
        Fin.sum_univ_succ fun i : Fin ((ls.map mirrorLayer).length + 1) =>
          layerDegree _ (mirrorStateEquiv (l :: ls) τ i),
      pathDegree_mirrorStateEquiv ls fun i => τ i.succ, layerDegree_layerMirrorEquiv, neg_add]

end FoamCat
