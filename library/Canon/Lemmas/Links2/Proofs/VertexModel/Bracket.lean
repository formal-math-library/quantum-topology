import Canon.Lemmas.Links2.Proofs.VertexModel.Operator
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BracketTransfer
import Canon.Published2.BracketModel

/-!
# The vertex model of the Kauffman bracket

The proofs evaluate the Kauffman bracket by a vertex model in two letters. It is the official vertex
model of the bracket for the unit `u = 1`, and so are the weights of its minima and maxima.

## Main results

* `Published2.Links.VertexModel.cupWeight_eq`, `Published2.Links.VertexModel.capWeight_eq`: the
  weights of minima and maxima.
* `Published2.Links.VertexModel.equiv_bracketModel`: the vertex models.
-/

noncomputable section

open Canon Diagram

universe u

namespace Published2.Links.VertexModel

variable {R : Type u} [CommRing R] (A : Rˣ)

/-- For every unit `A`, the weight of a minimum in the proofs is the official one. -/
theorem cupWeight_eq : BracketTransfer.cupWeight A = BracketModel.minimumWeight 1 A := by
  funext a b
  cases a <;> cases b <;>
    simp [BracketTransfer.cupWeight, BracketModel.minimumWeight]

/-- For every unit `A`, the weight of a maximum in the proofs is the official one. -/
theorem capWeight_eq : BracketTransfer.capWeight A = BracketModel.maximumWeight 1 A := by
  funext a b
  cases a <;> cases b <;>
    simp [BracketTransfer.capWeight, BracketModel.maximumWeight]

/-- For every unit `A` of a commutative ring, the vertex model of the Kauffman bracket in the proofs
is the official one. -/
theorem equiv_bracketModel : equiv (BracketTransfer.model A) = BracketModel.model 1 A := by
  have h1 : ∀ x : Fin 1 → Bool, (fun _ => x 0) = x := fun x =>
    funext fun i => congrArg x (Subsingleton.elim 0 i)
  have h2 : ∀ x : Fin 2 → Bool, ∃ a b, ![a, b] = x := fun x =>
    ⟨x 0, x 1, funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
  have hc : ∀ o (a b c d : Bool), (BracketTransfer.model A).cross o
      (fun p q => (Pi.single [c, d] 1 : List Bool → R) [p, q]) a b =
        (if o then (A : R) else ↑A⁻¹) * (if a = c ∧ b = d then 1 else 0) +
          (if o then ↑A⁻¹ else (A : R)) *
            (BracketModel.minimumWeight 1 A a b * BracketModel.maximumWeight 1 A c d) := by
    intro o a b c d
    cases o <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [BracketTransfer.model, BracketTransfer.cupWeight, BracketTransfer.capWeight,
        BracketModel.minimumWeight, BracketModel.maximumWeight, Pi.single_apply]
  refine official_ext fun e x y => ?_
  cases e
  · rw [← h1 x, ← h1 y]
    exact (VertexModel.weight_id _ _ _).trans (VertexModel.weight_id _ _ _).symm
  · obtain ⟨a, b, rfl⟩ := h2 x
    obtain ⟨c, d, rfl⟩ := h2 y
    exact hc true a b c d
  · obtain ⟨a, b, rfl⟩ := h2 x
    obtain ⟨c, d, rfl⟩ := h2 y
    exact hc false a b c d
  · obtain ⟨c, d, rfl⟩ := h2 y
    change (BracketTransfer.model A).cap (fun p q => (Pi.single [c, d] 1 : List Bool → R) [p, q]) =
      BracketModel.maximumWeight 1 A c d
    cases c <;> cases d <;>
      simp [BracketTransfer.model, BracketTransfer.capWeight, BracketModel.maximumWeight,
        Pi.single_apply]
  · obtain ⟨a, b, rfl⟩ := h2 x
    obtain rfl : y = (![] : Fin 0 → Bool) := Subsingleton.elim (α := Fin 0 → Bool) _ _
    exact (weight_min _ a b).trans (congrFun (congrFun (cupWeight_eq A) a) b)

end Published2.Links.VertexModel
