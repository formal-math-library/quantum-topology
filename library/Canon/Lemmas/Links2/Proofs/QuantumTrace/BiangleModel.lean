/-
The vertex model of the biangle, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.VertexModel.Operator
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Biangle
import Canon.Published2.QuantumTrace.Biangle

/-!
# The vertex model of the biangle

The proofs compute the quantum trace of a biangle by a vertex model on two signs. Its weights are
the official ones, and it is the official vertex model.

## Main results

* `Published2.Links.QuantumTrace.capWeight_eq`: the weights of a maximum.
* `Published2.Links.QuantumTrace.crossWeight_eq`: the weights of a crossing.
* `Published2.Links.QuantumTrace.equiv_biangleModel`: the vertex models.
-/

noncomputable section

open Canon.QuantumTrace

namespace Published2.Links.QuantumTrace

variable {R : Type*} [CommRing R] (w : Rˣ)

/-- The weights of a maximum are the official ones. -/
theorem capWeight_eq : capWeight w = Published2.QuantumTrace.capWeight w := by
  funext p q
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [capWeight, Published2.QuantumTrace.capWeight]

/-- The weights of a minimum are the official ones of a maximum for the inverse parameter, with the
two ends exchanged. -/
theorem cupWeight_eq (p q : ℤˣ) :
    cupWeight w p q = Published2.QuantumTrace.capWeight w⁻¹ q p := by
  have h : ((w ^ (-5 : ℤ) : Rˣ) : R) = (↑w⁻¹ : R) ^ 5 :=
    congrArg Units.val ((zpow_neg w 5).trans (inv_zpow w 5).symm)
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp only [cupWeight, Published2.QuantumTrace.capWeight, h] <;> rfl

/-- The weights of a crossing are the official ones. -/
theorem crossWeight_eq (o : Bool) (x y : Fin 2 → ℤˣ) : crossWeight w o (x 0) (x 1) (y 0) (y 1) =
    Published2.QuantumTrace.crossWeight w (if o then 1 else -1) x y := by
  have h : (x = y) = (x 0 = y 0 ∧ x 1 = y 1) := by rw [funext_iff, Fin.forall_fin_two]
  simp only [crossWeight, Published2.QuantumTrace.crossWeight, cupWeight_eq, capWeight_eq, h]
  cases o <;> simp [smoothingWeight]

/-- **The vertex model of the biangle** in the proofs is the official one. -/
theorem equiv_biangleModel :
    VertexModel.equiv (biangleModel w) = Published2.QuantumTrace.biangleModel w := by
  have hc : ∀ o (x y : Fin 2 → ℤˣ), (biangleModel w).cross o
      (fun p q => (Pi.single (List.ofFn y) 1 : List ℤˣ → R) [p, q]) (x 0) (x 1) =
        Published2.QuantumTrace.crossWeight w (if o then 1 else -1) x y := by
    intro o x y
    rw [← crossWeight_eq]
    rcases Int.units_eq_one_or (y 0) with h | h <;>
      rcases Int.units_eq_one_or (y 1) with h' | h' <;>
      simp [biangleModel, Pi.single_apply, h, h']
  have hm : ∀ y : Fin 2 → ℤˣ, (biangleModel w).cap
      (fun p q => (Pi.single (List.ofFn y) 1 : List ℤˣ → R) [p, q]) =
        Published2.QuantumTrace.capWeight w (y 0) (y 1) := by
    intro y
    rw [← capWeight_eq]
    rcases Int.units_eq_one_or (y 0) with h | h <;>
      rcases Int.units_eq_one_or (y 1) with h' | h' <;>
      simp [biangleModel, Pi.single_apply, h, h']
  refine VertexModel.official_ext fun e x y => ?_
  cases e
  · have h1 : ∀ x : Fin 1 → ℤˣ, (fun _ => x 0) = x := fun x =>
      funext fun i => congrArg x (Subsingleton.elim 0 i)
    rw [← h1 x, ← h1 y]
    exact (VertexModel.weight_id _ _ _).trans (VertexModel.weight_id _ _ _).symm
  · exact hc true x y
  · exact hc false x y
  · exact hm y
  · obtain rfl : y = (![] : Fin 0 → ℤˣ) := Subsingleton.elim (α := Fin 0 → ℤˣ) _ _
    exact (mul_one _).trans (cupWeight_eq w _ _)

end Published2.Links.QuantumTrace
