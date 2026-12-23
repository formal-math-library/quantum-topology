import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Lemmas.Jacobi.OpenGraphs
import Canon.Lemmas.Jacobi.Triangle
import Mathlib.Tactic.FinCases

/-!
# Functionals on the space of all open Jacobi diagrams

Two linear maps out of `Jacobi.FullOpenSpace` tell classes apart: the functional that is one on
the graphs made of a given number of struts, and the part without legs, which lies in the space
of trivalent graphs of Le, Murakami and Ohtsuki.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

variable (R : Type*) [CommRing R]

/-- The functional on the space of open diagrams that is one on the graphs made of `j` struts
and zero on all other graphs. -/
def strutCoeff (j : ℕ) : FullOpenSpace R →ₗ[R] R :=
  lift (fun n m _ => if n = 0 ∧ m = 2 * j then 1 else 0)
    (fun _ _ _ _ _ => rfl)
    (fun n m D v i j hij => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])
    (fun n m D v w hvw h => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])

variable {R}

@[simp]
theorem strutCoeff_of (j n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    strutCoeff R j (of R n m D) = if n = 0 ∧ m = 2 * j then 1 else 0 :=
  lift_of _ _ _ _ n m D

variable (R)

/-- The part without legs of a combination of open diagrams, in the space of trivalent graphs:
a graph without legs is kept, a graph with a leg goes to zero. -/
def closedPart : FullOpenSpace R →ₗ[R] Space R Empty :=
  liftSpace
    (fun m => if h : m = 0 then Space.relabelLegs R ((finCongr h).trans finZeroEquiv) else 0)
    (fun m σ x => by
      by_cases h : m = 0
      · subst h
        rw [Subsingleton.elim σ (Equiv.refl _), Space.relabelLegs_refl]
      · simp [h])

variable {R}

theorem closedPart_ofNamed_zero (x : Space R (Fin 0)) :
    closedPart R (ofNamed R 0 x) = Space.relabelLegs R finZeroEquiv x := by
  rw [closedPart, liftSpace_ofNamed, dif_pos rfl]
  rfl

theorem closedPart_ofNamed_of_ne {m : ℕ} (hm : m ≠ 0) (x : Space R (Fin m)) :
    closedPart R (ofNamed R m x) = 0 := by
  rw [closedPart, liftSpace_ofNamed, dif_neg hm, LinearMap.zero_apply]

/-- The part without legs of a combination of trivalent graphs is that combination. -/
theorem closedPart_ofSpace (x : Space R Empty) : closedPart R (ofSpace R Empty x) = x := by
  rw [ofSpace_eq_ofNamed finZeroEquiv.symm, closedPart_ofNamed_zero,
    Space.relabelLegs_relabelLegs, Equiv.symm_trans_self, Space.relabelLegs_refl]

theorem closedPart_of_theta : closedPart R (of R 2 0 OpenGraph.theta) = Diagram.theta.cls R := by
  rw [← ofNamed_of, closedPart_ofNamed_zero, Space.relabelLegs_of, Diagram.cls_fin]
  congr 1
  rw [OpenGraph.theta, Diagram.relabelLegs, Diagram.relabelLegs, Diagram.map_map]
  have : (Diagram.legEquiv (Fin 2) finZeroEquiv.symm).trans
      (Diagram.legEquiv (Fin 2) finZeroEquiv) = Equiv.refl _ := by
    ext x; rcases x with ⟨v, i⟩ | l
    · rfl
    · exact l.elim
  rw [this, Diagram.map_refl]

end FullOpenSpace

end Jacobi

end
