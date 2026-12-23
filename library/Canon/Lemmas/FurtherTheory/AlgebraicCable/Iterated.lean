/-
Iterated algebraic cables as curves glued to the boundary one after the other.
-/
import Canon.Homfly.AlgebraicCable

/-!
# Iterated algebraic cables by gluing

The cabling map of the algebraic `(m, n)` cable is the twisted action of the decorated curve of
slope `(m, -n)` on the empty link, and so are its iterates.

## Main results

* `FurtherTheory.algebraicCableMap_eq_boundaryAction`: one cable.
* `FurtherTheory.foldr_boundaryAction_eq`: iterated cables.
-/

noncomputable section

namespace FurtherTheory

open Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The cabling map of the algebraic `(m, n)` cable is the twisted action of the decorated curve of
slope `(m, -n)` on the empty link. -/
theorem algebraicCableMap_eq_boundaryAction {γ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = -γ 1 0) (x : AnnulusAlgebra v s) :
    algebraicCableMap v s γ x = boundaryAction v s (TorusAlgebra.decorate _ _ _ γ' x) 1 :=
  AlgebraicCable.map_tube_eq_boundaryAction γ v s h₀ h₁ x

/-- Gluing decorated curves of the slopes `(mⱼ, -nⱼ)` one after the other gives the decoration of
the iterated algebraic `(mⱼ, nⱼ)` cable. -/
theorem foldr_boundaryAction_eq (x : AnnulusAlgebra v s) :
    ∀ {γs δs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)},
      γs.map (fun γ => (γ 0 0, γ 1 0)) = δs.map (fun δ => (δ 0 0, -δ 1 0)) →
      γs.foldr (fun γ F => boundaryAction v s (TorusAlgebra.decorate _ _ _ γ F) 1) x =
        δs.foldr (fun δ F => algebraicCableMap v s δ F) x
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | γ :: γs, δ :: δs, h => by
    rw [List.map_cons, List.map_cons, List.cons_eq_cons, Prod.mk.injEq] at h
    rw [List.foldr_cons, List.foldr_cons, foldr_boundaryAction_eq x h.2,
      algebraicCableMap_eq_boundaryAction v s h.1.1 h.1.2]

end FurtherTheory

end
