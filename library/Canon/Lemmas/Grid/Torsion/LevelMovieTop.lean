/-
The top of a movie of surfaces between knots.
-/
import Canon.Lemmas.Grid.Torsion.KnotMinus
import Canon.Lemmas.Grid.Torsion.LevelMovieState

/-!
# The top of a movie between knots

At a diagram of a knot, a level that has the state of a movie from a diagram of a knot bounds
the torsion of the bottom by that of the top.

## Main results

* `Grid.Diagram.LevelMovieState.pow_collapsedVar_eq_zero`: the bound.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' d k N : ℕ}

/-- **The bound at a knot.**  If the state has counted `d` deaths and `k` powers and `v ^ N`
kills the torsion of the top, `v ^ (max N d - d + k)` kills that of the bottom. -/
theorem LevelMovieState.pow_collapsedVar_eq_zero {G : Diagram n} {m : Fin 1 → Fin n}
    {G' : Diagram n'} {lab' : Fin n' → Fin 1} {m' : Fin 1 → Fin n'}
    {g : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hg : IsInduced G m G m (G.oneXOp univ) g) (e' : G'.Component ≃ Fin 1)
    {cl : Fin 1 → Option (Fin 0)} (hs : LevelMovieState (G.collapsedVar m) g G' lab' m' cl d k)
    (hN : ∀ y, (∃ T, (G'.collapsedVar m' ^ T) y = 0) → (G'.collapsedVar m' ^ N) y = 0)
    {x : G.collapsedHomology m} (hx : ∃ T, (G.collapsedVar m ^ T) x = 0) :
    (G.collapsedVar m ^ (max N d - d + k)) x = 0 := by
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  obtain ⟨f, hf⟩ := G'.exists_labelOps (lab := lab') e' (fun _ => Subsingleton.elim _ _)
    m'
  exact (hs f hf).pow_apply_eq_zero (comp_self_eq_zero_of_isInduced_oneXOp hg)
    (comp_collapsedVar_of_isInduced_oneXOp hg).symm
    (fun p hp x hp' => G.exists_collapsedVar_pow_eq_zero m hp hp') hN hx

end Diagram

end Grid
