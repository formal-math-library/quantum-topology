/-
The Kauffman multi-bracket of linear combinations of colours.
-/
import Canon.Lemmas.LinkPoly.MultiBracket
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The multi-bracket of linear combinations of colours

The multi-bracket of a diagram is multilinear in the colours of its components, so on linear
combinations of colours it expands into a sum over the choices of one colour for every component.

## Main results

* `LinkPoly.multiBracketAt_sum_C_mul`: the multi-bracket of sums of colours.
-/

open Diagram Polynomial

noncomputable section

namespace LinkPoly

variable {R : Type*} [CommRing R]

/-- The multi-bracket of linear combinations of colours is the sum, over the choices of a colour
on every component, of the product of the coefficients times the multi-bracket of the colours. -/
theorem multiBracketAt_sum_C_mul (A : Rˣ) (D : PD) (s : Finset ℕ) (a : D.Component → ℕ → R)
    (q : ℕ → R[X]) :
    multiBracketAt A D (fun c => ∑ i ∈ s, Polynomial.C (a c i) * q i) =
      ∑ j ∈ Fintype.piFinset fun _ : D.Component => s,
        (∏ c, a c (j c)) * multiBracketAt A D fun c => q (j c) := by
  classical
  let Φ : MultilinearMap R (fun _ : D.Component => R[X]) R :=
    { toFun := multiBracketAt A D
      map_update_add' := fun p i x y => by convert multiBracketAt_update_add A D p i x y
      map_update_smul' := fun p i r x => by
        rw [smul_eq_mul]
        convert multiBracketAt_update_smul A D p i r x }
  change Φ (fun c => ∑ i ∈ s, Polynomial.C (a c i) * q i) = _
  rw [Φ.map_sum_finset (fun c i => Polynomial.C (a c i) * q i) fun _ => s]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.C_mul']
  rw [Φ.map_smul_univ (fun c => a c (j c)) fun c => q (j c)]
  rfl

end LinkPoly

end
