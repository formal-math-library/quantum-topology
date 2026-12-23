/-
Half-solvable knots are those of Cochran, Orr and Teichner.
-/
import Canon.Lemmas.Knot.Solvable.HalfSolutionLagrangian
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Manifold3.KnotSurgeryHomology
import Canon.Lemmas.MixedLemmas.HalfSolvable.AlgebraicallySlice

/-!
# Half-solvable knots and Lagrangians with duals

Cochran, Orr and Teichner call a knot `(0.5)`-solvable if its zero surgery bounds an `H₁`-bordism
with a `(1)`-Lagrangian that has `(0)`-duals.  These are the half-solvable knots.

## Main results

* `MixedLemmas.isHalfSolvable_iff_exists_lagrangian`: the comparison.
-/

open Metric TopManifold
open scoped Manifold

namespace MixedLemmas

/-- **Half-solvable knots are those of the source.**  Let `M` be any zero surgery on the knot `K`.
Then `K` is half-solvable exactly when `M` bounds an `H₁`-bordism that contains a `(1)`-Lagrangian
with `(0)`-duals. -/
theorem isHalfSolvable_iff_exists_lagrangian
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    IsHalfSolvable K ↔ ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (h : IsH1Bordism i),
      HasLagrangianWithDuals 1 0 h := by
  have := hM.pathConnectedSpace_of_sphere
  have hi {W : Type} [TopologicalSpace W] {i : C(M, W)} := isHalfSolution_iff_exists_lagrangian
    (W := W) (i := i) (hM.nonempty_homologyOne_addEquiv_int hT)
  constructor
  · rintro ⟨T', M', _, W, _, i, hT', hM', h⟩
    obtain ⟨e⟩ := Knot.Tube.nonempty_homeomorph_of_isZeroFramed hT hT' hM hM'
    exact ⟨W, _, _, hi.1 (h.comp_homeomorph e)⟩
  · rintro ⟨W, _, i, h⟩
    exact ⟨T, M, _, W, _, i, hT, hM, hi.2 h⟩

end MixedLemmas
