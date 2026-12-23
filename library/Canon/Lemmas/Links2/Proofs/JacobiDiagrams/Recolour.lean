/-
Linear and ordinary changes of the colours of the legs of Jacobi diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Mix

/-!
# Linear changes of colours

`FiniteTypeFoundations.DiagramSpace.mix M` replaces every colour by a combination of colours, with
the coefficients in the row of a matrix `M`.  The official change of colours
`FiniteTypeFoundations.DiagramSpace.recolour u` is the case of the matrix of a map `u`, and every
linear change of colours is a combination of official ones.

## Main results

* `Published2.Links.JacobiDiagrams.mix_eq_recolour`: the matrices of maps.
* `Published2.Links.JacobiDiagrams.mix_of_eq_sum_recolour`: all matrices.
-/

open FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace

namespace Published2.Links.JacobiDiagrams

universe u

variable {k : Type u} [CommRing k] {C D : Type} [Fintype D]

/-- The value of a linear change of colours on a diagram. -/
theorem mix_of (M : C → D → k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Jacobi.Diagram V L) (col : L → C) :
    mix M (of k G col) = ∑ f : L → D, (∏ l, M (col l) (f l)) • of k G f :=
  mixHom_of M G col

variable (k) in
/-- The linear change of colours `FiniteTypeFoundations.DiagramSpace.mix` along the matrix of a map
`u`, whose row `c` has the entry one at `u c` and zeros elsewhere, is the official change of colours
`FiniteTypeFoundations.DiagramSpace.recolour` along `u`, for every map `u` into a finite set. -/
theorem mix_eq_recolour [DecidableEq D] (u : C → D) :
    mix (fun c => Pi.single (u c) (1 : k)) = recolour k u := by
  refine AlgHom.toLinearMap_injective (hom_ext fun n L _ _ G col => ?_)
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, recolour_of, mix_of]
  rw [Finset.sum_eq_single (u ∘ col)]
  · simp
  · intro f _ hf
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hf
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (Pi.single_eq_of_ne hl _), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- On a diagram the linear change of colours `FiniteTypeFoundations.DiagramSpace.mix M` is a
combination of official changes of colours: the legs get distinct colours, their own names, and
these are changed to the colours of the target in every possible way `f`, with the product of the
entries of `M` as coefficient. -/
theorem mix_of_eq_sum_recolour (M : C → D → k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Jacobi.Diagram V L) (col : L → C) :
    mix M (of k G col) = ∑ f : L → D, (∏ l, M (col l) (f l)) • recolour k f (of k G id) := by
  simp only [recolour_of, Function.comp_id, mix_of]

end Published2.Links.JacobiDiagrams
