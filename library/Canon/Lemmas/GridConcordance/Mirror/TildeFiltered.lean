/-
The tilde complex as a finitely generated filtered complex, and its reflection.
-/
import Canon.Lemmas.GridConcordance.Mirror.TildeDual
import Canon.Lemmas.GridConcordance.Mirror.WPower

/-!
# The tilde complex as a filtered complex

The filtered tilde complex of a grid diagram as a `GridConcordance.FilteredComplex` on the grid
states, and the matching of that of the reflected diagram with the shifted dual.

## Main definitions

* `GridConcordance.tildeComplex G`: the filtered tilde complex of `G`.

## Main results

* `GridConcordance.tildeComplex_d_reflectState`, `GridConcordance.tildeComplex_maslov_reflectState`,
  `GridConcordance.tildeComplex_level_reflectState`: the matching.
-/

namespace GridConcordance

open Grid FilteredComplex

variable {n m : ℕ}

/-- The filtered tilde complex of a grid diagram as a filtered complex on the grid states. -/
noncomputable def tildeComplex (G : Diagram n) : FilteredComplex where
  Generator := Equiv.Perm (Fin n)
  finite_generator := inferInstance
  maslov := G.maslov
  level := G.totalAlexander
  d := tildeDifferential G
  d_comp_d := LinearMap.ext (tildeDifferential_tildeDifferential G)
  maslov_of_mem_support x y hy := by
    have h := tildeDifferential_mem_supported G (d := G.maslov x) (a := G.totalAlexander x)
      (Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2) ⟨rfl, le_rfl⟩)
    exact ((Finsupp.mem_supported _ _).1 h hy).1
  level_le_of_mem_support x y hy := by
    have h := tildeDifferential_mem_supported G (d := G.maslov x) (a := G.totalAlexander x)
      (Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2) ⟨rfl, le_rfl⟩)
    exact ((Finsupp.mem_supported _ _).1 h hy).2

variable {G G' : Diagram (m + 1)}

/-- The tilde differential of the reflected diagram is that of the shifted dual of the tilde
complex. -/
theorem tildeComplex_d_reflectState (hO : G'.O = G.O * Fin.revPerm)
    (x y : Equiv.Perm (Fin (m + 1))) :
    (tildeComplex G').d (Finsupp.single (reflectState m y) 1) (reflectState m x) =
      (shiftComplex (tildeComplex G).dual (-m) (-m)).d (Finsupp.single y 1) x :=
  (tildeDifferential_reflect hO x y).trans (dualD_single_apply (tildeComplex G) y x).symm

/-- The reflection of states matches the Maslov grading with that of the shifted dual. -/
theorem tildeComplex_maslov_reflectState (hO : G'.O = G.O * Fin.revPerm)
    (x : Equiv.Perm (Fin (m + 1))) :
    (tildeComplex G').maslov (reflectState m x) =
      (shiftComplex (tildeComplex G).dual (-m) (-m)).maslov x := by
  change G'.maslov (reflectState m x) = -G.maslov x + -(m : ℤ)
  rw [maslov_reflectState G G' hO x]
  ring

/-- For a knot the reflection of states matches the levels with those of the shifted dual. -/
theorem tildeComplex_level_reflectState (hO : G'.O = G.O * Fin.revPerm)
    (hX : G'.X = G.X * Fin.revPerm) (hG : ∀ i j, G.comp i = G.comp j)
    (x : Equiv.Perm (Fin (m + 1))) :
    (tildeComplex G').level (reflectState m x) =
      (shiftComplex (tildeComplex G).dual (-m) (-m)).level x := by
  change G'.totalAlexander (reflectState m x) = -G.totalAlexander x + -(m : ℤ)
  rw [totalAlexander_reflectState G G' hO hX hG x]
  ring

end GridConcordance
