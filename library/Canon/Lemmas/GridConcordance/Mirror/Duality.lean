/-
The hat model of a reflected diagram and the dual of the hat model.
-/
import Canon.Lemmas.GridConcordance.Algebra.DualCongr
import Canon.Lemmas.GridConcordance.Algebra.ShiftCongr
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered

/-!
# Mirror duality

If the tilde complexes of a knot diagram `G` and of its reflection `G'` are `C ⊗ W^(n-1)` and
`C' ⊗ W^(n-1)` up to filtered homotopy equivalence, then `C' ⊗ W^(n-1)` is equivalent to
`C.dual ⊗ W^(n-1)`: the tilde complex of `G'` is the shifted dual of that of `G`, and shifting
the dual of `W^(n-1)` gives `W^(n-1)` back.

## Main results

* `GridConcordance.tildeComplex_equivalent_shift_dual`: the reflected tilde complex.
* `GridConcordance.equivalent_tensor_wPower_of_reflect`: the equivalence after tensoring with `W`.
-/

namespace GridConcordance

open Grid FilteredComplex

/-- The shifted dual of `C ⊗ W^k` is `C.dual ⊗ W^k`. -/
theorem shift_dual_tensor_wPower_equivalent (C : FilteredComplex) (k : ℕ) :
    (shiftComplex (C.tensor (wPower k)).dual (-k) (-k)).Equivalent (C.dual.tensor (wPower k)) :=
  equivalent_of_entries (C := shiftComplex (C.tensor (wPower k)).dual (-k) (-k))
    (C' := C.dual.tensor (wPower k)) (wFlip C k) (maslov_wFlip C k) (level_wFlip C k)
    (dual_tensor_wPower_entry C k)

variable {m : ℕ} {G G' : Diagram (m + 1)}

/-- **The tilde complex of a reflected knot diagram is the shifted dual.** -/
theorem tildeComplex_equivalent_shift_dual (hO : G'.O = G.O * Fin.revPerm)
    (hX : G'.X = G.X * Fin.revPerm) (hG : ∀ i j, G.comp i = G.comp j) :
    (shiftComplex (tildeComplex G).dual (-m) (-m)).Equivalent (tildeComplex G') :=
  equivalent_of_entries (C := shiftComplex (tildeComplex G).dual (-m) (-m))
    (C' := tildeComplex G') (reflectState m) (tildeComplex_maslov_reflectState hO)
    (tildeComplex_level_reflectState hO hX hG)
    fun x y => tildeComplex_d_reflectState hO y x

/-- **Mirror duality after tensoring with `W`.**  If the tilde complexes of a knot diagram and of
its reflection are `C ⊗ W^(n-1)` and `C' ⊗ W^(n-1)`, then the latter is the dual of `C` tensored
with `W^(n-1)`. -/
theorem equivalent_tensor_wPower_of_reflect (hO : G'.O = G.O * Fin.revPerm)
    (hX : G'.X = G.X * Fin.revPerm) (hG : ∀ i j, G.comp i = G.comp j) {C C' : FilteredComplex}
    (h : (tildeComplex G).Equivalent (C.tensor (wPower m)))
    (h' : (tildeComplex G').Equivalent (C'.tensor (wPower m))) :
    (C'.tensor (wPower m)).Equivalent (C.dual.tensor (wPower m)) :=
  h'.symm.trans <| (tildeComplex_equivalent_shift_dual hO hX hG).symm.trans <|
    (equivalent_shiftComplex h.dual (-m) (-m)).trans (shift_dual_tensor_wPower_equivalent C m)

end GridConcordance
