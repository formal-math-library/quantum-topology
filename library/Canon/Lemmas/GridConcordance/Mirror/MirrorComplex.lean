/-
The filtered hat complex of a mirror image is the dual.
-/
import Canon.Lemmas.GridConcordance.Algebra.TensorCancel
import Canon.Lemmas.GridConcordance.Mirror.Duality
import Canon.Lemmas.GridConcordance.Mirror.TildeModel
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# The hat complex of a mirror image

Reflecting a grid diagram of a knot `K` in a vertical line gives a diagram of the mirror image.
Its tilde complex is the shifted dual of that of the diagram, each tilde complex is the hat
complex tensored with a power of `W`, and that power cancels from an equivalence.

## Main results

* `GridConcordance.IsHatKnotComplex.equivalent_dual_sphereMirror`: a hat complex of the mirror
  image is filtered homotopy equivalent to the dual of a hat complex of the knot.
-/

namespace GridConcordance

open Grid
open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {C C' : FilteredComplex}

/-- An equivalence after tensoring both sides with a power of `W` comes from an equivalence. -/
theorem equivalent_of_tensor_wPower {k : ℕ}
    (e : (C.tensor (wPower k)).Equivalent (C'.tensor (wPower k))) : C.Equivalent C' := by
  have : Nonempty (wPower k).Generator := ⟨(fun _ => false : Fin k → Bool)⟩
  exact FilteredComplex.Equivalent.of_tensor_zero_d rfl (fun _ _ h => h) e

/-- **The mirror image has the dual complex.**  Any hat complex of the mirror image of a knot is
filtered homotopy equivalent to the dual of any hat complex of the knot. -/
theorem IsHatKnotComplex.equivalent_dual_sphereMirror (hC : IsHatKnotComplex K C)
    (hC' : IsHatKnotComplex K.sphereMirror C') : C'.Equivalent C.dual := by
  obtain ⟨n, G, hG⟩ := hC.1
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have hG' := presents_reflectCols hG
  exact equivalent_of_tensor_wPower <|
    equivalent_tensor_wPower_of_reflect (G := G) (G' := reflectCols G) rfl rfl hG.comp_eq
      (tildeComplex_equivalent_tensor_wPower (i := 0) hG.comp_eq (hC.2 _ G hG 0))
      (tildeComplex_equivalent_tensor_wPower (i := 0) hG'.comp_eq (hC'.2 _ _ hG' 0))

end GridConcordance
