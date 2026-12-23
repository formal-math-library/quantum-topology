import Canon.Lemmas.Links2.Proofs.AmbientIsotopy.Port
import Canon.Lemmas.Port.Knot.Move
import Canon.Published2.AmbientIsotopy.Flow

/-!
# The ambient isotopy of a smooth flow of space

The ported proofs on links of `ℝ³` take a smooth one-parameter group of maps of `ℝ³` for an ambient
isotopy, `Port.AmbientIsotopy.ofFlow`.  A one-parameter group is a flow in the sense of Mathlib, and
the official isotopy `Published2.AmbientIsotopy.ofFlow` of this flow is the same.

## Main result

* `Published2.Links.PortAmbientIsotopy.isotopyEquiv_ofFlow`: the isotopies of a flow correspond.
-/

open scoped Manifold ContDiff

namespace Published2.Links.PortAmbientIsotopy

variable (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  (hf : ContDiff ℝ ∞ (Function.uncurry f)) (h0 : ∀ x, f 0 x = x)
  (hadd : ∀ s t x, f s (f t x) = f (s + t) x)

/-- **The isotopies of a flow agree.**  For every smooth one-parameter group `f` of maps of `ℝ³` the
ambient isotopy of the ported proofs corresponds to the official ambient isotopy of the flow `f`. -/
theorem isotopyEquiv_ofFlow :
    isotopyEquiv (Port.AmbientIsotopy.ofFlow f hf h0 hadd) =
      AmbientIsotopy.ofFlow ⟨f, hf.continuous, fun s t x => (hadd s t x).symm, h0⟩ (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hf.contMDiff) :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

end Published2.Links.PortAmbientIsotopy
