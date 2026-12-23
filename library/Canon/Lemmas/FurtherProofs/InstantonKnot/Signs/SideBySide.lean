/-
Linearised problems with parameters and conditions side by side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together

/-!
# Problems side by side

The linearised problem on a four-manifold with a long neck is close to the direct sum of those on
its halves.  Its parameters and conditions are pairs.

## Main definitions

* `FurtherProofs.InstantonKnot.sideBySide`: the direct sum.
* `FurtherProofs.InstantonKnot.IsBorderSign`: the sign of the order of the parameters and
  conditions.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Λ Λ' Φ Φ' E F E' F' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The direct sum of two linearised problems. -/
def sideBySide (D : Λ × E →L[ℝ] F × Φ) (D' : Λ' × E' →L[ℝ] F' × Φ') :
    (Λ × Λ') × (E × E') →L[ℝ] (F × F') × (Φ × Φ') :=
  (ContinuousLinearEquiv.prodProdProdComm ℝ F Φ F' Φ').toContinuousLinearMap ∘L D.prodMap D' ∘L
    (ContinuousLinearEquiv.prodProdProdComm ℝ Λ Λ' E E').toContinuousLinearMap

variable (Λ Λ' Φ Φ' E F E' F') in
/-- The signs of direct sums with the parameters and conditions of the first problem in front are
`σ` times those with the basis of all parameters and conditions. -/
def IsBorderSign [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ]
    [FiniteDimensional ℝ Φ'] (σ : ℤˣ) : Prop :=
  ∀ {D : Λ × E →L[ℝ] F × Φ} {D' : Λ' × E' →L[ℝ] F' × Φ'}, D.IsInvertible → D'.IsInvertible →
    sign (E := E × E') (F := F × F') (together (bordered D) (bordered D'))
      (bordered (Λ := Λ × Λ') (Φ := Φ × Φ') (sideBySide D D')) = σ

end FurtherProofs.InstantonKnot
