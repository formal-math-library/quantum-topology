/-
The inverse image of the ring of differential operators along the identity.
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap

/-!
# The inverse image of the operators along the identity is not zero

On a non-empty scheme the identity operator is a non-zero section of `D`, so `D` and its inverse
image along the identity are non-zero modules.

## Main results

* `LanglandsSatake.not_isZero_transferPullback_id_unit`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace LanglandsSatake

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Neither is its inverse image along the identity. -/
theorem not_isZero_transferPullback_id_unit [Nonempty X.left] :
    ¬ IsZero (transferPullback (𝟙 X) (SheafOfModules.unit (differentialOperatorSheaf X))) := by
  intro h
  have : IsIso (𝟙 X : X ⟶ X).left := inferInstanceAs (IsIso (𝟙 X.left))
  have : IsOpenImmersion (𝟙 X : X ⟶ X).left := inferInstance
  let R := SheafOfModules.unit (differentialOperatorSheaf X)
  let S := (restrictDModules (𝟙 X)).obj R
  let W := (𝟙 X : X ⟶ X).left ''ᵁ (⊤ : X.left.Opens)
  have hS : IsZero S := h.of_iso ((sheafTensorTransferIso (𝟙 X)).symm.app R)
  have h0 : 𝟙 S = 0 := hS.eq_of_src _ _
  have h1 : (1 : differentialOperatorsOn X W) = 0 := by
    have := congrArg (fun f : S ⟶ S => f.val.app (op ⊤) (1 : differentialOperatorsOn X W)) h0
    exact this
  have : Nonempty W := ⟨⟨_, ⟨Classical.arbitrary X.left, trivial, rfl⟩⟩⟩
  exact one_ne_zero (α := Γ(X.left, W)) (congrArg (fun P : differentialOperatorsOn X W =>
    P.1 ⟨W, le_rfl⟩ (1 : Γ(X.left, W))) h1)

end LanglandsSatake

end
