/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.KoszulMatrices.Inclusion

/-!
# The push-forward is left adjoint to the restriction

## Main definitions

* `FurtherTheory.pushForwardAdjunction`
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF : F ∈ ℂ ∙ reducedPotential n) {b : Fin n → ℕ}
  (hb : Monotone b)

/-- The push-forward from a parabolic subgroup is left adjoint to the restriction. -/
def pushForwardAdjunction :
    parabolicPushForward hF hb ⊣ (parabolicInclusion b hb).pullbackHomotopy :=
  .mkOfHomEquiv
    { homEquiv := fun M K => .ofBijective _ (bijective_pushInclusion_comp hF hb M K)
      homEquiv_naturality_left_symm := fun {_ M K} φ g => by
        rw [Equiv.symm_apply_eq]
        have h : pushInclusion hF hb M ≫ (parabolicInclusion b hb).pullbackHomotopy.map _ = g :=
          (Equiv.ofBijective _ (bijective_pushInclusion_comp hF hb M K)).apply_symm_apply g
        exact (congrArg (φ ≫ ·) h.symm).trans ((pushInclusion_map_assoc hF φ _).symm.trans
          (congrArg (pushInclusion hF hb _ ≫ ·) (Functor.map_comp _ _ _).symm))
      homEquiv_naturality_right := fun _ _ =>
        (congrArg (pushInclusion hF hb _ ≫ ·) (Functor.map_comp _ _ _)).trans
          (Category.assoc _ _ _).symm }

end FurtherTheory
