import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Composite
import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Separable

/-!
# Invertible twists

A twist is invertible if the algebras of the two ends of a bordism generate all endomorphisms of its
bimodule, without relations.

## Main definitions

* `FurtherNotions.FlatTwist.IsInvertible T`: the twist `T` is invertible.

## Main results

* `FurtherNotions.FlatTwist.IsInvertible.exists_dualBasis`: the bimodules have dual bases.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

variable (T : FlatTwist.{u}) {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S}

/-- The multiplications of the vectors of a bimodule by elements of both algebras, with the sign for
moving the second element to the other side. -/
def twoSided (B : LineBordism Y₀ Y₁) (s : S.space) : (T.obj Y₁.refl).fibre s →ₗ[ℝ]
    (T.obj Y₀.refl).fibre s →ₗ[ℝ] Module.End ℝ ((T.obj B).fibre s) :=
  (LinearMap.mul ℝ (Module.End ℝ ((T.obj B).fibre s))).compl₁₂ ((T.left B).app s)
    (signed ((T.obj Y₀.refl).parity s) ((T.obj B).parity s) ((T.right B).app s).flip)

/-- Every endomorphism of the bimodule of a bordism is a sum of multiplications from both sides in
exactly one way. -/
def IsInvertible : Prop :=
  ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) (s : S.space),
    IsTensorProduct (T.twoSided B s)

variable {T}

/-- The bimodules of an invertible twist have dual bases over the algebra of the outgoing end. -/
theorem IsInvertible.exists_dualBasis (hT : T.IsInvertible) (B : LineBordism Y₀ Y₁) (s : S.space) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (φ : Fin n → (T.forms B).fibre s) (y : Fin n → (T.obj B).fibre s),
      (∀ j, (T.forms B).parity s (φ j) = (-1 : ℤ) ^ d j • φ j) ∧
        (∀ j, (T.obj B).parity s (y j) = (-1 : ℤ) ^ d j • y j) ∧
          ∀ x, ∑ j, (T.left B).app s ((T.ev B).app s x (φ j)) (y j) = x := by
  have h := hT Y₁.refl s
  rw [twoSided, right_refl] at h
  obtain ⟨c, hc, hc'⟩ := exists_casimir ((T.obj Y₁.refl).parity_parity s) (T.left_left Y₁.refl s)
    ((T.left Y₁.refl).app_parity s) (T.parity_one Y₁ s) (T.one_glue Y₁.refl s)
    (fun a => T.right_refl Y₁ ▸ T.glue_one Y₁.refl s a) h
  exact exists_homogeneous_dualBasis ((T.obj B).parity_parity s) ((T.forms B).parity_parity s)
    ((T.left B).app_parity s) (fun φ x => ((T.ev B).app_parity s x φ).symm)
      (exists_dualBasis_of_casimir hc hc' (T.left_left B s) (T.one_glue B s))

end FurtherNotions.FlatTwist

end
