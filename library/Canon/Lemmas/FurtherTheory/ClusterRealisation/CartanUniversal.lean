import Canon.Lemmas.FurtherTheory.ClusterRealisation.CartanConjugation

/-!
# Algebra maps from the extension by the Cartan factor

## Main result

* `FurtherTheory.ClusterRealisation.existsUnique_algHom_cartanExtension_iff`: to map the extension
  is to map the completion and to choose an invertible element that conjugates as `Ad_𝒦`.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup.ClusterRealisation

/-- The extension of the completion in which the universal R-matrix lives is the universal algebra
with a Cartan factor: a map of the completion and an invertible element come from a map of the
extension, and then from only one, exactly if the element conjugates the image of `D_n ⊗ D_n` as
`Ad_𝒦` does. -/
theorem existsUnique_algHom_cartanExtension_iff {k : Type*} [Field k] (v : kˣ) {n : ℕ} {A : Type*}
    [Ring A] [Algebra k A] (f : Completion k v n →ₐ[k] A) (u : Aˣ) :
    (∃! φ : CartanExtension k v n →ₐ[k] A,
        φ.comp (ofCompletion v) = f ∧ φ (cartanFactor v).val = u) ↔
      ∀ x, u.val * f (toCompletion v x) = f (toCompletion v (adCartan v x)) * u.val := by
  rw [cartanFactor_eq_adjoinedUnit]
  constructor
  · rintro ⟨φ, ⟨rfl, h⟩, -⟩ x
    simpa [h] using congrArg φ (adjoinedUnit_mul_ofCompletion v x)
  · refine fun h => existsUnique_of_exists_of_unique (exists_algHom_cartanExtension v f h) ?_
    rintro φ ψ ⟨rfl, hφ⟩ ⟨h₁, h₂⟩
    have h₃ : Units.map (φ : CartanExtension k v n →* A) (adjoinedUnit v) =
        Units.map (ψ : CartanExtension k v n →* A) (adjoinedUnit v) :=
      Units.ext (hφ.trans h₂.symm)
    refine RingQuot.ringQuot_ext' k φ ψ (FreeAlgebra.hom_ext (funext fun z => ?_))
    rcases z with x | _ | _
    exacts [(DFunLike.congr_fun h₁ x).symm, congrArg (fun u : Aˣ => u⁻¹.val) h₃,
      congrArg Units.val h₃]

end FurtherTheory.ClusterRealisation
