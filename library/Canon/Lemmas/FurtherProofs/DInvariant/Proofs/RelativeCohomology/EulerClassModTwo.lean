import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.ComplRestrict

/-!
# The Euler class modulo 2 of a vector bundle

Let `u` be a class of `H^n(E, E₀; ℤ/2)` of a real vector bundle `E` over `B`, for instance its
fundamental cohomology class, let `j^* u` be the class `u` read in `H^n(E)`, and let `s` be the
zero section.  The map `x ↦ π^* x ∪ u` sends the class `s^* j^* u` of `H^n(B)` to `j^* u ∪ u`,
the cup square `Sq^n u`.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.forget_injective_of_eq_empty`:
  the cohomology of `X` relative to the empty set is the cohomology of `X`. -/

universe u v w

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- **Relative to the empty set.**  The forgetful homomorphism `H^n(X, S; A) → H^n(X; A)` is
injective when `S` is empty. -/
theorem relativeCohomology.forget_injective_of_eq_empty (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] {S : Set X} (hS : S = ∅) (n : ℕ) :
    Function.Injective (relativeCohomology.forget R X A S n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.mk_eq_zero_iff]
  have hc' : (φ : singularCochain X A n) ∈ singularCoboundariesB R X A n :=
    (Submodule.Quotient.mk_eq_zero
      ((singularCoboundariesB R X A n).submoduleOf (singularCocyclesB R X A n))).1 hc
  cases n with
  | zero => exact hc'
  | succ m =>
    obtain ⟨ψ, hψ⟩ := hc'
    exact ⟨ψ, mem_relativeCochains_iff_forall.2 fun σ hσ =>
      absurd (hσ (stdSimplex.vertex 0)) (by rw [hS]; exact Set.notMem_empty _), hψ⟩

end FurtherProofs.DInvariant.AlgebraicTopology
