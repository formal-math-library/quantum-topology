/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.KoszulMatrices.Inclusion

/-!
# The formula of the push-forward

The push-forward along the inclusion of the points with `g` in a parabolic subgroup is given by a
formula that leaves choices: an extension of the differential and terms that lower the degree.  The
factorizations that come from these choices are, up to isomorphism, the value of the push-forward.

## Main result

* `FurtherTheory.nonempty_pushForward_obj_iso_iff`
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory

variable {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF : F ∈ ℂ ∙ reducedPotential n) {b : Fin n → ℕ}
  (hb : Monotone b)

/-- **The formula of the push-forward.**  The factorizations isomorphic to the push-forward of `M`
are those isomorphic to a Koszul complex with values in `M`: to the exterior powers over `M` on
generators `θ_lk`, with a differential that extends that of `M` and adds the multiplication with the
sum of the `g_lk θ_lk` and terms that lower the degree in the generators. -/
theorem nonempty_pushForward_obj_iso_iff
    (M : MixedFactorization (parabolicSpace b hb) fun z => F ((parabolicInclusion b hb).toFun z))
    (X : LargeHomotopyCategory (reducedSpace n) F true false) :
    Nonempty ((parabolicPushForward hF hb).obj ((Quotient.functor _).obj M) ≅ X) ↔
      ∃ (K : MixedFactorization (reducedSpace n) F)
        (gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier),
        IsKoszulComplex gens ∧ Nonempty (X ≅ (Quotient.functor _).obj K) :=
  ⟨fun ⟨e⟩ => ⟨_, _, isKoszulComplex_pushGens hF hb ((Quotient.functor _).obj M), ⟨e.symm⟩⟩,
    fun ⟨_, _, h, ⟨e⟩⟩ =>
      ⟨((isKoszulComplex_pushGens hF hb ((Quotient.functor _).obj M)).exists_iso h
        (mem_ring_of_mem_span hF)).choose ≪≫ e.symm⟩⟩

end FurtherTheory
