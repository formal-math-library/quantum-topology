/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ProjectiveTwisting
import Canon.Lemmas.KTheory.CompactFrames

/-!
# A twisting for which conjugation of a bounded operator is not continuous

Over a point, the frames of the algebra of compact operators of a Hilbert space `H`, with the
topology of the convergence in norm at each compact operator, form a twisting.  When `H` has
an orthonormal sequence, there is a bounded operator `T`, the shift along the sequence, for
which no function `c` on the frames with `c (p u) = u⁻¹ T u` is continuous: the local
triviality of a twisting concerns the compact operators alone.
-/

noncomputable section

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- On a Hilbert space with an orthonormal sequence, there is a twisting over a point and a
bounded operator `T` such that, for each frame `p`, no continuous function `c` on the frames
satisfies `c (p u) = u⁻¹ T u` for all unitary `u`. -/
theorem exists_compactOperatorBundle_not_exists_continuous_conj {e : ℕ → H}
    (he : Orthonormal ℂ e) :
    ∃ (τ : CompactOperatorBundle ℤˣ Unit H ((trivialProjectiveRep ℤˣ H).Frames Unit))
      (T : H →L[ℂ] H), ∀ p : (trivialProjectiveRep ℤˣ H).Frames Unit,
        ¬ ∃ c : (trivialProjectiveRep ℤˣ H).Frames Unit → H →L[ℂ] H, Continuous c ∧
          ∀ u : unitary (H →L[ℂ] H), c (τ.act p u) = star (u : H →L[ℂ] H) * T * u :=
  ⟨trivialTwisting ℤˣ Unit H, shift he, fun p ⟨c, hc, h⟩ =>
    p.2.not_exists_continuous_conj_shift he
      ⟨fun ψ => c ((p.1, ψ) : Unit × Frame H),
        hc.comp (Continuous.prodMk continuous_const continuous_id), h⟩⟩

end KTheory

end
