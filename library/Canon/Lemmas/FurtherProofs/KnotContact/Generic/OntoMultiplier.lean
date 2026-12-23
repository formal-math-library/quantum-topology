/-
Operators that are onto with their added unknowns, in another frame.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Onto
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierEquiv

/-!
# Onto operators and multipliers

A complex linear multiplier with an inverse carries Fredholm operators to Fredholm operators, and
operators that are onto with their added unknowns to operators of this kind.

## Main results

* `ScaledHalfPlane.IsMultiplier.isFredholm`, `ScaledHalfPlane.IsMultiplier.isOnto`
-/

open MeasureTheory Set
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace ScaledHalfPlane.IsMultiplier

variable {d : ℕ} {X : Finset ℂ} {w : ℂ → ℝ} {F F' : ℝ → Submodule ℝ (Fin d → ℂ)}
  {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {C c c' : ℝ} {m m' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
  (hm : IsMultiplier X w F X w F' c m) (hm' : IsMultiplier X w F' X w F c' m') (hX : IsMarking X)
  (hw : IsWeight X C w)
  (hmm : ∀ z ∈ upperHalf \ X, (m' z).comp (m z) = .id ℝ _ ∧ (m z).comp (m' z) = .id ℝ _)
  (hB : GLUA.IsBoundedField (area X w) (symbol X B))
  (hB' : GLUA.IsBoundedField (area X w) (symbol X B'))
  (hBB : ∀ z ∈ upperHalf \ X, ∀ v, m z (Complex.I • v) = Complex.I • m z v ∧
    fderivWithin ℝ m upperHalf z 1 v + Complex.I • fderivWithin ℝ m upperHalf z Complex.I v +
      B' z (m z v) = m z (B z v))
include hm hm' hX hw hmm hB hB' hBB

/-- Fredholm operators in another frame. -/
theorem isFredholm (h : (operator X w F B).IsFredholm) : (operator X w F' B').IsFredholm := by
  obtain ⟨S, N, -, -, hSN⟩ := exists_multiplierEquiv hX hw hm hm' hmm
  have h1 := (FloerAnalysis.isFredholm_equiv_comp h S.symm N).1
  have h2 : operator X w F' B' = (N : _ →L[ℝ] _) ∘L operator X w F B ∘L (S.symm : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun ξ => by simpa using hSN B B' hB hB' hBB (S.symm ξ)
  exact h2 ▸ h1

/-- Operators that are onto with their added unknowns, in another frame. -/
theorem isOnto {U Q : Type*} [Fintype U] {ψ ψ' : U → ℂ → Fin d → ℂ}
    {f f' : Q → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)} (hψ : ∀ j, ∀ z ∈ upperHalf \ X, ψ' j z = m z (ψ j z))
    (h : (⟨X, w, F, B, ψ, f⟩ : BorderedOperator d U Q).IsOnto) :
    (⟨X, w, F', B', ψ', f'⟩ : BorderedOperator d U Q).IsOnto := fun g => by
  obtain ⟨S, N, -, hN, hSN⟩ := exists_multiplierEquiv hX hw hm hm' hmm
  obtain ⟨ξ, y, hξ⟩ := h (N.symm g)
  have h1 := hN (N.symm g)
  rw [N.apply_symm_apply] at h1
  refine ⟨S ξ, y, ?_⟩
  filter_upwards [h1, hξ, hN (operator X w F B ξ), ae_mem_area X w] with z h1 h2 h3 hz
  rw [h1, h2, hSN B B' hB hB' hBB, h3, map_add, map_smul, map_sum]
  simp only [map_smul, hψ _ z hz]

end ScaledHalfPlane.IsMultiplier

end
