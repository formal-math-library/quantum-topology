import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic

/-!
# The normalised integral of a semisimple bialgebra

The normalised integral is the only left integral and the only right integral of counit `1`.
-/

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]

/-- The normalised integral is the only left integral of counit `1`, and the only right one. -/
theorem eq_normalizedIntegral_iff {Λ : H} :
    Λ = normalizedIntegral k H ↔
      (IsLeftIntegral k Λ ∨ IsRightIntegral k Λ) ∧ Bialgebra.counitAlgHom k H Λ = 1 := by
  refine ⟨?_, fun h => h.1.elim (fun h' => eq_normalizedIntegral h' h.2)
    fun h' => eq_normalizedIntegral_of_right h' h.2⟩
  rintro rfl
  exact ⟨.inl (isLeftIntegral_normalizedIntegral k H), counit_normalizedIntegral k H⟩

end Hopf
