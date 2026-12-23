/-
Dominant weights of a semisimple Lie algebra, read in the coordinates of a Cartan datum.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.RootSystem.Alcove

/-!
# Dominant weights in coordinates

A weight of a semisimple Lie algebra is determined by its values at the simple coroots.  It is
dominant exactly when they are the coordinates of a dominant weight of a Cartan datum.

## Main results

* `LieAlgebra.IsKilling.isDominantWeight_iff_isDominant`
-/

open LieModule Module

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- A linear form on the Cartan subalgebra is a dominant integral weight exactly when its values
at the simple coroots are integers and are the coordinates of a dominant weight of the Cartan
datum `C` on the simple roots. -/
theorem isDominantWeight_iff_isDominant {I : Type*} [Fintype I] (C : QuantumGroup.CartanDatum I)
    (b : (rootSystem H).Base) (e : I ≃ b.support) (μ : Dual K H) :
    IsDominantWeight H b μ ↔
      ∃ x : I → ℤ, (∀ i, μ (coroot (e i).1.1) = x i) ∧ C.IsDominant x := by
  constructor
  · intro h
    choose n hn using fun i : I => h (e i).1 (b.isPos_of_mem_support (e i).2)
    exact ⟨fun i => n i, fun i => by simp [hn], fun i => Int.natCast_nonneg _⟩
  · rintro ⟨x, hx, hC⟩
    refine isDominantWeight_of_forall_mem_support b fun α hα => ?_
    obtain ⟨i, hi⟩ := e.surjective ⟨α, hα⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hC i)
    refine ⟨n, ?_⟩
    have h := hx i
    rw [hi, hn] at h
    exact_mod_cast h

end LieAlgebra.IsKilling
