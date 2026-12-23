/-
A connected affine algebraic group with zero Lie algebra is trivial.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation

/-!
# Zero Lie algebra, trivial group

Let `k` be algebraically closed of characteristic zero and `G = Spec H` connected of finite type.
If the only derivation at the unit is zero, every function is constant, so `G` is a point
(`HopfAlgebra.bijective_algebraMap_of_subsingleton_pointDerivation`). For a nontrivial group the
derived self-intersection of the origin in the Lie algebra is therefore not classical, and nor is
the stack of local systems on the projective line.
-/

noncomputable section

open WithConv

namespace HopfAlgebra

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A connected group without nonzero derivation at the unit has only constant functions. -/
theorem bijective_algebraMap_of_subsingleton_pointDerivation
    [Subsingleton (PointDerivation k H)] : Function.Bijective (algebraMap k H) := by
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ⟨Coalgebra.counit f, ?_⟩⟩
  · simpa using congrArg (Coalgebra.counit (R := k)) hab
  · refine (sub_eq_zero.1 (eq_zero_of_forall_distribution_eq_zero (k := k) fun u ↦ ?_)).symm
    -- every distribution is a multiple of the counit
    suffices h : ∃ c, distribution k H u = algebraMap k _ c by
      obtain ⟨c, hc⟩ := h
      simp [hc, Algebra.algebraMap_eq_smul_one c, LinearMap.convOne_def]
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
    | hr r => exact ⟨r, AlgHom.commutes _ r⟩
    | hι ξ =>
      exact ⟨0, by rw [Subsingleton.elim ξ 0, map_zero, map_zero, map_zero]⟩
    | hmul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩
    | hadd x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

end HopfAlgebra
