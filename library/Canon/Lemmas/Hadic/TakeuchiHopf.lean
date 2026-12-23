/-
A complete Hopf algebra over a power series ring whose antipode is not bijective.
-/
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hopf.TakeuchiHopf

/-!
# Completeness of Takeuchi's Hopf algebra

If an element `h` of a complete ground ring acts on an algebra through a homomorphism to the ground
ring, the algebra is complete as well.  This applies to `TakeuchiHopf k⟦X⟧ X`, a Hopf algebra over a
power series ring whose antipode is not bijective.
-/

open PowerSeries
open scoped Matrix

namespace Hadic

/-- An algebra on which `h` acts through a homomorphism to the ground ring is separated and complete
for the ideal `(h)` when the ground ring is. -/
theorem isAdicComplete_of_smul_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (h : R)
    [IsAdicComplete (Ideal.span {h}) R] (ε : A →ₐ[R] R) (hε : ∀ x, h • x = (h * ε x) • (1 : A)) :
    IsAdicComplete (Ideal.span {h}) A := by
  have hs : ∀ (n : ℕ) (x : A), h ^ (n + 1) • x = (h ^ (n + 1) * ε x) • (1 : A) := fun n x => by
    rw [pow_succ, mul_smul, hε, smul_smul, mul_assoc]
  have hH : IsHausdorff (Ideal.span {h}) A := (isHausdorff_span_iff h).2 fun x hx => by
    have h0 : ε x = 0 := (isHausdorff_span_iff h).1 inferInstance _ fun n => by
      obtain ⟨y, hy⟩ := hx n
      exact ⟨ε y, by rw [hy, map_smul]⟩
    obtain ⟨y, hy⟩ := hx 1
    rw [pow_one, hε] at hy
    rw [hy, map_smul, map_one, smul_eq_mul, mul_one] at h0
    rw [hy, h0, zero_smul]
  have hP : IsPrecomplete (Ideal.span {h}) A := (isPrecomplete_span_iff h).2 fun b => by
    obtain ⟨L, hL⟩ := exists_seriesLimit h fun n => ε (b n)
    refine ⟨b 0 + (L - ε (b 0)) • 1, fun n => ?_⟩
    cases n with
    | zero => exact ⟨b 0 + (L - ε (b 0)) • 1, by simp⟩
    | succ n =>
      obtain ⟨y, hy⟩ := hL (n + 1)
      refine ⟨y • 1, ?_⟩
      rw [← smul_assoc, ← hy, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_congr rfl fun i _ => hs i (b (i + 1)), ← Finset.sum_smul]
      simp only [pow_zero, one_smul, one_mul, smul_eq_mul, sub_smul, add_smul]
      abel
  exact { hH, hP with }

instance isAdicComplete_takeuchiHopf (k : Type*) [CommRing k] :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (TakeuchiHopf k⟦X⟧ X) :=
  isAdicComplete_of_smul_eq X (TakeuchiHopf.counit k⟦X⟧ X) (TakeuchiHopf.smul_eq k⟦X⟧ X)

/-- The transpose of the first matrix of generators is not invertible. -/
theorem not_isUnit_transpose_gen (k : Type*) [Field k] [CharZero k] :
    ¬ IsUnit (TakeuchiHopf.gen k⟦X⟧ X 0)ᵀ :=
  letI : Algebra k⟦X⟧ k := (constantCoeff (R := k)).toAlgebra
  TakeuchiHopf.not_isUnit_transpose_gen k constantCoeff_X

end Hadic
