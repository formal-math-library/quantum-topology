/-
Kuperberg's invariant computed with the traces of the left multiplications.
-/
import Canon.Lemmas.Links3.Kuperberg.RegularTrace
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Kuperberg's invariant from the regular traces

The definition of Kuperberg's invariant puts a normalised pair of integrals on the circles of a
Heegaard diagram. The invariant can also be computed with two traces: that of the left
multiplication in the Hopf algebra, on the upper circles, and that of the left multiplication in
the dual algebra, on the lower circles. Both are integrals, and the second takes at the first the
dimension as its value, so that the contraction is the invariant times a power of the dimension.

## Main results

* `Kuperberg.isValue_iff_exists_codeValue_trace`: the invariant from the two traces.
-/

open Module WithConv
open scoped Manifold ContDiff

namespace Kuperberg

open IsValue (codeValue)

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Kuperberg's invariant from the traces.** Let `A` be a finite-dimensional involutory Hopf
algebra whose dimension is not zero in the field. Let `χ` be the trace of the left multiplication
in `A`, and let `Λ` be the element of `A` which represents the trace of the left multiplication in
the dual algebra of `A`. Then `z` is a value of Kuperberg's invariant of the closed 3-manifold `M`
exactly when some Heegaard diagram of `M`, of genus `g`, has a code whose contraction with `Λ` on
the lower and `χ` on the upper circles is `(dim A) ^ g * z`. -/
theorem isValue_iff_exists_codeValue_trace (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) {Λ : A} {χ : A →ₗ[k] k}
    (hΛ : ∀ f : A →ₗ[k] k, f Λ =
      LinearMap.trace k (WithConv (A →ₗ[k] k)) (LinearMap.mulLeft k (toConv f)))
    (hχ : ∀ a, χ a = LinearMap.trace k A (LinearMap.mulLeft k a))
    (o : Manifold.Orientation I M) (z : k) :
    IsValue k A o z ↔ finrank ℝ E = 3 ∧ CompactSpace M ∧ BoundarylessManifold I M ∧
      ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ)
        (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
        Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
        codeValue (finBasis k A) Λ χ (List.ofFn lower) (List.ofFn upper) ε =
          (finrank k A : k) ^ g * z := by
  have hΛ' : Λ = Hopf.traceElement k A := by
    rw [← Published3.dualTraceMul_eq hS]
    refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
    rw [apply_evalEquiv_symm_apply, hΛ]
    rfl
  have hχ' : χ = Hopf.traceFunctional k A := by
    rw [← Published3.traceMul_eq hS]
    ext a
    exact hχ a
  have key : ∀ {Λ₁ : A} {μ₁ : A →ₗ[k] k}, Hopf.IsLeftIntegral k Λ₁ → Hopf.IsLeftIntegralOn k μ₁ →
      μ₁ Λ₁ = 1 → ∀ {n : ℕ} (b : Basis (Fin n) k A) {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {c : ℕ} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ},
        Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε →
        codeValue (finBasis k A) Λ χ (List.ofFn lower) (List.ofFn upper) ε =
          (finrank k A : k) ^ g * codeValue b Λ₁ μ₁ (List.ofFn lower) (List.ofFn upper) ε := by
    intro Λ₁ μ₁ h₁ h₂ h1 n b g H₁ H₂ α β c lower upper ε hc
    have hΛ0 : Λ₁ ≠ 0 := fun h => by simp [h] at h1
    have hμ0 : μ₁ ≠ 0 := fun h => by simp [h] at h1
    obtain ⟨s, hs⟩ := Hopf.leftIntegral_eq_smul hΛ0 h₁ (Hopf.mul_traceElement_of_field (k := k))
    obtain ⟨t, ht⟩ := Hopf.leftIntegralOn_eq_smul hμ0 h₂
      (Hopf.rid_lTensor_traceFunctional_comul_of_field (k := k) (H := A))
    have hst : s * t = finrank k A := by
      rw [← Hopf.traceFunctional_traceElement_of_involutive hS hd, hs, ht]
      simp [h1]
    rw [hΛ', hχ', hs, ht, codeValue_smul, List.length_ofFn, List.length_ofFn, ← mul_pow, hst,
      codeValue_eq_of_basis (finBasis k A) b Λ₁ μ₁ _ _ _ hc.count_lower hc.count_upper]
  constructor
  · rintro ⟨-, -, h3, hM, hI, Λ₁, μ₁, h₁, h₂, h1, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hc,
      rfl⟩
    exact ⟨h3, hM, hI, g, H₁, H₂, α, β, c, lower, upper, ε, hc, key h₁ h₂ h1 b hc⟩
  · rintro ⟨h3, hM, hI, g, H₁, H₂, α, β, c, lower, upper, ε, hc, hz⟩
    obtain ⟨Λ₁, μ₁, h₁, -, h₂, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
    refine ⟨hS, hd, h3, hM, hI, Λ₁, μ₁, h₁, h₂, h1, _, finBasis k A, g, H₁, H₂, α, β, c, lower,
      upper, ε, hc, mul_left_cancel₀ (pow_ne_zero g hd) ?_⟩
    rw [← hz, key h₁ h₂ h1 (finBasis k A) hc]

end Kuperberg
