/-
Kuperberg's invariant of an involutory Hopf algebra and of its dual have the same values.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Kuperberg's invariant of the dual Hopf algebra

A Heegaard diagram of `M` turned upside down is again a Heegaard diagram of `M`, with the lower
and the upper circles exchanged and the same signs at the crossings. Kuperberg's rule for the
dual Hopf algebra on the exchanged diagram is the rule for the Hopf algebra on the original
diagram, because the dual exchanges products and coproducts, integrals in and integrals on, and
transposes the antipode.

## Main results

* `Kuperberg.finrank_dual`: the dual of a Hopf algebra over a field has the same dimension.
* `Kuperberg.isValue_dual_iff_of_isInvolutory`: for a finite-dimensional involutory Hopf algebra
  whose dimension is not zero in the field, a scalar is a value of Kuperberg's invariant for the
  dual Hopf algebra exactly when it is one for the Hopf algebra.
-/

open scoped Manifold ContDiff
open WithConv

namespace Kuperberg

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

omit [FiniteDimensional k A] in
/-- The dual of a Hopf algebra over a field has the same dimension. -/
theorem finrank_dual : Module.finrank k (Hopf.Dual k A) = Module.finrank k A :=
  (LinearEquiv.finrank_eq
    (show Hopf.Dual k A ≃ₗ[k] (A →ₗ[k] k) from WithConv.linearEquiv k (A →ₗ[k] k))).trans
    Subspace.dual_finrank_eq

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- For a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
the dual Hopf algebra has the same values of Kuperberg's invariant: a code of a Heegaard diagram
stays a code when the two handlebodies, the two families of circles and the two families of
lists are exchanged, and the value of the exchanged code for the dual is the value of the
original code. -/
theorem isValue_dual_iff_of_isInvolutory (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) (o : Manifold.Orientation I M) (z : k) :
    IsValue k (Hopf.Dual k A) o z ↔ IsValue k A o z := by
  classical
  constructor
  · rintro ⟨-, -, h3, hc, hb, Λ', μ', hΛl, hμl, hnorm, n, b', g, H₁, H₂, α, β, c, lower, upper,
      ε, hcode, rfl⟩
    obtain ⟨Λ, rfl⟩ := Hopf.Dual.exists_eq_eval k A μ'
    refine ⟨hS, hd, h3, hc, hb, Λ, Λ'.ofConv, (Hopf.Dual.isLeftIntegralOn_eval_iff Λ).1 hμl,
      (Hopf.Dual.isLeftIntegral_toConv_iff Λ'.ofConv).1 hΛl, hnorm,
      Module.finrank k A, Module.finBasis k A, g, H₂, H₁, β, α, c, upper, lower, ε,
      hcode.symm, ?_⟩
    rw [← codeValue_dual (Module.finBasis k A) Λ Λ'.ofConv (List.ofFn upper) (List.ofFn lower) ε
      hcode.count_upper hcode.count_lower]
    exact codeValue_eq_of_basis _ _ _ _ _ _ _ hcode.count_lower hcode.count_upper
  · rintro ⟨-, -, h3, hc, hb, Λ, μ, hΛl, hμl, hnorm, n, b, g, H₁, H₂, α, β, c, lower, upper, ε,
      hcode, rfl⟩
    exact ⟨Hopf.Dual.isInvolutory hS, finrank_dual (k := k) (A := A) ▸ hd, h3, hc, hb, toConv μ,
      Hopf.Dual.eval k A Λ, (Hopf.Dual.isLeftIntegral_toConv_iff μ).2 hμl,
      (Hopf.Dual.isLeftIntegralOn_eval_iff Λ).2 hΛl, hnorm,
      n, b.dualBasis.map (WithConv.linearEquiv k (A →ₗ[k] k)).symm, g, H₂, H₁, β, α, c, upper,
      lower, ε, hcode.symm,
      (codeValue_dual b Λ μ (List.ofFn lower) (List.ofFn upper) ε hcode.count_lower
        hcode.count_upper).symm⟩

end Kuperberg
