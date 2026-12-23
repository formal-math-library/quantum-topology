import Canon.Lemmas.LanglandsSpectral.ICN.AdaptedPoleChart

/-!
# The scheme of poles is finite

When the equation `h` of the poles is invertible on the overlap it divides a power of the
coordinate of the first chart, over whose polynomials the chart is finite, so the functions
modulo `h` are finite dimensional.

## Main results

* `LanglandsSpectral.PoleChart.IsAdapted.finite_quotient`: the functions on the poles.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

omit [CharZero k] in
/-- **The functions on the poles of adapted charts are finite dimensional.** -/
theorem IsAdapted.finite_quotient (hP : P.IsAdapted) :
    Module.Finite k (P.C.A₀ ⧸ Ideal.span {P.h}) := by
  obtain ⟨b, hb⟩ := hP.isUnit_overlap.exists_right_inv
  obtain ⟨n, c, hc⟩ := P.C.exists_pow₀ b
  change P.C.i₀ c = _ at hc
  have hn : P.C.t ^ n = P.h * c := P.C.injective₀ (by
    rw [map_mul, hc, map_pow, mul_comm (P.C.i₀ P.h), mul_assoc, mul_comm b, hb, mul_one])
  let φ : k[X] →ₐ[k] P.C.A₀ ⧸ Ideal.span {P.h} :=
    (Ideal.Quotient.mkₐ k _).comp (aeval P.C.t)
  have hφ : φ.toRingHom.Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp P.C.finite₀
  have h0 : ∀ f ∈ Ideal.span {(Polynomial.X : k[X]) ^ n}, φ f = 0 := fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have e : aeval P.C.t (g * Polynomial.X ^ n) = P.h * (c * aeval P.C.t g) := by
      rw [map_mul, map_pow, Polynomial.aeval_X, hn]
      ring
    change Ideal.Quotient.mk (Ideal.span {P.h}) (aeval P.C.t (g * Polynomial.X ^ n)) = 0
    rw [e]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
  let ψ := Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : k[X]) ^ n}) φ h0
  have hψ : ψ.Finite := AlgHom.Finite.of_comp_finite (f := Ideal.Quotient.mkₐ k _)
    (g := ψ) (by rwa [Ideal.Quotient.liftₐ_comp])
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower k (k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ n})
    (P.C.A₀ ⧸ Ideal.span {P.h}) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : Module.Finite k (k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ n}) :=
    (monic_X_pow n).finite_quotient
  have : Module.Finite (k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ n})
    (P.C.A₀ ⧸ Ideal.span {P.h}) := hψ
  exact Module.Finite.trans (k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ n}) _

end LanglandsSpectral.PoleChart

end
