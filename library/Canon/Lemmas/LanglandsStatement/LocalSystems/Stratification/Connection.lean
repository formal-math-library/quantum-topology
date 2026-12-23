import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.Leibniz

/-!
# Connections and stratifications

The Taylor transport of a connection along a derivation is semilinear over the transport of the
derivation, so it identifies the pullbacks of the module along infinitesimally close points; these
identifications compose by the additive law. Conversely a family of coefficients obeying the
composition law is the family of divided powers of its first term: a stratification is determined
by the connection that it induces on the first neighbourhood of the diagonal.

## Main results

* `DerivedGeometry.DeRhamLine.taylor_connection_smul`: semilinearity of the transport.
* `DerivedGeometry.DeRhamLine.factorial_smul_eq_pow_of_cocycle`: uniqueness of the coefficients.
-/

namespace DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {M : Type*}
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
  {A : Type v} [CommRing A] [Algebra ℚ A] [Algebra k A] {Q : Type*} [AddCommGroup Q] [Module k Q]
  [Module A Q] [IsScalarTower k A Q]

/-- The transport of a connection is semilinear over the transport of its derivation. -/
theorem taylor_connection_smul (D : Derivation k B B) (conn : M →ₗ[k] M)
    (hconn : ∀ (b : B) (m : M), conn (b • m) = D b • m + b • conn m) (f : B →ₐ[k] A)
    (ψ : M →ₗ[k] Q) (hψ : ∀ (b : B) (m : M), ψ (b • m) = f b • ψ m) {e : A} (he : IsNilpotent e)
    (b : B) (m : M) :
    taylor conn e ψ (b • m) = taylor (D : B →ₗ[k] B) e f.toLinearMap b • taylor conn e ψ m :=
  taylor_pairing (μ := ((LinearMap.lsmul B M).restrictScalars₁₂ k k)) hconn he
    (LinearMap.lsmul A Q) hψ b m

/-- Coefficients that compose by the binomial law are the divided powers of the first one. -/
theorem factorial_smul_eq_pow_of_cocycle (T : ℕ → Module.End k M) (h₀ : T 0 = 1)
    (hT : ∀ i j, T i * T j = (i + j).choose i • T (i + j)) (n : ℕ) :
    n.factorial • T n = T 1 ^ n := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [pow_succ, ← ih, smul_mul_assoc, hT, smul_smul, Nat.choose_succ_self_right,
      Nat.factorial_succ, mul_comm]

end DerivedGeometry.DeRhamLine
