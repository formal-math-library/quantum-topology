/-
Twisted derivations of the proofs are `q`-skew derivations.
-/
import Canon.Lemmas.QuantumGroup.DCK.StringProduct
import Canon.Published3.Algebra.QSkewDerivation

/-!
# Twisted derivations are `q`-skew derivations

The derivations `D` of `QuantumGroup.IsTwistedDer`, with `σ D = v² D σ`, are the published `q`-skew
derivations for `q = v⁻²`.
-/

namespace Published3.Links

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A derivation twisted by `σ` with `σ D = v² D σ` is a `v⁻²`-skew derivation, and conversely. -/
theorem isTwistedDer_iff_isQSkewDerivation {v : kˣ} {D : A →ₗ[k] A} {σ : A →ₐ[k] A} :
    QuantumGroup.IsTwistedDer v D σ ↔ IsQSkewDerivation (((v⁻¹ : kˣ) : k) ^ 2) σ D := by
  have h (x : A) : σ (D x) = (v : k) ^ 2 • D (σ x) ↔ D (σ x) = ((v⁻¹ : kˣ) : k) ^ 2 • σ (D x) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.smul_def, ← Units.smul_def,
      inv_pow, eq_inv_smul_iff, eq_comm]
  exact ⟨fun hD => ⟨fun a b => (hD.leibniz a b).trans (add_comm _ _), fun a => (h a).1 (hD.σ_D a)⟩,
    fun hD => ⟨fun a b => (hD.map_mul a b).trans (add_comm _ _), fun a => (h a).2 (hD.map_twist a)⟩⟩

end Published3.Links
