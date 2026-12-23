/-
The subalgebra of a quantum torus spanned by the monomials of a subgroup is an Ore domain.
-/
import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.Skein.QuantumTorusLattice

/-!
# Subgroups of the lattice of a quantum torus and fractions

Over a domain, the subalgebra of a quantum torus spanned by the monomials with exponents in a
subgroup of the lattice is a quantum torus too, so its non-zero-divisors form an Ore set and it has
a division ring of fractions.

## Main results

* `FurtherTheorems.SLnQuantumTrace.nonempty_oreSet_latticeSubalgebra`: the Ore condition.
-/

open Skein QuantumTorus

namespace FurtherTheorems.SLnQuantumTrace

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The non-zero-divisors of the subalgebra of a quantum torus spanned by the monomials of a
subgroup form an Ore set. -/
theorem nonempty_oreSet_latticeSubalgebra [IsDomain R] [UniqueSums Λ] (L : AddSubgroup Λ) :
    Nonempty (OreLocalization.OreSet
      (nonZeroDivisors (latticeSubalgebra (R := R) q ω L.toAddSubmonoid))) := by
  have : UniqueSums L :=
    UniqueSums.of_injective_addHom (L.subtype : L →ₙ+ Λ) Subtype.val_injective inferInstance
  refine ⟨TwistedBasis.oreSet ((basis q _).map (latticeEquiv q ω L).toLinearEquiv)
    (fun u v => ((q ^ ω u v : Rˣ) : R)) (fun u v => ?_) fun _ _ => Units.ne_zero _⟩
  simp only [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply]
  rw [← map_mul, basis_mul_basis, map_smul]
  rfl

end FurtherTheorems.SLnQuantumTrace
